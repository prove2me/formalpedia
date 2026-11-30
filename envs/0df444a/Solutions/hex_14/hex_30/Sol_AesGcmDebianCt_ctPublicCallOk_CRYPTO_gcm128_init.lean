-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_init
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T02:38:20.349695+00:00
-- url     : https://prove2.me/submissions/5166d95f-0fbc-4d6f-9f3a-93f564611b91

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Theorems.hex_7c.hex_c2.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_encrypt
import Theorems.hex_90.hex_c8.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_init_v8

section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64
end

section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

theorem pointsTo64_eq_bytes (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ unpack64 v) := by
  simp only [pointsTo64, unpack64, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
  rw [h2, h3, h4, h5, h6, h7]

end Arm64
end

section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem concat8_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Byte `i` of `unpack64 v`. -/
theorem unpack64_getElem (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (unpack64 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
  interval_cases i <;> rfl

theorem sat64_byte {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (i : Nat) (hi : i < 8) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo64_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  rwa [unpack64_getElem v i hi] at this

theorem sat64_read {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat64_byte hs i hi).2.1)⟩
  · have h0 := (sat64_byte hs 0 (by omega)).1
    have h1 := (sat64_byte hs 1 (by omega)).1
    have h2 := (sat64_byte hs 2 (by omega)).1
    have h3 := (sat64_byte hs 3 (by omega)).1
    have h4 := (sat64_byte hs 4 (by omega)).1
    have h5 := (sat64_byte hs 5 (by omega)).1
    have h6 := (sat64_byte hs 6 (by omega)).1
    have h7 := (sat64_byte hs 7 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [Memory.read64]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact concat8_extract v
  · have := sat64_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

theorem sat64_write {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (w : BitVec 64) : m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  rw [pointsTo64_eq_bytes] at hs ⊢
  have e : ∀ i : Nat, a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 i := fun _ => rfl
  have s0 := sat_bytes_write hs 0 (by simp) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp) (w.extractLsb' 56 8)
  clear e
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  convert s7 using 3
  simp [unpack64]

end Arm64
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmCtFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmCtFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmCtFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmCtLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmCtLib.program pl ex

abbrev T : CodeBlock := opensslDebianAesGcmCtText

theorem lib_text : opensslDebianAesGcmCtLib.text = opensslDebianAesGcmCtText := by
  unfold opensslDebianAesGcmCtLib; rfl

theorem text_code : opensslDebianAesGcmCtText.code = opensslDebianAesGcmCtPlacedCode := by
  unfold opensslDebianAesGcmCtText; rfl

theorem code_length : opensslDebianAesGcmCtPlacedCode.length = 67272 := by decide +kernel

theorem text_length : opensslDebianAesGcmCtLib.text.code.length = 67272 := by
  rw [lib_text, text_code, code_length]

theorem text_externs : opensslDebianAesGcmCtText.externs =
    ["AES_set_encrypt_key", "CRYPTO_clear_free", "CRYPTO_malloc", "memcpy", "memset"] := by unfold opensslDebianAesGcmCtText; rfl

theorem text_align : opensslDebianAesGcmCtText.align = 32 := by unfold opensslDebianAesGcmCtText; rfl

theorem text_weak : opensslDebianAesGcmCtText.weakRefs = [] := by unfold opensslDebianAesGcmCtText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (opensslDebianAesGcmCtLib.text.patched pl).length = 67272 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmCtLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmCtLib.Placeable pl := h.1
theorem gotLocal {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    GotLocalRelaxed pl := h.2.1
theorem memsetOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    MemsetOk ex := h.2.2.2.2.1
theorem linkOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    Link.PlacedLib.LinkOk opensslDebianAesGcmCtLib pl ex := h.2.2.2.2.2

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    opensslDebianAesGcmCtText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat + 67272 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) : 67272 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmCtText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmCtText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 67272) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-- The stub lookup returns the hook of `e` when hooks agree at equal addresses. -/
theorem findSome_stub {pl : Placement} {ex : String → Option (State → State)} {fns : List String}
    (hag : Link.HooksAgree fns pl.ρ ex) (e : String) (he : e ∈ fns) :
    ∀ L : List String, (∀ x ∈ L, x ∈ fns) →
      (L.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (pl.ρ e - pl.base).toNat then ex n else none) =
      if L.any (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) then ex e else none
  | [], _ => by simp
  | a :: L, hL => by
    have ih := findSome_stub hag e he L (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.findSome?_cons, List.any_cons]
    by_cases hc : (pl.ρ a - pl.base).toNat = (pl.ρ e - pl.base).toNat
    · have hρ : pl.ρ a = pl.ρ e := by
        have := BitVec.eq_of_toNat_eq hc
        simpa using this
      have hx : ex a = ex e := hag a (hL a (by simp)) e he hρ
      simp only [hc, beq_self_eq_true, if_true, Bool.true_or, hx]
      cases h : ex e with
      | none => simp only [ih]; split <;> simp [h]
      | some f => rfl
    · have hc' : ((pl.ρ a - pl.base).toNat == (pl.ρ e - pl.base).toNat) = false := by
        simpa using hc
      simp only [hc', Bool.false_eq_true, if_false, Bool.false_or, ih]

theorem externFns_eq : Link.PlacedLib.externFns opensslDebianAesGcmCtLib =
    opensslDebianAesGcmCtText.externs := by
  unfold Link.PlacedLib.externFns
  rw [lib_text, text_externs]
  unfold opensslDebianAesGcmCtLib opensslDebianAesGcmCtData
  decide

/-- Under `LinkOk`, the hook found at an external function's address is its own. -/
theorem hook_extern {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk opensslDebianAesGcmCtLib pl ex) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) :
    (P pl ex).externAt? (pl.ρ e) = ex e := by
  have h := findSome_stub hL.1 e (externFns_eq ▸ he) opensslDebianAesGcmCtText.externs
    (fun x hx => externFns_eq ▸ hx)
  have hany : opensslDebianAesGcmCtText.externs.any
      (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) = true := by
    rw [List.any_eq_true]; exact ⟨e, he, by simp⟩
  rw [hany, if_pos rfl] at h
  rw [prog_externAt, h]
  cases ex e with
  | some f => rfl
  | none =>
    rw [Option.none_or, findSome_none]; intro x _; exact ite_self _

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmCtLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 67272 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmCtLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmCtLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmCtText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 67272 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : opensslDebianAesGcmCtText.relocAt? off = none) :
    opensslDebianAesGcmCtText.patchedWord pl off = opensslDebianAesGcmCtText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmCtPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : opensslDebianAesGcmCtText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    opensslDebianAesGcmCtLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmCtFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_stp64_pre_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps
        ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (r n + off) (r a)).write64 (r n + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead (sp + off) 8 = true)
    (hr2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (sp + off))) b (m.read64 (sp + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Flags of `cmp` -/

theorem al16_iff (x : BitVec 64) : (x &&& 0b1111#64 = 0#64) ↔ x.toNat % 16 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem al16_sub (x : BitVec 64) (k : Nat) (hk : k % 16 = 0) (hk2 : k < 2 ^ 64)
    (h : x &&& 0b1111#64 = 0#64) : (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  rw [al16_iff] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AesGcmCtFw
end

section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Decoding by masks -/

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_adr_class (w : BitVec 32) (hK : w &&& 0x1f000000#32 = 0x10000000#32) :
    decode w = some (.adr (w.getLsbD 31) (Reg.fromZRBits (w.extractLsb' 0 5))
      (if w.getLsbD 31 then ((w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64) <<< 12
       else (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide), hK]
  simp

theorem decode_addimm_class (w : BitVec 32) (hK : w &&& 0x1f800000#32 = 0x11000000#32) :
    decode w = some (
      let op := AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)
      .addSubImm (RegWidth.ofBool (w.getLsbD 31)) op
        (if op.setsFlags then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide), hK]
  simp

theorem decode_ldr64 (w : BitVec 32) (hK : w &&& 0xffc00000#32 = 0xf9400000#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
        (((w.extractLsb' 10 12).zeroExtend 64) <<< 3))) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  have hb := fun i => (show (w.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hK])
  have hc : (w &&& 0x3f000000#32 == 0x39000000#32) = true := by
    simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and] at this ⊢
    interval_cases i <;> simp_all
  have e30 : BitVec.extractLsb' 30 2 w = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (30 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  have e22 : BitVec.extractLsb' 22 2 w = 1#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (22 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  rw [if_pos hc, e30, e22]
  rfl

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

/-! ## Page arithmetic -/

theorem hi_bits32 (D : BitVec 64) (h1 : -(2^32:Int) ≤ D.toInt) (h2 : D.toInt < 2^32) :
    ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits20 (D : BitVec 64) (h1 : -(2^20:Int) ≤ D.toInt) (h2 : D.toInt < 2^20) :
    ∀ i, 20 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 20 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem pageOf_eq (x : BitVec 64) : pageOf x = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pageOf, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem pageOf_toNat (x : BitVec 64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  rw [pageOf_eq]; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

theorem lo_bits (a b : BitVec 64) : ∀ i, i < 12 → (pageOf a - pageOf b).getLsbD i = false := by
  intro i hi
  have h : (pageOf a - pageOf b).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub, pageOf_toNat, pageOf_toNat]
    have := a.isLt; have := b.isLt; omega
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize (pageOf a - pageOf b).toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

theorem pageOf_add_lo (T : BitVec 64) : pageOf T + (T &&& 0xfff#64) = T := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (T &&& 0xfff#64).toNat = T.toNat % 4096 := by
    rw [BitVec.toNat_and]
    have : (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, pageOf_toNat, h2]
  have := T.isLt; omega

theorem page_add_lo (T : BitVec 64) : pageOf T + (T.extractLsb' 0 12).setWidth 64 = T := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, pageOf_toNat]
  simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  have := T.isLt; omega

/-! ## The patched words decode -/

theorem decode_adrp {W : BitVec 32} (hW : W &&& 0x9f000000#32 = 0x90000000#32) {Pl Tg : BitVec 64}
    (hr : AdrpInRange Pl Tg) :
    decode (adrpWord W Pl Tg) =
      some (.adr true (Reg.fromZRBits (W.extractLsb' 0 5)) (pageOf Tg - pageOf Pl)) := by
  unfold adrpWord
  have hlo := lo_bits Tg Pl
  have hhi := hi_bits32 _ hr.1 hr.2
  generalize pageOf Tg - pageOf Pl = D at hlo hhi
  have hb := fun i => (show (W.getLsbD i && (0x9f000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : adrpWordOff W D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b31 : (adrpWordOff W D).getLsbD 31 = true := by
    have := hb 31
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp_all
  have rd : (adrpWordOff W D).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have off : ((adrpWordOff W D).extractLsb' 5 19 ++
      (adrpWordOff W D).extractLsb' 29 2).signExtend 64 <<< 12 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getMsbD]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_pos rfl, off]

theorem decode_adrRelaxed (A : BitVec 32) {Pl Tg : BitVec 64} (hr : AdrInRange Pl Tg) :
    decode (adrWord (adrTemplate A) Pl Tg) =
      some (.adr false (Reg.fromZRBits (A.extractLsb' 0 5)) (Tg - Pl)) := by
  have hhi := hi_bits20 _ hr.1 hr.2
  unfold adrWord
  generalize Tg - Pl = D at hhi
  have hm : adrWordOff (adrTemplate A) D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have b31 : (adrWordOff (adrTemplate A) D).getLsbD 31 = false := by
    simp [adrWordOff, adrTemplate]
  have rd : (adrWordOff (adrTemplate A) D).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have hoff : ((adrWordOff (adrTemplate A) D).extractLsb' 5 19 ++
      (adrWordOff (adrTemplate A) D).extractLsb' 29 2).signExtend 64 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | rfl | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_neg (by decide), hoff]

theorem decode_addLo12 {W : BitVec 32} (hW : W &&& 0xffc00000#32 = 0x91000000#32) (Tg : BitVec 64) :
    decode (lo12Word 0 W Tg) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (W.extractLsb' 0 5))
        (Reg.fromSPBits (W.extractLsb' 5 5)) (Tg.extractLsb' 0 12) false) := by
  have hb := fun i => (show (W.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : lo12Word 0 W Tg &&& 0x1f800000#32 = 0x11000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b : ∀ i, 22 ≤ i → i < 32 → (lo12Word 0 W Tg).getLsbD i =
      (0x91000000#32 : BitVec 32).getLsbD i := by
    intro i h1 h2
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have imm : (lo12Word 0 W Tg).extractLsb' 10 12 = Tg.extractLsb' 0 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    interval_cases i <;> simp
  have r0 : (lo12Word 0 W Tg).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 0 W Tg).extractLsb' 5 5 = W.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [decode_addimm_class _ hm, b 31 (by omega) (by omega), b 30 (by omega) (by omega),
    b 29 (by omega) (by omega), b 22 (by omega) (by omega), imm, r0, r5]
  rfl

theorem ldrToAdd_class (A : BitVec 32) :
    ldrToAddWord A &&& 0xffc00000#32 = 0x91000000#32 ∧
      (ldrToAddWord A).extractLsb' 0 5 = A.extractLsb' 0 5 ∧
      (ldrToAddWord A).extractLsb' 5 5 = A.extractLsb' 5 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ldrToAddWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp

theorem decode_ldrLo12 {A : BitVec 32} (hA : A &&& 0xffc00000#32 = 0xf9400000#32) (Tg : BitVec 64)
    (hal : Lo12Aligned 3 Tg) :
    decode (lo12Word 3 A Tg) =
      some (.ldr .W64 .X64 false (Reg.fromZRBits (A.extractLsb' 0 5))
        (.Offset (Reg.fromSPBits (A.extractLsb' 5 5)) (Tg &&& 0xfff#64))) := by
  have hb := fun i => (show (A.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hA])
  have hm : lo12Word 3 A Tg &&& 0xffc00000#32 = 0xf9400000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have r0 : (lo12Word 3 A Tg).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 3 A Tg).extractLsb' 5 5 = A.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have himm : ((lo12Word 3 A Tg).extractLsb' 10 12).zeroExtend 64 <<< 3 = Tg &&& 0xfff#64 := by
    have hz : ∀ i, i < 3 → Tg.getLsbD i = false := by
      intro i hi
      have := congrArg (fun x => x.getLsbD i) hal
      simp only [lo12AlignMask, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
      interval_cases i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      exact hz _ (by omega)
  rw [decode_ldr64 _ hm, r0, r5, himm]

theorem decode_nopWord : decode nopWord = some .nop := by decide

theorem decode_branchWord (W : BitVec 32) (hW : W &&& 0x7c000000#32 = 0x14000000#32)
    {Pl Tg : BitVec 64} (hr : BranchInRange Pl Tg) :
    decode (branchWord W Pl Tg) =
      some (if W.getLsbD 31 then .bl (Tg - Pl) else .b (Tg - Pl)) := by
  have hhi := hi_bits27 _ hr.2.1 hr.2.2
  have hal := hr.1
  unfold branchWord
  have hlo : ∀ i, i < 2 → (Tg - Pl).getLsbD i = false := by
    intro i hi
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    generalize (Tg - Pl).toNat = n at hal ⊢
    interval_cases i <;> simp <;> omega
  generalize Tg - Pl = D at hhi hlo
  have hb := fun i => (show (W.getLsbD i && (0x7c000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  generalize hX : (W &&& 0xfc000000#32) ||| (((D >>> 2).setWidth 32) &&& 0x03ffffff#32) = X
  have hm : X &&& 0x7c000000#32 = 0x14000000#32 := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp_all
  have b31 : X.getLsbD 31 = W.getLsbD 31 := by subst hX; simp
  have off : ((X.extractLsb' 0 26).signExtend 64) <<< 2 = D := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact (hlo _ (by omega)).symm | exact hlo _ (by omega) | rfl |
        exact hhi _ (by omega) (by omega) | exact (hhi _ (by omega) (by omega)).symm
  rw [decode_branch _ hm, b31, off]

/-! ## Relocation entries of the block -/

theorem reloc_mem {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r ∈ T.relocs :=
  List.mem_of_find?_eq_some h

theorem reloc_off {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r.off = off := by
  have := List.find?_some h
  simpa using this

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 67272 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmCtPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26 ∨ r.kind = .jump26)
    (hb : T.b2bNext? r = none) {w : BitVec 32} (hw : T.wordAt off = w)
    (hW : w &&& 0x7c000000#32 = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (if w.getLsbD 31 then .bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))
        else .b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht : T.relocTarget pl off r = T.target pl r := by
    unfold CodeBlock.relocTarget; rw [hb]; split <;> simp_all
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have hrel : ∀ o, T.relocAt? o = some r → T.relaxedAt pl o = false := by
    intro o ho
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [ho]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      rcases hk with hk | hk <;> simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h]
      split
      · rename_i r1 r2 e1 e2
        cases e2
        rcases hk with hk | hk <;> simp [hk]
      · simp
    · simp [h4]
  have hgot : r.kind.isGotOrTlsIe = false := by rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hpw : T.patchedWord pl off =
      branchWord w (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [hrel off h, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hrg : BranchInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    rw [ht] at hr
    rcases hk with hk | hk <;> rw [hk] at hr <;> exact hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_branchWord w hW hrg]

/-- `bl sym` (`call26`): `off` the relocated word, `r` its relocation. -/
theorem fetch_bl {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hw (by decide)]; rfl

/-- The target of a relocation against an external symbol with addend `0`. -/
theorem target_extern {pl : Placement} {r : RelocEntry} {sym : String} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = none) : T.target pl r = pl.ρ sym := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

theorem fetch_adrp {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .adrpHi21)
    (hnr : T.relaxableAt off = false) {w : BitVec 32} (hw : T.wordAt off = w)
    (hW : w &&& 0x9f000000#32 = 0x90000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.adr true (Reg.fromZRBits (w.extractLsb' 0 5))
        (pageOf (T.target pl r) - pageOf (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have h1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [hnr]; rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h]
      split
      · rename_i r1 r2 e1 e2
        cases e2
        simp [hk]
      · simp
    · simp [h4]
  have hgot : r.kind.isGotOrTlsIe = false := by rw [hk]; rfl
  have hpw : T.patchedWord pl off = adrpWord w (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rw [hk]; rfl
  rw [ht, hk] at hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_adrp hW hr]

theorem fetch_addlo {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .addLo12)
    (hnr : (decide (4 ≤ off) && T.relaxableAt (off - 4)) = false) {w : BitVec 32}
    (hw : T.wordAt off = w) (hW : w &&& 0xffc00000#32 = 0x91000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) ((T.target pl r).extractLsb' 0 12) false) := by
  obtain ⟨hal, hlen, _⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have h1 : T.relaxedAt pl off = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    unfold CodeBlock.relaxedAt
    rw [← Bool.and_assoc, hnr]; rfl
  have hgot : r.kind.isGotOrTlsIe = false := by rw [hk]; rfl
  have hpw : T.patchedWord pl off = lo12Word 0 w (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rw [hk]; rfl
  rw [fetch_word hP hCL hal hlen, hpw, decode_addLo12 hW]

/-! ## The adjacent `ADRP`+`ADD` pair -/

theorem fromZR_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromZRBits n = .gpr n := by
  simp [Reg.fromZRBits, hn]

theorem fromSP_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromSPBits n = .gpr n := by
  simp [Reg.fromSPBits, hn]

theorem upd_upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (x y : α) :
    upd (upd r i x) i y = upd r i y := by
  funext j; simp only [upd]; split <;> rfl

theorem pageOf_pc (x : BitVec 64) : x &&& 0xfffffffffffff000#64 = pageOf x := rfl

theorem ex_adr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (page : Bool)
    (d : BitVec 5) (hd : d ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.adr page (.gpr d) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((if page then pageOf pc else pc) + off)) sp ps m v := by
  cases page <;> simp [execInstWithSvc, hd, pageOf_pc]

theorem and_1f (w : BitVec 32) : w &&& 0x1f#32 = (w.extractLsb' 0 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem shr5_and_1f (w : BitVec 32) :
    (w >>> 5) &&& 0x1f#32 = (w.extractLsb' 5 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem setWidth5_inj {a b : BitVec 5} (h : a.setWidth 32 = b.setWidth 32) : a = b := by
  have := congrArg (BitVec.setWidth 5) h
  simpa using this

theorem adrp_regs {w1 w2 : BitVec 32} {n : BitVec 5} (e12 : w1 &&& 0x1f#32 = w2 &&& 0x1f#32)
    (e51 : (w2 >>> 5) &&& 0x1f#32 = w1 &&& 0x1f#32) (ne31 : ¬ w1 &&& 0x1f#32 = 0x1f#32)
    (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧ w2.extractLsb' 0 5 = n ∧ w2.extractLsb' 5 5 = n := by
  rw [and_1f, and_1f] at e12
  rw [shr5_and_1f, and_1f] at e51
  rw [and_1f, hrd] at ne31
  refine ⟨fun e => ne31 (by rw [e]; rfl), ?_, ?_⟩
  · rw [← hrd]; exact (setWidth5_inj e12).symm
  · rw [← hrd]; exact setWidth5_inj e51

/-! ## GOT accesses -/

/-- The two relocated instructions of a GOT access, in the linker's three shapes. -/
theorem got_site {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧
    (pl.relax off = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some .nop ∧
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.adr false (.gpr n) (T.target pl r1 - (pl.base + BitVec.ofNat 64 (off + 4))))) ∧
    (pl.relax off = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
        some (.adr true (.gpr n)
          (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)))) ∧
    (pl.relax off = false → pl.relax (off + 4) = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.addSubImm .W64 .ADD (.gpr n) (.gpr n) ((T.target pl r1).extractLsb' 0 12) false)) ∧
    (pl.relax off = false → pl.relax (off + 4) = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.ldr .W64 .X64 false (.gpr n)
          (.Offset (.gpr n) (T.target pl r1 &&& 0xfff#64)))) := by
  have hg' := hg
  unfold CodeBlock.gotPairAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, a1⟩, a2⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0xf9400000#32 := by simpa [isLdr64UnsignedWord] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, hr2⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, a1, a2]
  have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
    intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have nr1 : T.relaxableAt off = false := by
    unfold CodeBlock.relaxableAt; rw [h1, h2]; simp [k1]
  have x1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [nr1]; rfl
  have x2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h1]
      split
      · rename_i q1 q2 e1 e2
        cases e2
        simp [k1]
      · simp
    · simp [h4]
  have gprev : (decide (4 ≤ off) && (T.gotPairAt (off - 4) && pl.relax (off - 4))) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have gprev' : (decide (4 ≤ off) && T.gotPairAt (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have g1 : r1.kind.isGotOrTlsIe = true := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = true := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [x1, hprev, g1, hnu, ht1, hw1, hg, Bool.and_assoc, gprev, gprev', Bool.true_and,
      Bool.false_eq_true, if_false, Bool.true_or, Bool.or_false]
    cases pl.relax off
    · simp only [Bool.false_eq_true, if_false]; rw [k1]; rfl
    · simp only [if_true]; rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) =
      if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else if pl.relax (off + 4) then lo12Word 0 (ldrToAddWord w2) (T.target pl r1)
      else lo12Word 3 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [x2, e4, d4, x1, g2, hnu, ht2, tt, hw2, hg, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.false_eq_true, if_false, Bool.or_true]
    cases pl.relax off
    · cases pl.relax (off + 4)
      · simp only [Bool.false_eq_true, if_false]; rw [k2]; rfl
      · simp only [Bool.false_eq_true, if_false, if_true]; rw [k2]; rfl
    · simp only [if_true]
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  refine ⟨hn, fun c1 => ?_, fun c1 => ?_, fun c1 c2 => ?_, fun c1 c2 => ?_⟩
  · simp only [c1, if_true] at f1 f2
    rw [decode_nopWord] at f1
    have hrg : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, Bool.and_self, if_true] at hr2
      exact hr2
    rw [decode_adrRelaxed _ hrg, rd2, fromZR_ne hn] at f2
    exact ⟨f1, f2⟩
  · simp only [c1, Bool.false_eq_true, if_false] at f1
    have hrg : AdrpInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
      rw [ht1, k1] at hr1
      simp only [CodeBlock.relocInRange, c1, Bool.and_false, Bool.false_eq_true, if_false] at hr1
      exact hr1
    rw [f1, decode_adrp cA hrg, hrd, fromZR_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false, if_true] at f2
    obtain ⟨q1, q2, q3⟩ := ldrToAdd_class w2
    rw [f2, decode_addLo12 q1, q2, q3, rd2, rn2, fromSP_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false] at f2
    have hrg : Lo12Aligned 3 (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, c2, Bool.and_false,
        Bool.false_eq_true, if_false] at hr2
      exact hr2
    rw [f2, decode_ldrLo12 cB _ hrg, rd2, rn2, fromZR_ne hn, fromSP_ne hn]

end AesGcmCtFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

theorem read32_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) (j : Nat) (hj : j < 4) :
    (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  have e : (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 =
      m.read8 (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    simp only [Memory.read32]
    rw [show ∀ b : BitVec 64, b + 0#64 = b + BitVec.ofNat 64 0 by intro b; rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp
  rw [e, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

/-- A 64-bit store at offset `off` of owned bytes. -/
theorem sat_write64' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 8 ≤ bs.length) (w : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 off) 8 = true ∧
    m.write64 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (unpack64 w)) ∗ F := by
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 8) ∗
        ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 8 (by simp; omega), List.drop_drop, add_add_ofNat]
  have lmid : ((bs.drop off).take 8).length = 8 := by simp; omega
  have conv : ∀ l : List (BitVec 8), l.length = 8 → ∃ v : BitVec 64, unpack64 v = l := by
    intro l hl
    match l, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨old, hold⟩ := conv _ lmid
  rw [e1, ← hold, ← pointsTo64_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ old) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  refine ⟨(sat64_read hs').2.2, ?_⟩
  have hw := sat64_write hs' w
  have e : splice bs off (unpack64 w) = bs.take off ++ (unpack64 w ++ bs.drop (off + 8)) := by
    simp [splice]
  rw [e, pointsToBytes_append, pointsToBytes_append, ← pointsTo64_eq_bytes]
  have l1 : (bs.take off).length = off := by simp; omega
  rw [l1, add_add_ofNat, show off + (unpack64 w).length = off + 8 by simp]
  exact Satisfies.of_eq hw (by ac_rfl)

end AesGcmCtFw
end

section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's data objects (`dataInit`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

theorem ex_br (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.br (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) r sp ps m v := by
  simp [execInstWithSvc, hn]

end AesGcmCtFw
end

section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmCtFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmCtFw
end

section
/-! # Shared lemmas of the provider-function proofs

Stack frames as byte slices, reads of words inside owned bytes, the provider table in the data
object, and the instruction shapes the C code of the provider uses that `AesGcmDebianFw` lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Stack frames -/

theorem bytes8_word (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem sub_add8 (sp : BitVec 64) (a : Nat) :
    sp - BitVec.ofNat 64 (a + 8) + 8#64 = sp - BitVec.ofNat 64 a := by
  rw [show BitVec.ofNat 64 (a + 8) = BitVec.ofNat 64 a + 8#64 by rw [BitVec.ofNat_add]]
  generalize BitVec.ofNat 64 a = x
  bv_omega

theorem slots_eq (sp : BitVec 64) (k : Nat) : ∀ (n : Nat) (cont : SepProp → SepProp),
    stackFrameSlotsCont sp k (n + 1) cont =
      ∃∗ bs : List (BitVec 8), ⌜bs.length = 8 * (n + 1)⌝ ∗
        cont ((sp - BitVec.ofNat 64 (8 * (k + n + 1))) ↦ₛ bs) := by
  intro n
  induction n with
  | zero =>
    intro cont
    ext h
    simp only [stackFrameSlotsCont, SepProp.holds_sepExists_iff, pure_sepConj_holds]
    have e : (k + 1) * 8 = 8 * (k + 0 + 1) := by omega
    rw [e]
    constructor
    · rintro ⟨v, hv⟩
      rw [pointsTo64_eq_bytes] at hv
      exact ⟨unpack64 v, rfl, hv⟩
    · rintro ⟨bs, hl, hb⟩
      obtain ⟨v, rfl⟩ := bytes8_word bs hl
      exact ⟨v, by rw [pointsTo64_eq_bytes]; exact hb⟩
  | succ n ih =>
    intro cont
    ext h
    rw [stackFrameSlotsCont]
    simp only [SepProp.holds_sepExists_iff, ih, pure_sepConj_holds]
    have e1 : (k + n + 2) * 8 = 8 * (k + n + 1) + 8 := by omega
    have e2 : 8 * (k + (n + 1) + 1) = 8 * (k + n + 1) + 8 := by omega
    have key : ∀ (v : BitVec 64) (bs : List (BitVec 8)),
        ((sp - BitVec.ofNat 64 ((k + n + 2) * 8)) ↦₆₄ v) ∗
          ((sp - BitVec.ofNat 64 (8 * (k + n + 1))) ↦ₛ bs) =
        ((sp - BitVec.ofNat 64 (8 * (k + (n + 1) + 1))) ↦ₛ (unpack64 v ++ bs)) := by
      intro v bs
      rw [e1, e2, pointsToBytes_append, pointsTo64_eq_bytes, unpack64_length,
        show BitVec.ofNat 64 8 = 8#64 from rfl, sub_add8]
    constructor
    · rintro ⟨v, bs, hl, hb⟩
      rw [key] at hb
      exact ⟨_, by simp [hl]; omega, hb⟩
    · rintro ⟨bs, hl, hb⟩
      obtain ⟨v, hv⟩ := bytes8_word (bs.take 8) (by simp; omega)
      refine ⟨v, bs.drop 8, by simp; omega, ?_⟩
      rw [key, hv, List.take_append_drop]
      exact hb

theorem frame_eq (sp : BitVec 64) (N : Nat) (h8 : N % 8 = 0) (h0 : 0 < N) :
    stackFrameAt sp N = ∃∗ bs : List (BitVec 8), ⌜bs.length = N⌝ ∗ ((sp - BitVec.ofNat 64 N) ↦ₛ bs) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 8 * (n + 1) := ⟨N / 8 - 1, by omega⟩
  unfold stackFrameAt
  rw [if_neg (by simp; omega), if_pos (by simpa using h8)]
  unfold stackFrameSlotsFrom
  rw [show N / 8 = n + 1 by omega, slots_eq]
  simp only [Nat.zero_add, ← hn]

/-- The contracts' `stackFrame s N` (a region) as stack slots. -/
theorem region_frame (s : State) (N : Nat) (h8 : N % 8 = 0) (h0 : 0 < N) (hN : N < 2 ^ 64) :
    stackFrame s N = stackFrameAt s.sp N := by
  rw [frame_eq _ N h8 h0]
  unfold stackFrame
  ext h
  constructor
  · intro hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes _ N hN h hh
    exact ⟨bs, hb⟩
  · rintro ⟨bs, hb⟩
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    have := bytes_entails_memRegion (s.sp - BitVec.ofNat 64 N) bs h hb
    rwa [hl] at this

/-- The top `a` bytes and the `b` bytes below them. -/
theorem frame_split (sp : BitVec 64) (a b N : Nat) (hN : N = a + b) (ha : a % 8 = 0) (ha0 : 0 < a)
    (hb : b % 8 = 0) (hb0 : 0 < b) :
    stackFrameAt sp N = stackFrameAt (sp - BitVec.ofNat 64 a) b ∗ stackFrameAt sp a := by
  subst hN
  rw [frame_eq sp (a + b) (by omega) (by omega), frame_eq _ b hb hb0, frame_eq sp a ha ha0]
  have e1 : sp - BitVec.ofNat 64 a - BitVec.ofNat 64 b = sp - BitVec.ofNat 64 (a + b) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 a = x; generalize BitVec.ofNat 64 b = y
    bv_omega
  have e2 : sp - BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 b = sp - BitVec.ofNat 64 a := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 a = x; generalize BitVec.ofNat 64 b = y
    bv_omega
  ext h
  simp only [sepExists_sepConj, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨bs, hh⟩
    obtain ⟨hl, hh⟩ := pure_sepConj_holds.mp hh
    rw [pointsToBytes_split _ bs b (by omega), e2] at hh
    refine ⟨bs.take b, ?_⟩
    rw [sepConj_assoc, pure_sepConj_holds]
    refine ⟨by simp; omega, ?_⟩
    rw [e1, sepConj_comm, sepExists_sepConj, SepProp.holds_sepExists_iff]
    refine ⟨bs.drop b, ?_⟩
    rw [sepConj_assoc, pure_sepConj_holds]
    refine ⟨by simp; omega, ?_⟩
    rw [sepConj_comm]; exact hh
  · rintro ⟨l, hh⟩
    rw [sepConj_assoc, pure_sepConj_holds] at hh
    obtain ⟨hl, hh⟩ := hh
    rw [sepConj_comm, sepExists_sepConj, SepProp.holds_sepExists_iff] at hh
    obtain ⟨u, hh⟩ := hh
    rw [sepConj_assoc, pure_sepConj_holds] at hh
    obtain ⟨hu, hh⟩ := hh
    refine ⟨l ++ u, ?_⟩
    rw [pure_sepConj_holds, pointsToBytes_append, hl, e2, ← e1, sepConj_comm]
    exact ⟨by simp; omega, hh⟩

/-! ## Stores and loads of single cells -/

/-! ## Words inside readable bytes -/

theorem eq_of_bytes64 {x y : BitVec 64}
    (h : ∀ j, j < 8 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod] using this

theorem eq_of_bytes32 {x y : BitVec 32}
    (h : ∀ j, j < 4 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod] using this

theorem read64_word {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (w : BitVec 64) (hn : off + 8 ≤ bs.length) (e : (bs.drop off).take 8 = leBytes 8 w) :
    m.read64 (a + BitVec.ofNat 64 off) = w := by
  apply eq_of_bytes64; intro j hj
  rw [read64_of h off hn j hj]
  have := congrArg (fun l : List (BitVec 8) => l[j]?) e
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [leBytes_length]; omega),
    Option.some.injEq, leBytes_getElem] at this
  exact this

theorem read32_word {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (w : BitVec 32) (hn : off + 4 ≤ bs.length) (e : (bs.drop off).take 4 = leBytes 4 w) :
    m.read32 (a + BitVec.ofNat 64 off) = w := by
  apply eq_of_bytes32; intro j hj
  rw [read32_of h off hn j hj]
  have := congrArg (fun l : List (BitVec 8) => l[j]?) e
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [leBytes_length]; omega),
    Option.some.injEq, leBytes_getElem] at this
  exact this

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_movz32' (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  rw [ex_movz32 _ hd]
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, BitVec.getLsbD_of_ge imm i (by omega)]

end exec

end AesGcmCtFw

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Relocation pairs, through the words -/

theorem gotPair_of {off : Nat} {r1 r2 : RelocEntry} {w1 w2 : BitVec 32}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2)
    (hc : (r1.kind == .adrGotPage && r2.kind == .ld64GotLo12Nc &&
      r1.sym == r2.sym && r1.addend == 0 && r2.addend == 0 &&
      isAdrpWord w1 && isLdr64UnsignedWord w2 &&
      (w1 &&& 0x1f#32) == (w2 &&& 0x1f#32) &&
      ((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32) &&
      (w1 &&& 0x1f#32) != 0x1f#32) = true) : T.gotPairAt off = true := by
  unfold CodeBlock.gotPairAt
  rw [h1, h2]; simp only [hw1, hw2]; exact hc

theorem relax_of {off : Nat} {r1 r2 : RelocEntry} {w1 w2 : BitVec 32}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2)
    (hc : (r1.kind == .adrpHi21 && r2.kind == .addLo12 && r1.sym == r2.sym && r1.addend == r2.addend &&
      isAdrpWord w1 && isAddImm64Word w2 && (w1 &&& 0x1f#32) == (w2 &&& 0x1f#32) &&
      ((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32) && (w1 &&& 0x1f#32) != 0x1f#32) = true) :
    T.relaxableAt off = true := by
  unfold CodeBlock.relaxableAt
  rw [h1, h2]; simp only [hw1, hw2]; exact hc

/-! ## The engine of the provider context -/

theorem uAt_congr (n : Nat) (a b : List (BitVec 8)) (i j : Nat)
    (h : ∀ k, k < n → a.getD (i + k) 0 = b.getD (j + k) 0) : uAt n a i = uAt n b j := by
  unfold uAt
  suffices ∀ l : List Nat, (∀ k ∈ l, k < n) →
      l.foldr (fun i_1 acc => acc * 256 + (a.getD (i + i_1) 0).toNat) 0 =
      l.foldr (fun i_1 acc => acc * 256 + (b.getD (j + i_1) 0).toNat) 0 from
    this _ (fun k hk => List.mem_range.mp hk)
  intro l hl
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons]
    rw [ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)), h x (hl x (by simp))]


theorem add_sub_self' (a t : BitVec 64) : a + (t - a) = t := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

theorem uAt_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  simp only [uAt, unpack64, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
    Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-! ## The provider table in the data object -/

theorem two_write {m : Memory} {a b x y : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F) (x' y' : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      ((m.write64 a x').write64 b y' ⊨ (a ↦₆₄ x') ∗ (b ↦₆₄ y') ∗ F) := by
  have h1 := sat64_read hs
  have hb : m ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq hs (by ac_rfl)
  have h2 := sat64_read hb
  have w1 := sat64_write hs x'
  have w1' : m.write64 a x' ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ x') ∗ F) := Satisfies.of_eq w1 (by ac_rfl)
  have w2 := sat64_write w1' y'
  exact ⟨h1.2.2, h2.2.2, Satisfies.of_eq w2 (by ac_rfl)⟩

end AesGcmCtFw
end

section
/-! # Two runs in lock step: the rules behind every constant-time proof of this mission

`Leakage.ObsEquiv prog arity stop₁ stop₂ s₁ s₂` says the runs from `s₁` and `s₂` reveal the same
observations and stop together. It is proved backwards, one step of both runs at a time:

* `oe_stop`: both runs have stopped;
* `oe_exec`: both runs fetch the same instruction at the same `pc`, it reveals the same values in
  both (`leakedValues`), and the successors are again observationally equivalent;
* `oe_hook`: both runs enter the same hooked function with the same revealed arguments, and the
  hook's results are observationally equivalent;
* `ct_of_rel`: a lemma of the shape "for every pair of related entry states and every continuation
  that is fine on related return states, the pair is fine" gives `ct_subroutine_ok`.

Stop conditions only need to agree on states with equal `pc`, `sp` and status (`StopCompat`);
`SubroutineStop a₁`, `SubroutineStop a₂` do when `a₁`, `a₂` agree on `lr` and `sp`
(`stopCompat_sub`). Loops are plain induction over the iteration index, and a call to a function of
the library is the callee's relational lemma applied with the caller's continuation. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Leakage

export AesGcmDebianCt (StopCompat)

/-! ## Determinism of a step -/

theorem externAt_none_of_fetch {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : p.fetchMem m pc = some i) : p.externAt? pc = none := by
  unfold Program.fetchMem at h
  cases hx : p.externAt? pc with
  | none => rfl
  | some f => simp [hx] at h

theorem fetch_none_of_extern {p : Program} {m : Memory} {pc : BitVec 64} {f : State → State}
    (h : p.externAt? pc = some f) : p.fetchMem m pc = none := by
  unfold Program.fetchMem; simp [h]

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

theorem step_hook_eq {p : Program} {s s' : State} {f : State → State}
    (he : p.externAt? s.pc = some f) (hk : s.mem.KeepsFrozen (f s).mem)
    (hy : (f s).symtab = s.symtab) (hs : Step p s s') : s' = f s := by
  cases hs with
  | exec _ h_fetch => rw [fetch_none_of_extern he] at h_fetch; cases h_fetch
  | halt_unmapped _ _ h_ext => rw [he] at h_ext; cases h_ext
  | externHook _ h_ext => rw [he] at h_ext; cases h_ext; rfl
  | extern_fault _ h_ext h_nkeep => rw [he] at h_ext; cases h_ext; exact absurd ⟨hk, hy⟩ h_nkeep

/-! ## The observation of one step -/

theorem hookName_none {p : Program} {pc : BitVec 64} (h : p.externAt? pc = none) :
    hookName? p pc = none := by
  unfold Program.externAt? Program.hookAtOff? at h
  rw [Option.or_eq_none_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.findSome?_eq_none_iff] at h1 h2
  unfold hookName?
  rw [Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
  constructor
  · rintro ⟨n, o⟩ hx
    have := h1 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all
  · rintro ⟨n, o⟩ hx
    have := h2 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all

theorem stepObs_exec {p : Program} {ar : String → Nat} {s : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) : stepObs p ar s = (s.pc, leakedValues i s) := by
  unfold stepObs
  rw [hookName_none (externAt_none_of_fetch hf), hf]

theorem stepObs_hook_eq {p : Program} {ar : String → Nat} {s₁ s₂ : State} {f : State → State}
    (hpc : s₁.pc = s₂.pc) (he : p.externAt? s₁.pc = some f)
    (hargs : ∀ n, args (ar n) s₁ = args (ar n) s₂) : stepObs p ar s₁ = stepObs p ar s₂ := by
  have he2 : p.externAt? s₂.pc = some f := hpc ▸ he
  unfold stepObs
  rw [← hpc]
  cases hn : hookName? p s₁.pc with
  | some n => simp only [hargs n]
  | none => simp only [fetch_none_of_extern he, fetch_none_of_extern (m := s₂.mem) he]

/-- `args k` reads `x0 … x(k-1)`; equal argument registers below `K` and arities at most `K`
give equal revealed arguments. -/
theorem args_eq_of {ar : String → Nat} {K : Nat} (hK : ∀ n, ar n ≤ K) {s₁ s₂ : State}
    (h : ∀ i < K, s₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = s₂.readReg64 (.gpr (BitVec.ofNat 5 i))) :
    ∀ n, args (ar n) s₁ = args (ar n) s₂ := by
  intro n
  unfold args
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact h i (by have := hK n; omega)

/-! ## Stop conditions -/

/-! ## Observational equivalence, backwards -/

section rules
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}


/-- One step of the simulation: the stops agree, the observations agree, and each step of the
first run is matched by a step of the second to states again included. -/
theorem obsIncluded_of_step {s₁ s₂ : State} (hstop : stop₁ s₁ ↔ stop₂ s₂)
    (hobs : stepObs p ar s₁ = stepObs p ar s₂)
    (hstep : ∀ s₁', Step p s₁ s₁' → ∃ s₂', Step p s₂ s₂' ∧ ObsIncluded p ar stop₁ stop₂ s₁' s₂') :
    ObsIncluded p ar stop₁ stop₂ s₁ s₂ := by
  intro t f₁ hr
  cases hr with
  | refl => exact ⟨s₂, ObsUntil.refl s₂, hstop⟩
  | @step _ s₁' _ t' hc hs hrest =>
    obtain ⟨s₂', hs₂, hinc⟩ := hstep s₁' hs
    obtain ⟨f₂, hr₂, hiff⟩ := hinc t' f₁ hrest
    refine ⟨f₂, ?_, hiff⟩
    rw [hobs]
    exact ObsUntil.step (fun h => hc (hstop.mpr h)) hs₂ hr₂

/-- Both runs execute instruction `i`, fetched at the same `pc`, revealing the same values. -/
theorem oe_exec (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {i : Instr}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (hf1 : p.fetchMem s₁.mem s₁.pc = some i) (hf2 : p.fetchMem s₂.mem s₂.pc = some i)
    (hl : leakedValues i s₁ = leakedValues i s₂)
    (h : ObsEquiv p ar stop₁ stop₂ (p.evalInst i s₁) (p.evalInst i s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := by
    rw [stepObs_exec hf1, stepObs_exec hf2, hpc, hl]
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_exec_eq hf1 hs]
    exact ⟨_, Step.exec hr2 hf2, h.1⟩
  · intro s₂' hs
    rw [step_exec_eq hf2 hs]
    exact ⟨_, Step.exec hr1 hf1, h.2⟩

/-- Both runs enter the hooked function `f` at the same `pc` with the same revealed arguments;
the hook keeps frozen memory and the symbol table in both. -/
theorem oe_hook (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {f : State → State}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (he : p.externAt? s₁.pc = some f)
    (hargs : ∀ n, args (ar n) s₁ = args (ar n) s₂)
    (hk1 : s₁.mem.KeepsFrozen (f s₁).mem) (hy1 : (f s₁).symtab = s₁.symtab)
    (hk2 : s₂.mem.KeepsFrozen (f s₂).mem) (hy2 : (f s₂).symtab = s₂.symtab)
    (h : ObsEquiv p ar stop₁ stop₂ (f s₁) (f s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have he2 : p.externAt? s₂.pc = some f := hpc ▸ he
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := stepObs_hook_eq hpc he hargs
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_hook_eq he hk1 hy1 hs]
    exact ⟨_, Step.externHook hr2 he2 hk2 hy2, h.1⟩
  · intro s₂' hs
    rw [step_hook_eq he2 hk2 hy2 hs]
    exact ⟨_, Step.externHook hr1 he hk1 hy1, h.2⟩

/-- A hook meeting a contract: both runs satisfy its precondition (with their own frames); the
continuation gets both outcomes. -/
theorem oe_hookOk {α : Type} {spec : Spec α} (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State}
    {f : State → State} (hok : HookOk f spec)
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (ha1 : s₁.spAligned = true) (ha2 : s₂.spAligned = true)
    (he : p.externAt? s₁.pc = some f)
    (hargs : ∀ n, args (ar n) s₁ = args (ar n) s₂)
    (x₁ x₂ : α) (R₁ R₂ : SepProp)
    (hpre1 : s₁.mem ⊨ spec.pre x₁ s₁ ∗ R₁) (hpre2 : s₂.mem ⊨ spec.pre x₂ s₂ ∗ R₂)
    (h : SubroutineOutcome spec x₁ R₁ s₁ (f s₁) → SubroutineOutcome spec x₂ R₂ s₂ (f s₂) →
      ObsEquiv p ar stop₁ stop₂ (f s₁) (f s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  obtain ⟨hk1, hy1, ho1⟩ := hok x₁ R₁ s₁ hr1 hpre1 ha1
  obtain ⟨hk2, hy2, ho2⟩ := hok x₂ R₂ s₂ hr2 hpre2 ha2
  exact oe_hook hc hpc hsp hr1 hr2 he hargs hk1 hy1 hk2 hy2 (h ho1 ho2)

theorem oe_congr {s₁ s₂ t₁ t₂ : State} (e1 : s₁ = t₁) (e2 : s₂ = t₂)
    (h : ObsEquiv p ar stop₁ stop₂ t₁ t₂) : ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  subst e1 e2; exact h

end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesGcmCtFw
end

section
/-! # Contracts, calls and hooks on two runs

The mission's judgment is `ctCallOk` / `ctPublicCallOk` (bundle `AesGcmDebianCt_Calls`).

**Proving one**: `publicCallOk_intro name off` / `callOk_intro` leave `CallCT` at the address
`pl.base + off`, with `EnvOk`; then `intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hpub hp₁ hp₂ hk`,
rewrite each state as `mkS …` (`mkS_self`) and step both runs (`rstep`, `rstepS`, `rstepC`,
`oe_chain`); at the return use `ret_of` and `hk`.

**Using one** (a call site): `call_of h name off` turns the callee's published theorem into `CallCT`
at its offset; `rstep` the `bl` (or `b`, a tail call) with `fetch_bl` / `fetch_b`, and apply the
`CallCT` with the caller's frames: its continuation receives `Ret` and the callee's post.

**`memcpy` / `memset`**: `oe_extern` runs both states through the hook, which reveals only its
three arguments. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj Leakage AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (MemcpyOk MemsetOk)

/-! ## Contracts -/

theorem symbol_mem {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    name ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst := by
  unfold lookup at h
  cases e : opensslDebianAesGcmCtText.symbols.find? (fun p => p.1 == name) with
  | none =>
    first
    | (simp [e] at h; done)
    | exact absurd h (by simp_all)
  | some p =>
    have h1 := List.mem_of_find?_eq_some e
    have h2 := List.find?_some e
    exact List.mem_map.mpr ⟨p, h1, by simpa using h2⟩

/-- To prove an internal contract: prove `CallCT` at the function's offset. -/
theorem callOk_intro {α : Type} {name : String} {n : Nat} {pre : Placement → α → State → SepProp}
    {Pub : α → α → Prop} {Post : Placement → CallPost α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctCallOk name n pre Pub Post := by
  refine ⟨symbol_mem hsym, fun pl ex hE => ?_⟩
  rw [show lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off from fnAddr_of hsym]
  exact h pl ex hE

/-- To prove an exported function's contract. -/
theorem publicCallOk_intro {α : Type} {name : String} {n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : Placement → CallPost α}
    (off : Nat) (hx : name ∈ lib.exports)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctPublicCallOk name n pre Pub Post :=
  ⟨hx, callOk_intro off hsym h⟩

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-- Both runs execute instruction `i` at the same `pc`, revealing the same values. -/
theorem rstep (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {pc sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hf1 : (P pl ex).fetchMem m1 pc = some i) (hf2 : (P pl ex).fetchMem m2 pc = some i)
    (hl : leakedValues i (mkS s1 pc r1 sp ps1 m1 v1) = leakedValues i (mkS s2 pc r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s1 pc r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s2 pc r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ (mkS s1 pc r1 sp ps1 m1 v1) (mkS s2 pc r2 sp ps2 m2 v2) :=
  oe_exec (i := i) hc rfl rfl h1 h2 hf1 hf2 hl h

/-- `rstepS` for a store: the continuation also gets the code still loaded in both memories. -/
theorem rstepC (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL1 : (P pl ex).CodeLoaded m1)
    (hCL2 : (P pl ex).CodeLoaded m2)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[k]? = some w) (hoff : off = F + 4 * k ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)).mem →
      (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2)).mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  have f1 := fetch_slice hP hCL1 S k off hw hoff hr hd
  have f2 := fetch_slice hP hCL2 S k off hw hoff hr hd
  refine rstep hc h1 h2 f1 f2 hl (h ?_ ?_)
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s1 _ r1 sp ps1 m1 v1) h1 f1)
      (Steps.refl _)) hCL1
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s2 _ r2 sp ps2 m2 v2) h2 f2)
      (Steps.refl _)) hCL2

/-! ## Hooked external functions -/

/-- Both runs are at the stub of the external function `e`, with equal `sp` and equal `x0`–`x2`
(all a hook reveals: `arity` is at most 3), each meeting the precondition of a contract the hook
satisfies. The continuation gets the hook and both outcomes. -/
theorem oe_extern {α : Type} {spec : Spec α} (hE : EnvOk pl ex) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) (hs : HookSat ex e spec)
    (hc : StopCompat stop₁ stop₂) {c1 c2 : State}
    (pc1 : c1.pc = pl.ρ e) (pc2 : c2.pc = pl.ρ e)
    (run1 : c1.status = .Running) (run2 : c2.status = .Running) (sp : c1.sp = c2.sp)
    (al1 : c1.spAligned = true) (al2 : c2.spAligned = true) (args : ArgsEq 3 c1 c2)
    (x1 x2 : α) (R1 R2 : SepProp)
    (pre1 : c1.mem ⊨ spec.pre x1 c1 ∗ R1) (pre2 : c2.mem ⊨ spec.pre x2 c2 ∗ R2)
    (k : ∀ f : State → State, ex e = some f →
      SubroutineOutcome spec x1 R1 c1 (f c1) → SubroutineOutcome spec x2 R2 c2 (f c2) →
      ObsEquiv (P pl ex) arity stop₁ stop₂ (f c1) (f c2)) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ c1 c2 := by
  obtain ⟨f, hf, hok⟩ := hs
  have hext : (P pl ex).externAt? c1.pc = some f := by
    rw [pc1, hook_extern (linkOk hE) e he, hf]
  refine oe_hookOk hc hok (pc1.trans pc2.symm) sp run1 run2 al1 al2 hext ?_ x1 x2 R1 R2 pre1 pre2
    (k f hf)
  refine args_eq_of (K := 3) (fun n => ?_) (fun i hi => ?_)
  · unfold arity; split <;> [omega; split <;> omega]
  · have h31 : BitVec.ofNat 5 i ≠ 31#5 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [readGpr_eq c1 _ h31, readGpr_eq c2 _ h31]
    exact args _ (by simp only [BitVec.toNat_ofNat]; omega)

end step

end AesGcmCtFw
end

section
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

/-! ## `Good` per instruction shape -/

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl


/-! ## Permissions survive stores -/

/-- `m'` permits every access that `m` permits. -/
def Mono (m m' : Memory) : Prop :=
  ∀ a n, (m.canRead a n = true → m'.canRead a n = true) ∧
    (m.canWrite a n = true → m'.canWrite a n = true)

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

end AesGcmCtFw
end

section
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

/-! ## The signed conditions after `cmp a, b` -/

end AesGcmCtFw
end

section
/-! # Two runs through a straight-line block

`PEq s₁ s₂`: equal `pc`, `sp`, general registers and flags. For the instructions this kernel
executes (`pubOk`), `PEq` states leak the same values and stay `PEq`: no instruction moves memory or
vector contents into a general register or the flags. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtFw

end AesGcmCtFw
end

section
/-! # The block rule

Two runs in `PEq` states, both permitted to run the block `is` (`chain`), reveal the same
observations through it and are again `PEq` after it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtFw

section
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}

end
end AesGcmCtFw
end

section
/-! # Computed side conditions of the straight-line blocks

* `checkSeg`: every access of a block lies in one of the given regions, relative to the base
  registers (computed from the instruction list), so the block is permitted (`chain_fast`).
* `runI_regs`: a register no instruction writes is unchanged.
* `runI_filter`: registers, `sp` and flags after a block are those after its non-vector
  instructions.
* `slice_sub`: a part of a code slice. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage

/-! ## Register frames -/

/-! ## Permissions of a block -/

/-! ## Slices -/

end AesGcmCtFw
end

section
/-! # Two runs agreeing on public registers

`Ag P fl s₁ s₂`: equal `sp`, equal general registers in `P`, and equal flags when `fl`. An
instruction passes `checkStep P fl` when everything it reads (the registers that decide an address
or a result, and the flags if it uses them) is public; it then leaks the same values in both runs,
and its results are public again (`ag_step`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtFw

end AesGcmCtFw
end

section
/-! # The block rule with public registers only

`oe_chainT`: two runs that agree on `pc`, `sp`, the public registers `P` (and the flags when `fl`)
run a straight-line block passing `checkRun` — every address and flag use depends on public values
only — and both permitted (`chain`, from `chain_fast` or the `ex_*` shapes). They reveal the same
observations, and afterwards agree on the registers `checkRun` computes. The block may contain
only the instructions of `pubOk` (SIMD and its loads/stores, integer ALU). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj Leakage

section
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}

end
end AesGcmCtFw
end

section
/-! # Shared lemmas of the `gcm128.c` constant-time proofs (`init`, `setiv`, `aad`, `finish`, `tag`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.A

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- Three argument registers. -/
theorem argsEq3 {c₁ c₂ : State} (h0 : c₁.regs.regs 0#5 = c₂.regs.regs 0#5)
    (h1 : c₁.regs.regs 1#5 = c₂.regs.regs 1#5) (h2 : c₁.regs.regs 2#5 = c₂.regs.regs 2#5) :
    ArgsEq 3 c₁ c₂ := by
  intro k hk
  have : k = 0#5 ∨ k = 1#5 ∨ k = 2#5 := by
    have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 := by omega
    rcases this with h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
  rcases this with rfl | rfl | rfl <;> assumption

/-- What a hook with an ordinary-return contract leaves: the machine is back at `x30` with the same
stack pointer, `x19`–`x29` kept, the code loaded and the postcondition in memory. -/
theorem extern_ret {pl : Placement} {ex : String → Option (State → State)} {α : Type}
    {spec : Spec α} {x : α} {R : SepProp} {c : State} {f : State → State} {e : String}
    (hs : HookSat ex e spec) (hf : ex e = some f)
    (hat : (P pl ex).externAt? c.pc = some f)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x k s s', spec.onExit x k s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    (hrun : c.status = .Running) (hpre : c.mem ⊨ spec.pre x c ∗ R) (hal : c.spAligned = true)
    (hCL : (P pl ex).CodeLoaded c.mem)
    (hout : SubroutineOutcome spec x R c (f c)) :
    (f c).pc = c.regs.regs 30#5 ∧ (f c).sp = c.sp ∧ (f c).status = .Running ∧
    (P pl ex).CodeLoaded (f c).mem ∧
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → (f c).regs.regs k = c.regs.regs k) ∧
    ((f c).mem ⊨ spec.post x c (f c) ∗ R) := by
  obtain ⟨g, hg, hok⟩ := hs
  rw [hf] at hg
  cases hg
  obtain ⟨hkf, hsym, _⟩ := hok x R c hrun hpre hal
  have hst : Steps (P pl ex) c (f c) :=
    Steps.step (Step.externHook hrun hat hkf hsym) (Steps.refl _)
  have hC := codeLoaded_steps hst hCL
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hp⟩ | ⟨code, _, hx⟩ | ⟨_, ho⟩
  rotate_left
  · rw [hpan] at hp; exact (sat_false hp).elim
  · rw [hexit] at hx; exact (sat_false hx).elim
  · rw [hoom] at ho; exact (sat_false ho).elim
  refine ⟨?_, hspf, hrunf, hC, ?_, hpost⟩
  · rw [hpcf]; rfl
  · intro k h1 h2
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, _⟩ := hcs
    have g : ∀ i : BitVec 5, i ≠ 31#5 → (f c).readReg64 (.gpr i) = c.readReg64 (.gpr i) →
        (f c).regs.regs i = c.regs.regs i := by
      intro i hi h
      rwa [readGpr_eq _ i hi, readGpr_eq _ i hi] at h
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    have : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨
        j = 28 ∨ j = 29 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [g _ (by decide) c19, g _ (by decide) c20, g _ (by decide) c21, g _ (by decide) c22,
      g _ (by decide) c23, g _ (by decide) c24, g _ (by decide) c25, g _ (by decide) c26,
      g _ (by decide) c27, g _ (by decide) c28, g _ (by decide) c29]

theorem frame48 (sp : BitVec 64) :
    stackFrameAt sp 48 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64,
      ∃∗ v3 : BitVec 64, ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64,
      ((sp - 48#64) ↦₆₄ v0) ∗ ((sp - 40#64) ↦₆₄ v1) ∗ ((sp - 32#64) ↦₆₄ v2) ∗
      ((sp - 24#64) ↦₆₄ v3) ∗ ((sp - 16#64) ↦₆₄ v4) ∗ ((sp - 8#64) ↦₆₄ v5) := rfl

/-! ## Instructions and memory (ported from mission B) -/

/-! ## Carving a slice out of owned bytes -/

/-! ## Extra instructions -/

variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_tbz32 (t : BitVec 5) (ht : t ≠ 31#5) (bit : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) bit off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD bit = false then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD bit <;> simp [execInstWithSvc, ht, h]

end exec

/-! ## One instruction in both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-- The instruction at text offset `off` of a slice, in both runs: its two evaluations are given as
equations to abstract states. The continuation gets the code still loaded. -/
theorem st (hc : StopCompat stop₁ stop₂) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (off : Nat) {w : BitVec 32} {ins : Instr} {s1 s2 t1 t2 : State}
    {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128}
    (hw : W[(off - F) / 4]? = some w) (hoff : F ≤ off ∧ (off - F) % 4 = 0 ∧ off % 4 = 0 ∧
      off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (h1 : s1.status = .Running)
    (h2 : s2.status = .Running) (hC1 : (P pl ex).CodeLoaded m1) (hC2 : (P pl ex).CodeLoaded m2)
    (e1 : execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) = t1)
    (e2 : execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) = t2)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : (P pl ex).CodeLoaded t1.mem → (P pl ex).CodeLoaded t2.mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂ t1 t2) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  subst e1 e2
  exact rstepC hc h1 h2 hP hC1 hC2 S ((off - F) / 4) off w ins hw
    ⟨by omega, hoff.2.2.1, hoff.2.2.2⟩ hr hd hl h

end step


/-! ## `GCM128_CONTEXT` field by field -/

/-- The fields of a context: the words the code loads are words. -/
structure CV where
  Y : List (BitVec 8)
  EKi : List (BitVec 8)
  EK0 : List (BitVec 8)
  L : BitVec 64
  M : BitVec 64
  X : List (BitVec 8)
  H : List (BitVec 8)
  HT : List (BitVec 8)
  HR : List (BitVec 8)
  gi : List (BitVec 8)
  gh : BitVec 64
  gm : BitVec 64
  mres : List (BitVec 8)
  ares : List (BitVec 8)
  blk : BitVec 64
  key : BitVec 64
  Xn : List (BitVec 8)

structure CV.WF (v : CV) : Prop where
  Y : v.Y.length = 16
  EKi : v.EKi.length = 16
  EK0 : v.EK0.length = 16
  X : v.X.length = 16
  H : v.H.length = 16
  HT : v.HT.length = 192
  HR : v.HR.length = 64
  gi : v.gi.length = 8
  mres : v.mres.length = 4
  ares : v.ares.length = 4
  Xn : v.Xn.length = 48

def CV.list (v : CV) : List (BitVec 8) :=
  v.Y ++ (v.EKi ++ (v.EK0 ++ (unpack64 v.L ++ (unpack64 v.M ++ (v.X ++ (v.H ++ (v.HT ++
  (v.HR ++ (v.gi ++ (unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++ (v.ares ++
  (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn)))))))))))))))

def CV.mem (v : CV) (c : BitVec 64) : SepProp :=
  (c ↦ₛ v.Y) ∗ ((c + 16#64) ↦ₛ v.EKi) ∗ ((c + 32#64) ↦ₛ v.EK0) ∗ ((c + 48#64) ↦₆₄ v.L) ∗
  ((c + 56#64) ↦₆₄ v.M) ∗ ((c + 64#64) ↦ₛ v.X) ∗ ((c + 80#64) ↦ₛ v.H) ∗
  ((c + 96#64) ↦ₛ v.HT) ∗ ((c + 288#64) ↦ₛ v.HR) ∗ ((c + 352#64) ↦ₛ v.gi) ∗
  ((c + 360#64) ↦₆₄ v.gh) ∗ ((c + 368#64) ↦₆₄ v.gm) ∗ ((c + 376#64) ↦ₛ v.mres) ∗
  ((c + 380#64) ↦ₛ v.ares) ∗ ((c + 384#64) ↦₆₄ v.blk) ∗ ((c + 392#64) ↦₆₄ v.key) ∗
  ((c + 400#64) ↦ₛ v.Xn)

theorem CV.length {v : CV} (h : v.WF) : v.list.length = 448 := by
  simp only [CV.list, List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT,
    h.HR, h.gi, h.mres, h.ares, h.Xn]

theorem CV.mem_eq {v : CV} (h : v.WF) (c : BitVec 64) : (c ↦ₛ v.list) = v.mem c := by
  have a : ∀ (x y : Nat), c + BitVec.ofNat 64 x + BitVec.ofNat 64 y = c + BitVec.ofNat 64 (x + y) :=
    fun x y => add_add_ofNat c x y
  simp only [CV.list, CV.mem, pointsToBytes_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H,
    h.HT, h.HR, h.gi, h.mres, h.ares, pointsTo64_eq_bytes, a, Nat.reduceAdd]

theorem uAt_mid (n off : Nat) (pre w post : List (BitVec 8)) (h : pre.length = off)
    (hw : w.length = n) : uAt n (pre ++ (w ++ post)) off = uAt n w 0 := by
  refine uAt_congr n _ _ _ _ ?_
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
    show off + k - pre.length = 0 + k by omega]

theorem CV.at360 {v : CV} (h : v.WF) : uAt 8 v.list 360 = v.gh.toNat := by
  have := uAt_mid 8 360 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi) (unpack64 v.gh) (unpack64 v.gm ++ (v.mres ++ (v.ares ++
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn))))) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at368 {v : CV} (h : v.WF) : uAt 8 v.list 368 = v.gm.toNat := by
  have := uAt_mid 8 368 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh) (unpack64 v.gm) (v.mres ++ (v.ares ++
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn)))) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at376 {v : CV} (h : v.WF) : uAt 4 v.list 376 = uAt 4 v.mres 0 := by
  have := uAt_mid 4 376 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm) v.mres (v.ares ++
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn))) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi]) h.mres
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at380 {v : CV} (h : v.WF) : uAt 4 v.list 380 = uAt 4 v.ares 0 := by
  have := uAt_mid 4 380 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm ++ v.mres) v.ares
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn)) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi, h.mres]) h.ares
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at384 {v : CV} (h : v.WF) : uAt 8 v.list 384 = v.blk.toNat := by
  have := uAt_mid 8 384 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm ++ v.mres ++ v.ares) (unpack64 v.blk)
    (unpack64 v.key ++ v.Xn) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi, h.mres, h.ares]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at392 {v : CV} (h : v.WF) : uAt 8 v.list 392 = v.key.toNat := by
  have := uAt_mid 8 392 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm ++ v.mres ++ v.ares ++ unpack64 v.blk)
    (unpack64 v.key) v.Xn (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi, h.mres, h.ares]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

/-- The fields of a context that meets `CtxOk`. -/
structure CV.Ok (v : CV) (pl : Placement) (kp : BitVec 64) : Prop where
  wf : v.WF
  gh : v.gh = lib.fnAddr pl "gcm_ghash_v8"
  gm : v.gm = lib.fnAddr pl "gcm_gmult_v8"
  blk : v.blk = lib.fnAddr pl "aes_v8_encrypt"
  key : v.key = kp
  mres : uAt 4 v.mres 0 < 48
  ares : uAt 4 v.ares 0 < 16

theorem CV.Ok.ctx {v : CV} {pl : Placement} {kp : BitVec 64} (h : v.Ok pl kp) :
    CtxOk pl kp v.list :=
  ⟨CV.length h.wf, by rw [CV.at360 h.wf, h.gh], by rw [CV.at368 h.wf, h.gm],
    by rw [CV.at384 h.wf, h.blk], by rw [CV.at392 h.wf, h.key],
    by rw [CV.at376 h.wf]; exact h.mres, by rw [CV.at380 h.wf]; exact h.ares⟩

theorem CV.pub_eq {v : CV} (h : v.WF) : ctxPubBytes v.list =
    (unpack64 v.L ++ unpack64 v.M) ++ (unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++ (v.ares ++
      (unpack64 v.blk ++ unpack64 v.key))))) := by
  have e1 : v.list = (v.Y ++ v.EKi ++ v.EK0) ++ ((unpack64 v.L ++ unpack64 v.M) ++
      ((v.X ++ v.H ++ v.HT ++ v.HR ++ v.gi) ++ ((unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++
      (v.ares ++ (unpack64 v.blk ++ unpack64 v.key))))) ++ v.Xn))) := by
    simp only [CV.list, List.append_assoc]
  have e2 : v.list = (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
      v.HT ++ v.HR ++ v.gi) ++ ((unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++
      (v.ares ++ (unpack64 v.blk ++ unpack64 v.key))))) ++ v.Xn) := by
    simp only [CV.list, List.append_assoc]
  unfold ctxPubBytes
  congr 1
  · rw [e1, List.drop_left' (by simp only [List.length_append, h.Y, h.EKi, h.EK0]),
      List.take_left' (by simp only [List.length_append, unpack64_length])]
  · rw [e2, List.drop_left' (by
        simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
          h.gi]),
      List.take_left' (by
        simp only [List.length_append, unpack64_length, h.mres, h.ares])]

theorem CV.pub_of {v w : CV} (h : v.WF) (k : w.WF) (e : v.L = w.L ∧ v.M = w.M ∧ v.gh = w.gh ∧
    v.gm = w.gm ∧ v.mres = w.mres ∧ v.ares = w.ares ∧ v.blk = w.blk ∧ v.key = w.key) :
    ctxPubBytes v.list = ctxPubBytes w.list := by
  rw [CV.pub_eq h, CV.pub_eq k]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

end AesGcmCtGcm.A
end

section
/-! `CRYPTO_gcm128_init`: text offsets `0xe620`–`0xe6e8`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_CRYPTO_gcm128_init : List (BitVec 32) := [0xd503233f#32, 0xa9bd7bfd#32, 0x910003fd#32, 0xa90153f3#32, 0xaa0003f3#32, 0xaa0203f4#32,
  0xd2803802#32, 0xa9025bf5#32, 0xaa0103f5#32, 0x52800001#32, 0x94000000#32, 0xa9185674#32,
  0x91014276#32, 0xaa1503e2#32, 0xaa1603e1#32, 0xaa1603e0#32, 0xd63f0280#32, 0x90000000#32,
  0xf9400000#32, 0x91058263#32, 0x90000002#32, 0x91000042#32, 0xf900b262#32, 0xb9400004#32,
  0xa9450660#32, 0xdac00c00#32, 0xdac00c21#32, 0xa9050660#32, 0x90000001#32, 0x90000000#32,
  0x91000021#32, 0x91000000#32, 0xa9008460#32, 0x36280124#32, 0x90000002#32, 0xf9400042#32,
  0xf900b262#32, 0x90000000#32, 0xf9400000#32, 0x90000001#32, 0xf9400021#32, 0xa9008061#32,
  0xaa1603e1#32, 0x91018260#32, 0xaa0203f0#32, 0xa94153f3#32, 0xa9425bf5#32, 0xa8c37bfd#32,
  0xd50323bf#32, 0xd61f0200#32]

theorem s_CRYPTO_gcm128_init : Slice 0xe620 w_CRYPTO_gcm128_init := by unfold Slice w_CRYPTO_gcm128_init; decide +kernel

end AesGcmCtFw
end

section
/-! # Relocated instructions in both runs

The GOT rules follow `AesGcmDebianCtGoal.InitKey`, on the shared framework; `adrp_add2` is the
two-run form of the adjacent `ADRP`+`ADD` pair. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.Init

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem ex_rev {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W64 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (Arm64.rev64 (r n))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

/-! ## GOT accesses, in both runs -/

/-- Where the code reads the capability word. -/
def capAddr (pl : Placement) (ca : BitVec 64) : BitVec 64 :=
  if gotDirect pl (armcapSites.headD 0) then pl.ρ "OPENSSL_armcap_P" else ca

theorem armcap_reads {pl : Placement} {ca : BitVec 64} {cap : BitVec 32} {m : Memory}
    {F : SepProp} (hs : m ⊨ armcapRes pl ca cap ∗ F) :
    m.canRead (capAddr pl ca) 4 = true ∧ m.read32 (capAddr pl ca) = cap ∧
      (gotDirect pl (armcapSites.headD 0) = false →
        m.canRead (pl.ρ "OPENSSL_armcap_P") 8 = true ∧
          m.read64 (pl.ρ "OPENSSL_armcap_P") = ca) := by
  have rd4 : ∀ (a : BitVec 64) (F' : SepProp), (m ⊨ (a ↦ᵣ leBytes 4 cap) ∗ F') →
      m.canRead a 4 = true ∧ m.read32 a = cap := by
    intro a F' hs
    have hR := readable_of_ro hs
    have l4 : (leBytes 4 cap).length = 4 := leBytes_length _ _
    refine ⟨?_, ?_⟩
    · have := canRead_slice hR 0 4 (by omega)
      simpa using this
    · have := read32_word hR 0 cap (by omega)
        (by rw [List.drop_zero, List.take_of_length_le (by omega)])
      simpa using this
  unfold armcapRes at hs
  unfold capAddr
  cases hd : gotDirect pl (armcapSites.headD 0)
  · rw [if_neg (by rw [hd]; decide), sepConj_assoc] at hs
    simp only [Bool.false_eq_true, if_false]
    have h4 := rd4 ca ((pl.ρ "OPENSSL_armcap_P" ↦ᵣ bytesLE 8 ca) ∗ F)
      (Satisfies.of_eq hs (by ac_rfl))
    refine ⟨h4.1, h4.2, fun _ => ?_⟩
    have hR := readable_of_ro hs
    have l8 : (bytesLE 8 ca).length = 8 := by simp [bytesLE]
    have e8 : bytesLE 8 ca = leBytes 8 ca := rfl
    refine ⟨?_, ?_⟩
    · have := canRead_slice hR 0 8 (by omega)
      simpa using this
    · have := read64_word hR 0 ca (by omega)
        (by rw [List.drop_zero, List.take_of_length_le (by omega), e8])
      simpa using this
  · rw [if_pos hd] at hs
    simp only [if_true]
    have h4 := rd4 _ F hs
    exact ⟨h4.1, h4.2, fun h => (by cases h)⟩

section got
variable {pl : Placement} {ex : String → Option (State → State)} {stop1 stop2 : State → Prop}

/-- A GOT access the linker relaxed, in both runs. -/
theorem got_direct2 (hc : StopCompat stop1 stop2) (hP : opensslDebianAesGcmCtLib.Placeable pl)
    {off : Nat} {e1 e2 : RelocEntry} (h1 : T.relocAt? off = some e1)
    (h2 : T.relocAt? (off + 4) = some e2) (hg : T.gotPairAt off = true)
    (hd : gotDirect pl off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s1 s2 : State} {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState}
    {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}
    (run1 : s1.status = .Running) (run2 : s2.status = .Running)
    (hCL1 : (P pl ex).CodeLoaded m1) (hCL2 : (P pl ex).CodeLoaded m2)
    (h : ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 (off + 8)) (upd r1 n (T.target pl e1)) sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 (off + 8)) (upd r2 n (T.target pl e1)) sp ps2 m2 v2)) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  obtain ⟨hn, a1, a2, a3, _⟩ := got_site hP hCL1 h1 h2 hg hw1 hw2 hrd
  obtain ⟨_, b1, b2, b3, _⟩ := got_site hP hCL2 h1 h2 hg hw1 hw2 hrd
  cases c1 : pl.relax off
  · have c2 : pl.relax (off + 4) = true := by
      simpa [gotDirect, c1] using hd
    refine rstep hc run1 run2 (a2 c1) (b2 c1) rfl ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine rstep hc run1 run2 (a3 c1 c2) (b3 c1 c2) rfl ?_
    rw [ex_add_imm _ _ hn hn, ex_add_imm _ _ hn hn, upd_upd, upd_upd, upd_same, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl e1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl e1).extractLsb' 0 12).zeroExtend 64 = T.target pl e1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · obtain ⟨f1, f2⟩ := a1 c1
    obtain ⟨g1, g2⟩ := b1 c1
    refine rstep hc run1 run2 f1 g1 rfl ?_
    rw [ex_nop, ex_nop, pc4]
    refine rstep hc run1 run2 f2 g2 rfl ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + BitVec.ofNat 64 (off + 4)), BitVec.sub_add_cancel]
    exact h

/-- The GOT access to `OPENSSL_armcap_P`, in both runs: `xN` gets the same address. -/
theorem got_armcap2 (hc : StopCompat stop1 stop2) (hE : EnvOk pl ex)
    {off : Nat} {e1 e2 : RelocEntry} (h1 : T.relocAt? off = some e1)
    (h2 : T.relocAt? (off + 4) = some e2) (hg : T.gotPairAt off = true)
    (hoff : off ∈ armcapSites) (hsym : T.target pl e1 = pl.ρ "OPENSSL_armcap_P")
    {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s1 s2 : State} {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState}
    {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128} {ca : BitVec 64} {cap1 cap2 : BitVec 32}
    {F1 F2 : SepProp}
    (run1 : s1.status = .Running) (run2 : s2.status = .Running)
    (hCL1 : (P pl ex).CodeLoaded m1) (hCL2 : (P pl ex).CodeLoaded m2)
    (hm1 : m1 ⊨ armcapRes pl ca cap1 ∗ F1) (hm2 : m2 ⊨ armcapRes pl ca cap2 ∗ F2)
    (h : ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 (off + 8)) (upd r1 n (capAddr pl ca)) sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 (off + 8)) (upd r2 n (capAddr pl ca)) sp ps2 m2 v2)) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  have hP := placeable hE
  have huni : gotDirect pl off = gotDirect pl (armcapSites.headD 0) := hE.2.2.1 off hoff
  cases hd : gotDirect pl (armcapSites.headD 0)
  · obtain ⟨hn, _, a2, _, a4⟩ := got_site hP hCL1 h1 h2 hg hw1 hw2 hrd
    obtain ⟨_, _, b2, _, b4⟩ := got_site hP hCL2 h1 h2 hg hw1 hw2 hrd
    have hd' := huni.trans hd
    simp only [gotDirect, Bool.or_eq_false_iff] at hd'
    obtain ⟨c1, c2⟩ := hd'
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl e1) - pageOf (pl.base + BitVec.ofNat 64 off)) =
          pageOf (T.target pl e1) := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
    have e3 : pageOf (T.target pl e1) + (T.target pl e1 &&& 0xfff#64) = T.target pl e1 :=
      pageOf_add_lo _
    have R1 := (armcap_reads hm1).2.2 hd
    have R2 := (armcap_reads hm2).2.2 hd
    refine rstep hc run1 run2 (a2 c1) (b2 c1) rfl ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4, e]
    refine rstep hc run1 run2 (a4 c1 c2) (b4 c1 c2) (by simp [leakedValues, evalAddrMode, hn]) ?_
    rw [ex_ldr64_gpr _ _ hn hn _ (by rw [upd_same, e3, hsym]; exact R1.1),
      ex_ldr64_gpr _ _ hn hn _ (by rw [upd_same, e3, hsym]; exact R2.1),
      upd_upd, upd_upd, upd_same, upd_same, e3, pc4, hsym, R1.2, R2.2]
    have : capAddr pl ca = ca := by unfold capAddr; rw [hd]; rfl
    rw [this] at h
    exact h
  · refine got_direct2 hc hP h1 h2 hg (huni.trans hd) hw1 hw2 hrd run1 run2 hCL1 hCL2 ?_
    have : capAddr pl ca = T.target pl e1 := by unfold capAddr; rw [hd, hsym]; rfl
    rw [this] at h
    exact h

end got

/-- The adjacent `ADRP`+`ADD` pair, relaxed or not, in both runs: `xN` gets the target. -/
theorem adrp_add2 {pl : Placement} {ex : String → Option (State → State)}
    {stop1 stop2 : State → Prop} (hc : StopCompat stop1 stop2)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s1 s2 : State} {sp : BitVec 64} {q1 q2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState}
    {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}
    (run1 : s1.status = .Running) (run2 : s2.status = .Running)
    (hCL1 : (P pl ex).CodeLoaded m1) (hCL2 : (P pl ex).CodeLoaded m2)
    (h : ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 (off + 8)) (upd q1 n (T.target pl r1)) sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 (off + 8)) (upd q2 n (T.target pl r1)) sp ps2 m2 v2)) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 off) q1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) q2 sp ps2 m2 v2) := by
  have key : ∀ m : Memory, (P pl ex).CodeLoaded m → n ≠ 31#5 ∧
      (pl.relax off = false →
        (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
          some (.adr true (.gpr n)
            (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off))) ∧
        (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
          some (.addSubImm .W64 .ADD (.gpr n) (.gpr n) ((T.target pl r1).extractLsb' 0 12)
            false)) ∧
      (pl.relax off = true →
        (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some .nop ∧
        (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
          some (.adr false (.gpr n)
            (T.target pl r1 - (pl.base + BitVec.ofNat 64 (off + 4))))) := by
    intro m hCL
    have hg' := hg
    unfold CodeBlock.relaxableAt at hg'
    rw [h1, h2] at hg'
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, ea⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
    obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
    have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
    have cB : w2 &&& 0xffc00000#32 = 0x91000000#32 := by simpa [isAddImm64Word] using hB
    obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
    obtain ⟨hal2, hlen2, _⟩ := reloc_range hP h2
    have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
    have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
    have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, ea]
    have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
      intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
    have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
      by_cases h4 : 4 ≤ off
      · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · simp
      · simp [h4]
    have hnr2 : T.relaxedAt pl (off + 4) = false := by
      unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [h2]
      split
      · rename_i q1 q2 e1 e2
        cases e1
        simp [k2]
      · rfl
    have hrx : T.relaxedAt pl off = pl.relax off := by
      unfold CodeBlock.relaxedAt; rw [hg]; rfl
    have g1 : r1.kind.isGotOrTlsIe = false := by rw [k1]; rfl
    have g2 : r2.kind.isGotOrTlsIe = false := by rw [k2]; rfl
    have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
        else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
      unfold CodeBlock.patchedWord
      rw [h1]
      simp only [hrx, hprev, g1, hnu, ht1, hw1, Bool.false_and, Bool.false_eq_true, if_false]
      rw [k1]; rfl
    have pw2 : T.patchedWord pl (off + 4) = if pl.relax off then
          adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
        else lo12Word 0 w2 (T.target pl r1) := by
      unfold CodeBlock.patchedWord
      rw [h2]
      have e4 : off + 4 - 4 = off := by omega
      have d4 : decide (4 ≤ off + 4) = true := by simp
      simp only [hnr2, e4, d4, hrx, g2, hnu, ht2, tt, hw2, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, if_false]
      rw [k2]; rfl
    have f1 := fetch_word hP hCL hal1 hlen1
    have f2 := fetch_word hP hCL hal2 hlen2
    rw [pw1] at f1
    rw [pw2] at f2
    refine ⟨hn, fun hx => ?_, fun hx => ?_⟩
    · simp only [hx, Bool.false_eq_true, if_false] at f1 f2
      rw [ht1, k1] at hr1
      rw [decode_adrp cA hr1, hrd, fromZR_ne hn] at f1
      rw [decode_addLo12 cB, rd2, rn2, fromSP_ne hn] at f2
      exact ⟨f1, f2⟩
    · simp only [hx, if_true] at f1 f2
      have hr2 : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
        have := (textPlaceable hP).relaxed_ok off r2 (by rw [← hrx] at hx; exact hx) h2
        rwa [tt] at this
      rw [decode_nopWord] at f1
      rw [decode_adrRelaxed _ hr2, rd2, fromZR_ne hn] at f2
      exact ⟨f1, f2⟩
  obtain ⟨hn, a1, a2⟩ := key m1 hCL1
  obtain ⟨_, b1, b2⟩ := key m2 hCL2
  cases hx : pl.relax off
  · obtain ⟨f1, f2⟩ := a1 hx
    obtain ⟨g1, g2⟩ := b1 hx
    refine rstep hc run1 run2 f1 g1 rfl ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine rstep hc run1 run2 f2 g2 rfl ?_
    rw [ex_add_imm _ _ hn hn, ex_add_imm _ _ hn hn, upd_upd, upd_upd, upd_same, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl r1).extractLsb' 0 12).zeroExtend 64 = T.target pl r1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · obtain ⟨f1, f2⟩ := a2 hx
    obtain ⟨g1, g2⟩ := b2 hx
    refine rstep hc run1 run2 f1 g1 rfl ?_
    rw [ex_nop, ex_nop, pc4]
    refine rstep hc run1 run2 f2 g2 rfl ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + BitVec.ofNat 64 (off + 4)), BitVec.sub_add_cancel]
    exact h

end AesGcmCtGcm.Init
end

section
/-! # `CRYPTO_gcm128_init`: constant time

The function is straight-line apart from the test of the capability word, which is public. The
GOT accesses, the address computations, `memset`, `aes_v8_encrypt` and the tail call of
`gcm_init_v8` are walked in both runs. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Init

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- The data both runs share. -/
structure G where
  pl : Placement
  ex : String → Option (State → State)
  stop1 : State → Prop
  stop2 : State → Prop
  c : BitVec 64
  kp : BitVec 64
  sp : BitVec 64
  roK : Bool
  ca : BitVec 64
  cap : BitVec 32

/-- The data of one run. -/
structure Q where
  c0 : State
  ks : List (BitVec 8)
  F : SepProp

abbrev G.T (g : G) : BitVec 64 := g.sp - 48#64
abbrev Q.r0 (q : Q) : BitVec 5 → BitVec 64 := q.c0.regs.regs

def Slots (g : G) (q : Q) : SepProp :=
  (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
  ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
  ((g.T + 40#64) ↦₆₄ q.r0 22#5)

/-- Everything but the context. -/
def Rest (g : G) (q : Q) : SepProp :=
  Slots g q ∗ bytesIn g.roK g.kp q.ks ∗ armcapRes g.pl g.ca g.cap ∗
    stackFrameAt g.T 4096 ∗ q.F

def Mem (g : G) (q : Q) (m : Memory) (w : CV) : Prop :=
  m ⊨ w.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q

structure HQ (g : G) (q : Q) : Prop where
  ks : KsOk q.ks
  sp : q.c0.sp = g.sp
  x0 : q.c0.regs.regs 0#5 = g.c
  x1 : q.c0.regs.regs 1#5 = g.kp
  x2 : q.c0.regs.regs 2#5 = lib.fnAddr g.pl "aes_v8_encrypt"

def Fin (g : G) (q1 q2 : Q) : Prop :=
  ∀ (f1 f2 : State) (cb1 cb2 : List (BitVec 8)),
    Ret g.pl g.ex q1.c0 f1 → Ret g.pl g.ex q2.c0 f2 →
    CtxOk g.pl g.kp cb1 → CtxOk g.pl g.kp cb2 → ctxPubBytes cb1 = ctxPubBytes cb2 →
    Returns g.pl ((g.c ↦ₛ cb1) ∗ bytesIn g.roK g.kp q1.ks ∗ armcapRes g.pl g.ca g.cap ∗
      stackFrame q1.c0 4144) q1.F f1 →
    Returns g.pl ((g.c ↦ₛ cb2) ∗ bytesIn g.roK g.kp q2.ks ∗ armcapRes g.pl g.ca g.cap ∗
      stackFrame q2.c0 4144) q2.F f2 →
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2 f1 f2

structure Hyp (g : G) (q1 q2 : Q) : Prop where
  env : EnvOk g.pl g.ex
  stop : StopCompat g.stop1 g.stop2
  h1 : HQ g q1
  h2 : HQ g q2
  al : g.sp &&& 0b1111#64 = 0#64
  rounds : roundsOf q1.ks = roundsOf q2.ks
  cap : CapOk g.cap
  lr : q1.r0 30#5 = q2.r0 30#5
  fin : Fin g q1 q2

theorem Hyp.Tal {g : G} {q1 q2 : Q} (h : Hyp g q1 q2) : g.T &&& 0b1111#64 = 0#64 :=
  al16_sub _ 48 (by decide) (by decide) h.al

/-- One unrelocated instruction of the function, in both runs. -/
theorem ga {g : G} {q1 q2 : Q} (H : Hyp g q1 q2) (off : Nat) {ins : Instr} {s1 s2 t1 t2 : State}
    {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hC1 : (P g.pl g.ex).CodeLoaded m1) (hC2 : (P g.pl g.ex).CodeLoaded m2)
    (e1 : execInstWithSvc (evalSvc (P g.pl g.ex).svc) ins
      (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) = t1)
    (e2 : execInstWithSvc (evalSvc (P g.pl g.ex).svc) ins
      (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) = t2)
    (hl : leakedValues ins (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : (P g.pl g.ex).CodeLoaded t1.mem → (P g.pl g.ex).CodeLoaded t2.mem →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2 t1 t2)
    (hd : (w_CRYPTO_gcm128_init[(off - 0xe620) / 4]?).bind decode = some ins := by rfl)
    (hoff : 0xe620 ≤ off ∧ (off - 0xe620) % 4 = 0 ∧ off % 4 = 0 ∧ off + 4 ≤ 67272 := by decide)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none := by decide +kernel) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  obtain ⟨w, hw, hd⟩ := Option.bind_eq_some_iff.mp hd
  exact st H.stop s_CRYPTO_gcm128_init off hw hoff hr hd (placeable H.env) h1 h2 hC1 hC2 e1 e2
    hl h

theorem wa (i off : Nat) (w : BitVec 32) (hw : w_CRYPTO_gcm128_init[i]? = some w)
    (hoff : off = 0xe620 + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff, show T.wordAt (0xe620 + 4 * i) = w_CRYPTO_gcm128_init[i] from
    wordAt_of_slice s_CRYPTO_gcm128_init i hi, e]

/-! ## Memory accesses -/

theorem rd_slots {g : G} {q : Q} {m : Memory} {w : CV} (h : Mem g q m w) :
    (m.read64 g.T = q.r0 29#5 ∧ m.canRead g.T 8 = true) ∧
    (m.read64 (g.T + 8#64) = q.r0 30#5 ∧ m.canRead (g.T + 8#64) 8 = true) ∧
    (m.read64 (g.T + 16#64) = q.r0 19#5 ∧ m.canRead (g.T + 16#64) 8 = true) ∧
    (m.read64 (g.T + 24#64) = q.r0 20#5 ∧ m.canRead (g.T + 24#64) 8 = true) ∧
    (m.read64 (g.T + 32#64) = q.r0 21#5 ∧ m.canRead (g.T + 32#64) 8 = true) ∧
    (m.read64 (g.T + 40#64) = q.r0 22#5 ∧ m.canRead (g.T + 40#64) 8 = true) := by
  unfold Mem Rest Slots at h
  simp only [sepConj_assoc] at h
  generalize w.mem g.c = C, lib.dataInit g.pl = D, bytesIn g.roK g.kp q.ks = K,
    armcapRes g.pl g.ca g.cap = A, stackFrameAt g.T 4096 = S, q.F = F at h
  have r : ∀ (a v : BitVec 64) (R : SepProp), m ⊨ (a ↦₆₄ v) ∗ R →
      m.read64 a = v ∧ m.canRead a 8 = true := fun a v R h => ⟨(sat64_read h).1, (sat64_read h).2.1⟩
  exact ⟨r _ _ (C ∗ D ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ K ∗ A ∗ S ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ K ∗ A ∗ S ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ K ∗ A ∗ S ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ K ∗ A ∗ S ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ K ∗ A ∗ S ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ D ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ K ∗ A ∗ S ∗ F) (Satisfies.of_eq h (by ac_rfl))⟩

/-- The capability word, wherever it is read. -/
theorem rd_cap {g : G} {q : Q} {m : Memory} {w : CV} (h : Mem g q m w) :
    m ⊨ armcapRes g.pl g.ca g.cap ∗ (w.mem g.c ∗ lib.dataInit g.pl ∗ Slots g q ∗
      bytesIn g.roK g.kp q.ks ∗ stackFrameAt g.T 4096 ∗ q.F) := by
  unfold Mem Rest at h
  exact Satisfies.of_eq h (by ac_rfl)

/-- `stp x20, x21, [ctx, #0x180]`: `block` and `key`. -/
theorem wr_blk {g : G} {q : Q} {m : Memory} {w : CV} (h : Mem g q m w) (x y : BitVec 64) :
    m.canWrite (g.c + 384#64) 8 = true ∧ m.canWrite (g.c + 392#64) 8 = true ∧
    Mem g q ((m.write64 (g.c + 384#64) x).write64 (g.c + 392#64) y)
      { w with blk := x, key := y } := by
  have e : ∀ x y : BitVec 64, ({ w with blk := x, key := y }.mem g.c ∗ lib.dataInit g.pl ∗
      Rest g q) = (((g.c + 384#64) ↦₆₄ x) ∗ ((g.c + 392#64) ↦₆₄ y) ∗ ((g.c ↦ₛ w.Y) ∗
      ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
      ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
      ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
      ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
      ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ lib.dataInit g.pl ∗
      Rest g q)) := by
    intro x y; unfold CV.mem; simp only [sepConj_assoc]; ac_rfl
  unfold Mem at h ⊢
  have h' : m ⊨ ({ w with blk := w.blk, key := w.key }.mem g.c ∗ lib.dataInit g.pl ∗
    Rest g q) := h
  rw [e] at h'
  have W := two_write h' x y
  exact ⟨W.1, W.2.1, by rw [e]; exact W.2.2⟩

/-- `stp x, y, [ctx, #0x168]`: `funcs.ghash` and `funcs.gmult`. -/
theorem wr_fns {g : G} {q : Q} {m : Memory} {w : CV} (h : Mem g q m w) (x y : BitVec 64) :
    m.canWrite (g.c + 360#64) 8 = true ∧ m.canWrite (g.c + 368#64) 8 = true ∧
    Mem g q ((m.write64 (g.c + 360#64) x).write64 (g.c + 368#64) y)
      { w with gh := x, gm := y } := by
  have e : ∀ x y : BitVec 64, ({ w with gh := x, gm := y }.mem g.c ∗ lib.dataInit g.pl ∗
      Rest g q) = (((g.c + 360#64) ↦₆₄ x) ∗ ((g.c + 368#64) ↦₆₄ y) ∗ ((g.c ↦ₛ w.Y) ∗
      ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
      ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
      ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
      ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
      ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
      ((g.c + 400#64) ↦ₛ w.Xn) ∗ lib.dataInit g.pl ∗ Rest g q)) := by
    intro x y; unfold CV.mem; simp only [sepConj_assoc]; ac_rfl
  unfold Mem at h ⊢
  have h' : m ⊨ ({ w with gh := w.gh, gm := w.gm }.mem g.c ∗ lib.dataInit g.pl ∗
    Rest g q) := h
  rw [e] at h'
  have W := two_write h' x y
  exact ⟨W.1, W.2.1, by rw [e]; exact W.2.2⟩

/-- `str x, [ctx, #0x160]`: `funcs.ginit`. -/
theorem wr_gi {g : G} {q : Q} {m : Memory} {w : CV} (h : Mem g q m w) (hw : w.gi.length = 8)
    (x : BitVec 64) :
    m.canWrite (g.c + 352#64) 8 = true ∧
    Mem g q (m.write64 (g.c + 352#64) x) { w with gi := unpack64 x } := by
  have e : ∀ y : List (BitVec 8), ({ w with gi := y }.mem g.c ∗ lib.dataInit g.pl ∗
      Rest g q) = (((g.c + 352#64) ↦ₛ y) ∗ (((g.c ↦ₛ w.Y) ∗
      ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
      ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
      ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗
      ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
      ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
      ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn)) ∗ lib.dataInit g.pl ∗
      Rest g q)) := by
    intro y; unfold CV.mem; simp only [sepConj_assoc]; ac_rfl
  unfold Mem at h ⊢
  have h' : m ⊨ ({ w with gi := w.gi }.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q) := h
  rw [e] at h'
  have z : g.c + 352#64 + BitVec.ofNat 64 0 = g.c + 352#64 := BitVec.add_zero _
  have W := sat_write64' h' 0 (by omega) x
  rw [z] at W
  have es : splice w.gi 0 (unpack64 x) = unpack64 x := by
    unfold splice
    rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by simp [hw]), List.append_nil]
  rw [es] at W
  exact ⟨W.1, by rw [e]; exact W.2⟩

/-- The two words of `H`: readable, writable. -/
theorem h_words {g : G} {q : Q} {m : Memory} {w : CV} (h : Mem g q m w) (hw : w.H.length = 16) :
    m.canRead (g.c + 80#64) 8 = true ∧ m.canRead (g.c + 88#64) 8 = true ∧
    m.canWrite (g.c + 80#64) 8 = true ∧ m.canWrite (g.c + 88#64) 8 = true ∧
    ∀ x y : BitVec 64,
      ∃ z : List (BitVec 8), z.length = 16 ∧
        Mem g q ((m.write64 (g.c + 80#64) x).write64 (g.c + 88#64) y) { w with H := z } := by
  have e : ∀ y : List (BitVec 8), ({ w with H := y }.mem g.c ∗ lib.dataInit g.pl ∗
      Rest g q) = (((g.c + 80#64) ↦ₛ y) ∗ (((g.c ↦ₛ w.Y) ∗
      ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
      ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
      ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
      ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
      ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
      ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn)) ∗ lib.dataInit g.pl ∗
      Rest g q)) := by
    intro y; unfold CV.mem; simp only [sepConj_assoc]; ac_rfl
  unfold Mem at h
  have h' : m ⊨ ({ w with H := w.H }.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q) := h
  rw [e] at h'
  have rd := readable_of_rw h'
  have z : g.c + 80#64 + BitVec.ofNat 64 0 = g.c + 80#64 := BitVec.add_zero _
  have e8 : g.c + 80#64 + BitVec.ofNat 64 8 = g.c + 88#64 := by rw [BitVec.add_assoc]; rfl
  have c0 := canRead_slice rd 0 8 (by omega)
  have c8 := canRead_slice rd 8 8 (by omega)
  rw [z] at c0
  rw [e8] at c8
  have w0 := (sat_write64' h' 0 (by omega) 0#64).1
  rw [z] at w0
  have w8 := (sat_write64' h' 8 (by omega) 0#64).1
  rw [e8] at w8
  refine ⟨c0, c8, w0, w8, fun x y => ?_⟩
  have A := sat_write64' h' 0 (by omega) x
  have l : (splice w.H 0 (unpack64 x)).length = 16 :=
    (splice_length _ _ _ (by simp [hw])).trans hw
  have B := sat_write64' A.2 8 (by omega) y
  rw [z] at B
  rw [e8] at B
  exact ⟨_, (splice_length (splice w.H 0 (unpack64 x)) (unpack64 y) 8
      (by rw [unpack64_length]; omega)).trans l,
    by unfold Mem; rw [e]; exact B.2⟩

variable {g : G} {q1 q2 : Q}

/-- The registers after the second call of the walk. -/
structure Regs (g : G) (q : Q) (r : BitVec 5 → BitVec 64) : Prop where
  r19 : r 19#5 = g.c
  r22 : r 22#5 = g.c + 80#64
  hi : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → r j = q.r0 j

theorem Regs.upd {r : BitVec 5 → BitVec 64} {q : Q} (h : Regs g q r) (j : BitVec 5)
    (y : BitVec 64) (hj : j.toNat < 19 ∨ j = 30#5) : Regs g q (AesGcmCtFw.upd r j y) := by
  have ne : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → k ≠ j := by
    intro k a b e
    subst e
    rcases hj with h | h
    · omega
    · subst h; simp at b
  exact ⟨by rw [upd_ne _ _ (ne _ (by decide) (by decide))]; exact h.r19,
    by rw [upd_ne _ _ (ne _ (by decide) (by decide))]; exact h.r22,
    fun k a b => by rw [upd_ne _ _ (ne _ (by omega) b)]; exact h.hi k a b⟩

/-- The state of the context before the last call. -/
structure Wv (g : G) (w : CV) : Prop where
  wf : w.WF
  L : w.L = 0#64
  M : w.M = 0#64
  gh : w.gh = lib.fnAddr g.pl "gcm_ghash_v8"
  gm : w.gm = lib.fnAddr g.pl "gcm_gmult_v8"
  blk : w.blk = lib.fnAddr g.pl "aes_v8_encrypt"
  key : w.key = g.kp
  mres : w.mres = [0, 0, 0, 0]
  ares : w.ares = [0, 0, 0, 0]

/-- Offset `0xe6c8`: restore the registers and tail-call `gcm_init_v8(Htable, H)`. -/
theorem tailc (H : Hyp g q1 q2) (w1 w2 : CV) (W1 : Wv g w1) (W2 : Wv g w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (e21 : r1 2#5 = lib.fnAddr g.pl "gcm_init_v8")
    (e22 : r2 2#5 = lib.fnAddr g.pl "gcm_init_v8") :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe6c8) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe6c8) r2 g.T ps2 m2 v2) := by
  refine ga H 0xe6c8 run1 run2 C1 C2 (ex_mov 1#5 22#5 (by decide) (by decide))
    (ex_mov 1#5 22#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, g1.r22, g2.r22, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe6cc run1 run2 C1 C2
    (ex_add_imm 0#5 19#5 (by decide) (by decide) 0x060#12)
    (ex_add_imm 0#5 19#5 (by decide) (by decide) 0x060#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe6d0 run1 run2 C1 C2 (ex_mov 16#5 2#5 (by decide) (by decide))
    (ex_mov 16#5 2#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e21, e22, mkS_mem] at C1 C2 ⊢
  have S1 := rd_slots M1
  have S2 := rd_slots M2
  have e18 : g.T + 16#64 + 8#64 = g.T + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e28 : g.T + 32#64 + 8#64 = g.T + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine ga H 0xe6d4 run1 run2 C1 C2
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal S1.2.2.1.2
      (by rw [e18]; exact S1.2.2.2.1.2))
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal S2.2.2.1.2
      (by rw [e18]; exact S2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e18, S1.2.2.1.1, S1.2.2.2.1.1, S2.2.2.1.1, S2.2.2.2.1.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe6d8 run1 run2 C1 C2
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S1.2.2.2.2.1.2
      (by rw [e28]; exact S1.2.2.2.2.2.2))
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S2.2.2.2.2.1.2
      (by rw [e28]; exact S2.2.2.2.2.2.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e28, S1.2.2.2.2.1.1, S1.2.2.2.2.2.1, S2.2.2.2.2.1.1, S2.2.2.2.2.2.1,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xe6dc run1 run2 C1 C2
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x30#64 H.Tal S1.1.2 S1.2.1.2)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x30#64 H.Tal S2.1.2 S2.2.1.2)
    rfl fun C1 C2 => ?_
  simp only [pc4, S1.1.1, S1.2.1.1, S2.1.1, S2.2.1.1,
    show g.T + 0x30#64 = g.sp from BitVec.sub_add_cancel _ _, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe6e0 run1 run2 C1 C2 (ex_hint _) (ex_hint _) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe6e4 run1 run2 C1 C2 (ex_br _ _ _ _ _ _ _ _ 16#5 (by decide))
    (ex_br _ _ _ _ _ _ _ _ 16#5 (by decide)) rfl fun C1 C2 => ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  have hf := ctPublicCallOk_gcm_init_v8.2.2 g.pl g.ex H.env
  have split : ∀ (q : Q) (m : Memory) (w : CV) (y : List (BitVec 8)),
      Mem g q m { w with HT := y } ↔ m ⊨ (((g.c + 96#64) ↦ₛ y) ∗ ((g.c + 80#64) ↦ₛ w.H)) ∗
        lib.dataInit g.pl ∗ ((g.c ↦ₛ w.Y) ∗
        ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
        ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
        ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
        ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
        ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Rest g q) := by
    intro q m w y
    have e : ({ w with HT := y }.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q) =
        ((((g.c + 96#64) ↦ₛ y) ∗ ((g.c + 80#64) ↦ₛ w.H)) ∗
        lib.dataInit g.pl ∗ ((g.c ↦ₛ w.Y) ∗
        ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
        ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
        ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
        ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
        ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Rest g q)) := by
      unfold CV.mem; simp only [sepConj_assoc]; ac_rfl
    unfold Mem; rw [e]
  have pre : ∀ (ht h : List (BitVec 8)) (c : State) (R : SepProp), ht.length = 192 →
      h.length = 16 → c.readReg64 .x0 = g.c + 96#64 → c.readReg64 .x1 = g.c + 80#64 →
      (c.mem ⊨ (((g.c + 96#64) ↦ₛ ht) ∗ ((g.c + 80#64) ↦ₛ h)) ∗ R) →
      c.mem ⊨ initV8Pre g.pl (false, ht, h) c ∗ R := by
    intro ht h c R a b h0 h1 m
    simp only [initV8Pre, h0, h1, bytesIn_false, sepConj_assoc]
    rw [sat_pure_sep]
    exact ⟨⟨a, b⟩, Satisfies.of_eq m (by simp only [sepConj_assoc])⟩
  have s1 := (split q1 m1 w1 w1.HT).mp M1
  have s2 := (split q2 m2 w2 w2.HT).mp M2
  refine hf g.stop1 g.stop2 H.stop _ _ (false, w1.HT, w1.H) (false, w2.HT, w2.H) _ _
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, H.al, by simp [mkS, upd, H.lr]⟩ ?_ rfl
    (pre _ _ _ _ W1.wf.HT W1.wf.H (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) s1)
    (pre _ _ _ _ W2.wf.HT W2.wf.H (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd])
      s2) ?_
  · intro j hj
    have : j = 0#5 ∨ j = 1#5 := by
      have : j.toNat = 0 ∨ j.toNat = 1 := by omega
      rcases this with h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (BitVec.eq_of_toNat_eq h)
    rcases this with rfl | rfl <;> simp [mkS, upd]
  intro f1 f2 R1 R2 hpost
  simp only [initV8Post] at hpost
  obtain ⟨⟨t1, lt1, P1⟩, ⟨t2, lt2, P2⟩⟩ := hpost
  have ok : ∀ (w : CV) (t : List (BitVec 8)), Wv g w → t.length = 192 →
      ({ w with HT := t } : CV).Ok g.pl g.kp := by
    intro w t W lt
    exact ⟨⟨W.wf.Y, W.wf.EKi, W.wf.EK0, W.wf.X, W.wf.H, lt, W.wf.HR, W.wf.gi, W.wf.mres,
      W.wf.ares, W.wf.Xn⟩, W.gh, W.gm, W.blk, W.key, by rw [W.mres]; decide,
      by rw [W.ares]; decide⟩
  have K1 := ok w1 t1 W1 lt1
  have K2 := ok w2 t2 W2 lt2
  have back : ∀ (q : Q) (w : CV) (t : List (BitVec 8)) (c f : State), HQ g q →
      ({ w with HT := t } : CV).Ok g.pl g.kp → c.readReg64 .x0 = g.c + 96#64 →
      c.readReg64 .x1 = g.c + 80#64 →
      Returns g.pl ((c.readReg64 .x0 ↦ₛ t) ∗ bytesIn false (c.readReg64 .x1) w.H)
        ((g.c ↦ₛ w.Y) ∗
        ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
        ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
        ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
        ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
        ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Rest g q) f →
      Returns g.pl ((g.c ↦ₛ ({ w with HT := t } : CV).list) ∗ bytesIn g.roK g.kp q.ks ∗
        armcapRes g.pl g.ca g.cap ∗ stackFrame q.c0 4144) q.F f := by
    intro q w t c f hq W h0 h1 h
    have M : Mem g q f.mem { w with HT := t } := by
      rw [split]
      unfold Returns at h
      rwa [h0, h1, bytesIn_false] at h
    unfold Returns
    rw [CV.mem_eq W.wf, region_frame q.c0 4144 rfl (by omega) (by omega), hq.sp,
      frame_split g.sp 48 4096 4144 rfl rfl (by omega) rfl (by omega), frame48,
      show BitVec.ofNat 64 48 = 48#64 from rfl, show g.sp - 48#64 = g.T from rfl]
    unfold Mem Rest Slots at M
    have t' : ∀ (a b : BitVec 64), b + a = 48#64 → g.sp - b = g.T + a :=
      fun a b h => by
        show g.sp - b = g.sp - 48#64 + a
        rw [← h]; bv_omega
    have : f.mem ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64,
        ∃∗ v3 : BitVec 64, ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64,
        (g.T ↦₆₄ v0) ∗ ((g.sp - 40#64) ↦₆₄ v1) ∗ ((g.sp - 32#64) ↦₆₄ v2) ∗
        ((g.sp - 24#64) ↦₆₄ v3) ∗ ((g.sp - 16#64) ↦₆₄ v4) ∗ ((g.sp - 8#64) ↦₆₄ v5)) ∗
        (({ w with HT := t } : CV).mem g.c ∗ lib.dataInit g.pl ∗ bytesIn g.roK g.kp q.ks ∗
          armcapRes g.pl g.ca g.cap ∗ stackFrameAt g.T 4096 ∗ q.F) := by
      simp only [sepExists_sepConj, sat_sepExists]
      refine ⟨q.r0 29#5, q.r0 30#5, q.r0 19#5, q.r0 20#5, q.r0 21#5, q.r0 22#5,
        Satisfies.of_eq M ?_⟩
      rw [t' 8#64 40#64 (by decide), t' 16#64 32#64 (by decide), t' 24#64 24#64 (by decide),
        t' 32#64 16#64 (by decide), t' 40#64 8#64 (by decide)]
      ac_rfl
    exact Satisfies.of_eq this (by ac_rfl)
  have B1 := back q1 w1 t1 _ f1 H.h1 K1 (by simp [mkS_readGpr, upd])
    (by simp [mkS_readGpr, upd]) P1
  have B2 := back q2 w2 t2 _ f2 H.h2 K2 (by simp [mkS_readGpr, upd])
    (by simp [mkS_readGpr, upd]) P2
  have kept : ∀ (q : Q) (r f : BitVec 5 → BitVec 64), Regs g q r →
      (∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → f j = r j) → f 19#5 = q.r0 19#5 →
      f 20#5 = q.r0 20#5 → f 21#5 = q.r0 21#5 → f 22#5 = q.r0 22#5 → f 29#5 = q.r0 29#5 →
      ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f k = q.c0.regs.regs k := by
    intro q r f G hf h19 h20 h21 h22 h29 k a b
    by_cases h : 23 ≤ k.toNat ∧ k.toNat < 29
    · rw [hf k h.1 h.2]; exact G.hi k h.1 h.2
    · have hk : k = BitVec.ofNat 5 k.toNat := by simp
      generalize hj : k.toNat = j at hk a b h
      subst hk
      have : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 29 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  have lk : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 16#5 ∧
      j ≠ 19#5 ∧ j ≠ 20#5 ∧ j ≠ 21#5 ∧ j ≠ 22#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by
    intro j a b
    have ne : ∀ i : BitVec 5, i.toNat < 23 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    exact ⟨ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide),
      ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide),
      ne _ (by decide)⟩
  refine H.fin _ _ _ _ ⟨?_, R1.sp.trans H.h1.sp.symm, R1.run, R1.code, ?_⟩
    ⟨?_, R2.sp.trans H.h2.sp.symm, R2.run, R2.code, ?_⟩ K1.ctx K2.ctx ?_ B1 B2
  · rw [R1.pc]; simp [mkS, upd, Q.r0]
  · intro k a b
    rw [R1.kept k a b]
    refine kept q1 r1 _ g1 (fun j c d => ?_) (by simp [mkS, upd]) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]) k a b
    obtain ⟨n0, n1, n16, n19, n20, n21, n22, n29, n30⟩ := lk j c d
    simp [mkS, upd, n0, n1, n16, n19, n20, n21, n22, n29, n30]
  · rw [R2.pc]; simp [mkS, upd, Q.r0]
  · intro k a b
    rw [R2.kept k a b]
    refine kept q2 r2 _ g2 (fun j c d => ?_) (by simp [mkS, upd]) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]) k a b
    obtain ⟨n0, n1, n16, n19, n20, n21, n22, n29, n30⟩ := lk j c d
    simp [mkS, upd, n0, n1, n16, n19, n20, n21, n22, n29, n30]
  · refine CV.pub_of K1.wf K2.wf ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show w1.L = w2.L; rw [W1.L, W2.L]
    · show w1.M = w2.M; rw [W1.M, W2.M]
    · show w1.gh = w2.gh; rw [W1.gh, W2.gh]
    · show w1.gm = w2.gm; rw [W1.gm, W2.gm]
    · show w1.mres = w2.mres; rw [W1.mres, W2.mres]
    · show w1.ares = w2.ares; rw [W1.ares, W2.ares]
    · show w1.blk = w2.blk; rw [W1.blk, W2.blk]
    · show w1.key = w2.key; rw [W1.key, W2.key]

end AesGcmCtGcm.Init
end

section
/-! # `CRYPTO_gcm128_init`: the walk from the entry, and the theorem -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Init

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable {g : G} {q1 q2 : Q}

/-- A GOT access to a function of the block (relaxed in every placement), in both runs. -/
theorem got_fn (H : Hyp g q1 q2) (off o : Nat) (sym : String) (n : BitVec 5)
    (w1 w2 : BitVec 32)
    (h1 : T.relocAt? off = some { off := off, kind := .adrGotPage, sym := sym })
    (h2 : T.relocAt? (off + 4) = some { off := off + 4, kind := .ld64GotLo12Nc, sym := sym })
    (hsym : lookup sym opensslDebianAesGcmCtText.symbols = some o)
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    (hc : (RelocKind.adrGotPage == .adrGotPage && RelocKind.ld64GotLo12Nc == .ld64GotLo12Nc &&
      sym == sym && (0 : Int) == 0 && (0 : Int) == 0 &&
      isAdrpWord w1 && isLdr64UnsignedWord w2 &&
      (w1 &&& 0x1f#32) == (w2 &&& 0x1f#32) &&
      ((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32) && (w1 &&& 0x1f#32) != 0x1f#32) = true)
    {s1 s2 : State} {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState}
    {m1 m2 : Memory} {v1 v2 : BitVec 5 → BitVec 128}
    (run1 : s1.status = .Running) (run2 : s2.status = .Running)
    (hCL1 : (P g.pl g.ex).CodeLoaded m1) (hCL2 : (P g.pl g.ex).CodeLoaded m2)
    (h : ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS s1 (g.pl.base + BitVec.ofNat 64 (off + 8))
        (upd r1 n (g.pl.base + BitVec.ofNat 64 o)) sp ps1 m1 v1)
      (mkS s2 (g.pl.base + BitVec.ofNat 64 (off + 8))
        (upd r2 n (g.pl.base + BitVec.ofNat 64 o)) sp ps2 m2 v2)) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  have hg : T.gotPairAt off = true := gotPair_of h1 h2 hw1 hw2 hc
  have hd : gotDirect g.pl off = true :=
    gotLocal H.env _ (reloc_mem h1) rfl (symbol_mem hsym)
  have ht : T.target g.pl { off := off, kind := .adrGotPage, sym := sym } =
      g.pl.base + BitVec.ofNat 64 o := target_symbol rfl rfl hsym
  refine got_direct2 H.stop (placeable H.env) h1 h2 hg hd hw1 hw2 hrd run1 run2 hCL1 hCL2 ?_
  rw [ht]
  exact h

/-- Offset `0xe664`: after the encryption of the zero block. -/
theorem mid (H : Hyp g q1 q2) (w1 w2 : CV) (W1 : w1.WF) (W2 : w2.WF)
    (z1 : w1.L = 0#64 ∧ w1.M = 0#64 ∧ w1.mres = [0, 0, 0, 0] ∧ w1.ares = [0, 0, 0, 0] ∧
      w1.blk = lib.fnAddr g.pl "aes_v8_encrypt" ∧ w1.key = g.kp)
    (z2 : w2.L = 0#64 ∧ w2.M = 0#64 ∧ w2.mres = [0, 0, 0, 0] ∧ w2.ares = [0, 0, 0, 0] ∧
      w2.blk = lib.fnAddr g.pl "aes_v8_encrypt" ∧ w2.key = g.kp)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1) (M2 : Mem g q2 m2 w2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe664) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe664) r2 g.T ps2 m2 v2) := by
  have hP := placeable H.env
  -- the GOT access to the capability word
  have ha1 : T.relocAt? 0xe664 =
      some { off := 0xe664, kind := .adrGotPage, sym := "OPENSSL_armcap_P" } := by decide +kernel
  have ha2 : T.relocAt? (0xe664 + 4) =
      some { off := 0xe668, kind := .ld64GotLo12Nc, sym := "OPENSSL_armcap_P" } := by
    decide +kernel
  have wA := wa 17 0xe664 0x90000000#32 rfl rfl
  have wB := wa 18 (0xe664 + 4) 0xf9400000#32 rfl rfl
  have hg : T.gotPairAt 0xe664 = true := gotPair_of ha1 ha2 wA wB (by decide)
  have hmem : 0xe664 ∈ armcapSites := by unfold armcapSites gotSites; decide +kernel
  have hsym : T.target g.pl { off := 0xe664, kind := .adrGotPage, sym := "OPENSSL_armcap_P" } =
      g.pl.ρ "OPENSSL_armcap_P" := target_extern rfl rfl (by decide +kernel)
  refine got_armcap2 H.stop H.env ha1 ha2 hg hmem hsym (n := 0#5) wA wB (by decide)
    run1 run2 C1 C2 (rd_cap M1) (rd_cap M2) ?_
  have cap1 := (armcap_reads (rd_cap M1)).2.1
  have cap2 := (armcap_reads (rd_cap M2)).2.1
  have capr1 := (armcap_reads (rd_cap M1)).1
  have capr2 := (armcap_reads (rd_cap M2)).1
  generalize hcp : capAddr g.pl g.ca = capA at cap1 cap2 capr1 capr2 ⊢
  refine ga H 0xe66c run1 run2 C1 C2
    (ex_add_imm 3#5 19#5 (by decide) (by decide) 0x160#12)
    (ex_add_imm 3#5 19#5 (by decide) (by decide) 0x160#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r19, g2.r19,
    show (0x160#12).zeroExtend 64 = 352#64 from rfl, mkS_mem] at C1 C2 ⊢
  -- adrp x2; add x2
  have hc1 : ((T.relocAt? 0xe670).isSome && (T.relocAt? (0xe670 + 4)).isSome) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hc1
  obtain ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩ := hc1
  have w20 := wa 20 0xe670 0x90000002#32 rfl rfl
  have w21 := wa 21 (0xe670 + 4) 0x91000042#32 rfl rfl
  have hrx : T.relaxableAt 0xe670 = true := by
    have e1 : T.relocAt? 0xe670 =
        some { off := 0xe670, kind := .adrpHi21, sym := "gcm_init_4bit [libcrypto_lib_gcm128]" } := by
      decide +kernel
    have e2 : T.relocAt? (0xe670 + 4) =
        some { off := 0xe674, kind := .addLo12, sym := "gcm_init_4bit [libcrypto_lib_gcm128]" } := by
      decide +kernel
    exact relax_of e1 e2 w20 w21 (by decide)
  refine adrp_add2 H.stop hP h1 h2 hrx w20 w21 (n := 2#5) (by decide) run1 run2 C1 C2 ?_
  generalize T.target g.pl a1 = y2
  -- str x2, [x19, #0x160]
  have A1 := wr_gi M1 W1.gi y2
  have A2 := wr_gi M2 W2.gi y2
  have c160 : (0x160#64 : BitVec 64) = 352#64 := rfl
  refine ga H 0xe678 run1 run2 C1 C2
    (ex_str64_gpr 2#5 19#5 (by decide) (by decide) 0x160#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r19, c160]; exact A1.1))
    (ex_str64_gpr 2#5 19#5 (by decide) (by decide) 0x160#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r19, c160]; exact A2.1))
    (by simp [leakedValues, evalAddrMode, upd, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, g1.r19, g2.r19, c160,
    mkS_mem] at C1 C2 ⊢
  have N1 := A1.2
  have N2 := A2.2
  generalize m1.write64 (g.c + 352#64) y2 = n1 at N1 C1 ⊢
  generalize m2.write64 (g.c + 352#64) y2 = n2 at N2 C2 ⊢
  have R1 := armcap_reads (rd_cap N1)
  have R2 := armcap_reads (rd_cap N2)
  rw [hcp] at R1 R2
  have z0 : capA + 0x0#64 = capA := BitVec.add_zero _
  -- ldr w4, [x0]
  refine ga H 0xe67c run1 run2 C1 C2
    (ex_ldrw 4#5 0#5 (by decide) (by decide) 0x0#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true, z0]; exact R1.1))
    (ex_ldrw 4#5 0#5 (by decide) (by decide) 0x0#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true, z0]; exact R2.1))
    (by simp [leakedValues, evalAddrMode, upd]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, z0, R1.2.1, R2.2.1,
    mkS_mem] at C1 C2 ⊢
  have W1' : ({ w1 with gi := unpack64 y2 } : CV).H.length = 16 := W1.H
  have W2' : ({ w2 with gi := unpack64 y2 } : CV).H.length = 16 := W2.H
  have H1 := h_words N1 W1'
  have H2 := h_words N2 W2'
  have c50 : (0x50#64 : BitVec 64) = 80#64 := rfl
  have e88 : g.c + 80#64 + 8#64 = g.c + 88#64 := by rw [BitVec.add_assoc]; rfl
  refine ga H 0xe680 run1 run2 C1 C2
    (ex_ldp64_gpr 0#5 1#5 19#5 (by decide) (by decide) (by decide) 0x50#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g1.r19, c50]; exact H1.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g1.r19, c50, e88]; exact H1.2.1))
    (ex_ldp64_gpr 0#5 1#5 19#5 (by decide) (by decide) (by decide) 0x50#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g2.r19, c50]; exact H2.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g2.r19, c50, e88]; exact H2.2.1))
    (by simp [leakedValues, evalAddrMode, upd, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, g1.r19, g2.r19, c50, e88,
    mkS_mem] at C1 C2 ⊢
  generalize n1.read64 (g.c + 80#64) = a10
  generalize n1.read64 (g.c + 88#64) = a11
  generalize n2.read64 (g.c + 80#64) = a20
  generalize n2.read64 (g.c + 88#64) = a21
  refine ga H 0xe684 run1 run2 C1 C2 (ex_rev 0#5 0#5 (by decide) (by decide))
    (ex_rev 0#5 0#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe688 run1 run2 C1 C2 (ex_rev 1#5 1#5 (by decide) (by decide))
    (ex_rev 1#5 1#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  generalize Arm64.rev64 a10 = b10
  generalize Arm64.rev64 a11 = b11
  generalize Arm64.rev64 a20 = b20
  generalize Arm64.rev64 a21 = b21
  have S1 := H1.2.2.2.2 b10 b11
  have S2 := H2.2.2.2.2 b20 b21
  refine ga H 0xe68c run1 run2 C1 C2
    (ex_stp64_gpr 0#5 1#5 19#5 (by decide) (by decide) (by decide) 0x50#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g1.r19, c50]; exact H1.2.2.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, g1.r19, c50, e88]
          exact H1.2.2.2.1))
    (ex_stp64_gpr 0#5 1#5 19#5 (by decide) (by decide) (by decide) 0x50#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g2.r19, c50]; exact H2.2.2.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, g2.r19, c50, e88]
          exact H2.2.2.2.1))
    (by simp [leakedValues, evalAddrMode, upd, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, g1.r19, g2.r19, c50, e88,
    mkS_mem] at C1 C2 ⊢
  obtain ⟨h1z, lz1, O1⟩ := S1
  obtain ⟨h2z, lz2, O2⟩ := S2
  generalize (n1.write64 (g.c + 80#64) b10).write64 (g.c + 88#64) b11 = o1 at O1 C1 ⊢
  generalize (n2.write64 (g.c + 80#64) b20).write64 (g.c + 88#64) b21 = o2 at O2 C2 ⊢
  -- adrp x1; adrp x0; add x1; add x0
  have hc : (((T.relocAt? 0xe690).map (·.kind) == some .adrpHi21) &&
      ((T.relocAt? 0xe694).map (·.kind) == some .adrpHi21) &&
      ((T.relocAt? 0xe698).map (·.kind) == some .addLo12) &&
      ((T.relocAt? 0xe69c).map (·.kind) == some .addLo12)) = true := by decide +kernel
  have s02 : ((T.relocAt? 0xe690).map (·.sym) == (T.relocAt? (0xe690 + 4)).map (·.sym)) =
      false := by decide +kernel
  have s24 : ((T.relocAt? 0xe694).map (·.sym) == (T.relocAt? (0xe694 + 4)).map (·.sym)) =
      false := by decide +kernel
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hc
  obtain ⟨e1, f1, k1⟩ := Option.map_eq_some_iff.mp k1
  obtain ⟨e2, f2, k2⟩ := Option.map_eq_some_iff.mp k2
  obtain ⟨e3, f3, k3⟩ := Option.map_eq_some_iff.mp k3
  obtain ⟨e4, f4, k4⟩ := Option.map_eq_some_iff.mp k4
  have nr1 : T.relaxableAt 0xe690 = false := by
    unfold CodeBlock.relaxableAt
    rw [f1, show T.relocAt? (0xe690 + 4) = some e2 from f2]
    simp [k2]
  have nr2 : T.relaxableAt 0xe694 = false := by
    rw [f2, show T.relocAt? (0xe694 + 4) = some e3 from f3] at s24
    simp only [Option.map_some] at s24
    have : (e2.sym == e3.sym) = false := by simpa using s24
    unfold CodeBlock.relaxableAt
    rw [f2, show T.relocAt? (0xe694 + 4) = some e3 from f3]
    simp [this]
  have nr3 : (decide (4 ≤ 0xe698) && T.relaxableAt (0xe698 - 4)) = false := by
    rw [show 0xe698 - 4 = 0xe694 from rfl, nr2, Bool.and_false]
  have nr4 : (decide (4 ≤ 0xe69c) && T.relaxableAt (0xe69c - 4)) = false := by
    have : T.relaxableAt 0xe698 = false := by
      unfold CodeBlock.relaxableAt
      rw [f3, show T.relocAt? (0xe698 + 4) = some e4 from f4]
      simp [k3]
    rw [show 0xe69c - 4 = 0xe698 from rfl, this, Bool.and_false]
  have x1 := wa 28 0xe690 0x90000001#32 rfl rfl
  have x2 := wa 29 0xe694 0x90000000#32 rfl rfl
  have x3 := wa 30 0xe698 0x91000021#32 rfl rfl
  have x4 := wa 31 0xe69c 0x91000000#32 rfl rfl
  refine rstep H.stop run1 run2 (fetch_adrp hP C1 f1 k1 nr1 x1 (by decide))
    (fetch_adrp hP C2 f1 k1 nr1 x1 (by decide)) rfl ?_
  rw [show Reg.fromZRBits ((0x90000001#32).extractLsb' 0 5) = .gpr 1#5 by decide,
    ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), ex_adr _ _ _ _ _ _ _ _ _ _ (by decide),
    if_pos rfl, pc4]
  refine rstep H.stop run1 run2 (fetch_adrp hP C1 f2 k2 nr2 x2 (by decide))
    (fetch_adrp hP C2 f2 k2 nr2 x2 (by decide)) rfl ?_
  rw [show Reg.fromZRBits ((0x90000000#32).extractLsb' 0 5) = .gpr 0#5 by decide,
    ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), ex_adr _ _ _ _ _ _ _ _ _ _ (by decide),
    if_pos rfl, pc4]
  refine rstep H.stop run1 run2 (fetch_addlo hP C1 f3 k3 nr3 x3 (by decide))
    (fetch_addlo hP C2 f3 k3 nr3 x3 (by decide)) rfl ?_
  rw [show Reg.fromSPBits ((0x91000021#32).extractLsb' 0 5) = .gpr 1#5 by decide,
    show Reg.fromSPBits ((0x91000021#32).extractLsb' 5 5) = .gpr 1#5 by decide,
    ex_add_imm _ _ (by decide) (by decide), ex_add_imm _ _ (by decide) (by decide), pc4]
  refine rstep H.stop run1 run2 (fetch_addlo hP C1 f4 k4 nr4 x4 (by decide))
    (fetch_addlo hP C2 f4 k4 nr4 x4 (by decide)) rfl ?_
  rw [show Reg.fromSPBits ((0x91000000#32).extractLsb' 0 5) = .gpr 0#5 by decide,
    show Reg.fromSPBits ((0x91000000#32).extractLsb' 5 5) = .gpr 0#5 by decide,
    ex_add_imm _ _ (by decide) (by decide), ex_add_imm _ _ (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  generalize pageOf (g.pl.base + BitVec.ofNat 64 0xe690) +
    (pageOf (T.target g.pl e1) - pageOf (g.pl.base + BitVec.ofNat 64 0xe690)) +
    ((T.target g.pl e3).extractLsb' 0 12).setWidth 64 = t1
  generalize pageOf (g.pl.base + BitVec.ofNat 64 (0xe690 + 4)) +
    (pageOf (T.target g.pl e2) - pageOf (g.pl.base + BitVec.ofNat 64 (0xe690 + 4))) +
    ((T.target g.pl e4).extractLsb' 0 12).setWidth 64 = t0
  have c168 : g.c + 352#64 + 8#64 = g.c + 360#64 := by rw [BitVec.add_assoc]; rfl
  have c170 : g.c + 352#64 + 8#64 + 8#64 = g.c + 368#64 := by
    rw [c168, BitVec.add_assoc]; rfl
  have c8 : (0x8#64 : BitVec 64) = 8#64 := rfl
  have T1 := wr_fns O1 t0 t1
  have T2 := wr_fns O2 t0 t1
  -- stp x0, x1, [x3, #8]
  refine ga H 0xe6a0 run1 run2 C1 C2
    (ex_stp64_gpr 0#5 1#5 3#5 (by decide) (by decide) (by decide) 0x8#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168]; exact T1.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168, c170]
          rw [BitVec.add_assoc]; exact T1.2.1))
    (ex_stp64_gpr 0#5 1#5 3#5 (by decide) (by decide) (by decide) 0x8#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168]; exact T2.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168, c170]
          rw [BitVec.add_assoc]; exact T2.2.1))
    (by simp [leakedValues, evalAddrMode, upd]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168,
    show g.c + 360#64 + 8#64 = g.c + 368#64 by rw [BitVec.add_assoc]; rfl, mkS_mem] at C1 C2 ⊢
  have U1 := T1.2.2
  have U2 := T2.2.2
  generalize (o1.write64 (g.c + 360#64) t0).write64 (g.c + 368#64) t1 = p1 at U1 C1 ⊢
  generalize (o2.write64 (g.c + 360#64) t0).write64 (g.c + 368#64) t1 = p2 at U2 C2 ⊢
  -- tbz w4, #5
  refine ga H 0xe6a4 run1 run2 C1 C2 (ex_tbz32 4#5 (by decide) 5 0x24#64)
    (ex_tbz32 4#5 (by decide) 5 0x24#64) rfl fun C1 C2 => ?_
  have hbit : ((g.cap.zeroExtend 64).getLsbD 5 = false) = False := by
    have := H.cap.2.1
    simp [BitVec.getLsbD_setWidth, this]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, hbit, pc4, mkS_mem] at C1 C2 ⊢
  -- the three GOT accesses
  have v8 : lookup "gcm_init_v8" opensslDebianAesGcmCtText.symbols =
      some (lib.fnAddr g.pl "gcm_init_v8" - g.pl.base).toNat ∧
      lib.fnAddr g.pl "gcm_init_v8" = g.pl.base +
        BitVec.ofNat 64 (lib.fnAddr g.pl "gcm_init_v8" - g.pl.base).toNat := by
    have : ∃ o, lookup "gcm_init_v8" opensslDebianAesGcmCtText.symbols = some o ∧ o < 67272 := by
      have h : (match lookup "gcm_init_v8" opensslDebianAesGcmCtText.symbols with
        | some o => decide (o < 67272) | none => false) = true := by decide +kernel
      split at h
      · rename_i o e; exact ⟨o, e, of_decide_eq_true h⟩
      · cases h
    obtain ⟨o, e, lt⟩ := this
    have f : lib.fnAddr g.pl "gcm_init_v8" = g.pl.base + BitVec.ofNat 64 o := fnAddr_of e
    have d : (lib.fnAddr g.pl "gcm_init_v8" - g.pl.base).toNat = o := by
      rw [f, show g.pl.base + BitVec.ofNat 64 o - g.pl.base = BitVec.ofNat 64 o by
        rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ofNat]
      omega
    rw [d]; exact ⟨e, f⟩
  have sym : ∀ name : String, (lookup name opensslDebianAesGcmCtText.symbols).isSome = true →
      ∃ o, lookup name opensslDebianAesGcmCtText.symbols = some o ∧
        lib.fnAddr g.pl name = g.pl.base + BitVec.ofNat 64 o := by
    intro name h
    obtain ⟨o, e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨o, e, fnAddr_of e⟩
  obtain ⟨oi, ei, fi⟩ := sym "gcm_init_v8" (by decide +kernel)
  obtain ⟨om, em, fm⟩ := sym "gcm_gmult_v8" (by decide +kernel)
  obtain ⟨oh, eh, fh⟩ := sym "gcm_ghash_v8" (by decide +kernel)
  refine got_fn H 0xe6a8 oi "gcm_init_v8" 2#5 0x90000002#32 0xf9400042#32 (by decide +kernel)
    (by decide +kernel) ei (wa 34 _ _ rfl rfl) (wa 35 _ _ rfl rfl) (by decide) (by decide)
    run1 run2 C1 C2 ?_
  rw [← fi]
  have A3 := wr_gi U1 (unpack64_length _) (lib.fnAddr g.pl "gcm_init_v8")
  have A4 := wr_gi U2 (unpack64_length _) (lib.fnAddr g.pl "gcm_init_v8")
  refine ga H 0xe6b0 run1 run2 C1 C2
    (ex_str64_gpr 2#5 19#5 (by decide) (by decide) 0x160#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r19, c160]; exact A3.1))
    (ex_str64_gpr 2#5 19#5 (by decide) (by decide) 0x160#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r19, c160]; exact A4.1))
    (by simp [leakedValues, evalAddrMode, upd, g1.r19, g2.r19]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, g1.r19, g2.r19, c160,
    mkS_mem] at C1 C2 ⊢
  have V1 := A3.2
  have V2 := A4.2
  generalize p1.write64 (g.c + 352#64) (lib.fnAddr g.pl "gcm_init_v8") = s1 at V1 C1 ⊢
  generalize p2.write64 (g.c + 352#64) (lib.fnAddr g.pl "gcm_init_v8") = s2 at V2 C2 ⊢
  refine got_fn H 0xe6b4 om "gcm_gmult_v8" 0#5 0x90000000#32 0xf9400000#32 (by decide +kernel)
    (by decide +kernel) em (wa 37 _ _ rfl rfl) (wa 38 _ _ rfl rfl) (by decide) (by decide)
    run1 run2 C1 C2 ?_
  refine got_fn H 0xe6bc oh "gcm_ghash_v8" 1#5 0x90000001#32 0xf9400021#32 (by decide +kernel)
    (by decide +kernel) eh (wa 39 _ _ rfl rfl) (wa 40 _ _ rfl rfl) (by decide) (by decide)
    run1 run2 C1 C2 ?_
  rw [← fm, ← fh]
  have Y1 := wr_fns V1 (lib.fnAddr g.pl "gcm_ghash_v8") (lib.fnAddr g.pl "gcm_gmult_v8")
  have Y2 := wr_fns V2 (lib.fnAddr g.pl "gcm_ghash_v8") (lib.fnAddr g.pl "gcm_gmult_v8")
  refine ga H 0xe6c4 run1 run2 C1 C2
    (ex_stp64_gpr 1#5 0#5 3#5 (by decide) (by decide) (by decide) 0x8#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168]; exact Y1.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168]
          rw [show g.c + 360#64 + 8#64 = g.c + 368#64 by rw [BitVec.add_assoc]; rfl]
          exact Y1.2.1))
    (ex_stp64_gpr 1#5 0#5 3#5 (by decide) (by decide) (by decide) 0x8#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168]; exact Y2.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168]
          rw [show g.c + 360#64 + 8#64 = g.c + 368#64 by rw [BitVec.add_assoc]; rfl]
          exact Y2.2.1))
    (by simp [leakedValues, evalAddrMode, upd]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, c8, c168,
    show g.c + 360#64 + 8#64 = g.c + 368#64 by rw [BitVec.add_assoc]; rfl, mkS_mem] at C1 C2 ⊢
  have Z1 := Y1.2.2
  have Z2 := Y2.2.2
  generalize (s1.write64 (g.c + 360#64) (lib.fnAddr g.pl "gcm_ghash_v8")).write64 (g.c + 368#64)
    (lib.fnAddr g.pl "gcm_gmult_v8") = u1 at Z1 C1 ⊢
  generalize (s2.write64 (g.c + 360#64) (lib.fnAddr g.pl "gcm_ghash_v8")).write64 (g.c + 368#64)
    (lib.fnAddr g.pl "gcm_gmult_v8") = u2 at Z2 C2 ⊢
  have mk : ∀ (w : CV) (z : List (BitVec 8)) (t0 t1 : BitVec 64), w.WF → z.length = 16 →
      (w.L = 0#64 ∧ w.M = 0#64 ∧ w.mres = [0, 0, 0, 0] ∧ w.ares = [0, 0, 0, 0] ∧
        w.blk = lib.fnAddr g.pl "aes_v8_encrypt" ∧ w.key = g.kp) →
      Wv g { { { { { w with gi := unpack64 y2 } with H := z } with gh := t0, gm := t1 } with
        gi := unpack64 (lib.fnAddr g.pl "gcm_init_v8") } with
        gh := lib.fnAddr g.pl "gcm_ghash_v8", gm := lib.fnAddr g.pl "gcm_gmult_v8" } := by
    intro w z t0 t1 W lz h
    exact ⟨⟨W.Y, W.EKi, W.EK0, W.X, lz, W.HT, W.HR, unpack64_length _, W.mres, W.ares, W.Xn⟩,
      h.1, h.2.1, rfl, rfl, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩
  refine tailc H _ _ (mk w1 h1z t0 t1 W1 lz1 z1) (mk w2 h2z t0 t1 W2 lz2 z2) sb1 sb2 run1 run2
    _ _ _ _ u1 u2 v1 v2 C1 C2 Z1 Z2
    (by repeat' first
          | exact g1
          | refine Regs.upd ?_ _ _ (by decide))
    (by repeat' first
          | exact g2
          | refine Regs.upd ?_ _ _ (by decide))
    (by simp [upd]) (by simp [upd])

/-- The context of zero bytes. -/
def zv : CV :=
  ⟨List.replicate 16 0, List.replicate 16 0, List.replicate 16 0, 0#64, 0#64,
    List.replicate 16 0, List.replicate 16 0, List.replicate 192 0, List.replicate 64 0,
    List.replicate 8 0, 0#64, 0#64, [0, 0, 0, 0], [0, 0, 0, 0], 0#64, 0#64, List.replicate 48 0⟩

theorem zv_wf : zv.WF := by constructor <;> simp [zv]

theorem zv_list : zv.list = List.replicate 448 0#8 := by decide +kernel

/-- Offset `0xe64c`: after `memset`. -/
theorem after_memset (H : Hyp g q1 q2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 zv) (M2 : Mem g q2 m2 zv)
    (a19 : r1 19#5 = g.c) (b19 : r2 19#5 = g.c)
    (a20 : r1 20#5 = lib.fnAddr g.pl "aes_v8_encrypt")
    (b20 : r2 20#5 = lib.fnAddr g.pl "aes_v8_encrypt")
    (a21 : r1 21#5 = g.kp) (b21 : r2 21#5 = g.kp)
    (k1 : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → r1 j = q1.r0 j)
    (k2 : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → r2 j = q2.r0 j) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe64c) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe64c) r2 g.T ps2 m2 v2) := by
  have c180 : (0x180#64 : BitVec 64) = 384#64 := rfl
  have e388 : g.c + 384#64 + 8#64 = g.c + 392#64 := by rw [BitVec.add_assoc]; rfl
  have A1 := wr_blk M1 (lib.fnAddr g.pl "aes_v8_encrypt") g.kp
  have A2 := wr_blk M2 (lib.fnAddr g.pl "aes_v8_encrypt") g.kp
  refine ga H 0xe64c run1 run2 C1 C2
    (ex_stp64_gpr 20#5 21#5 19#5 (by decide) (by decide) (by decide) 0x180#64
      (by rw [a19, c180]; exact A1.1) (by rw [a19, c180, e388]; exact A1.2.1))
    (ex_stp64_gpr 20#5 21#5 19#5 (by decide) (by decide) (by decide) 0x180#64
      (by rw [b19, c180]; exact A2.1) (by rw [b19, c180, e388]; exact A2.2.1))
    (by simp [leakedValues, evalAddrMode, a19, b19]) fun C1 C2 => ?_
  simp only [pc4, a19, b19, a20, b20, a21, b21, c180, e388, mkS_mem] at C1 C2 ⊢
  have N1 := A1.2.2
  have N2 := A2.2.2
  generalize (m1.write64 (g.c + 384#64) (lib.fnAddr g.pl "aes_v8_encrypt")).write64
    (g.c + 392#64) g.kp = n1 at N1 C1 ⊢
  generalize (m2.write64 (g.c + 384#64) (lib.fnAddr g.pl "aes_v8_encrypt")).write64
    (g.c + 392#64) g.kp = n2 at N2 C2 ⊢
  refine ga H 0xe650 run1 run2 C1 C2
    (ex_add_imm 22#5 19#5 (by decide) (by decide) 0x050#12)
    (ex_add_imm 22#5 19#5 (by decide) (by decide) 0x050#12) rfl fun C1 C2 => ?_
  simp only [pc4, a19, b19, show (0x050#12).zeroExtend 64 = 80#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe654 run1 run2 C1 C2 (ex_mov 2#5 21#5 (by decide) (by decide))
    (ex_mov 2#5 21#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a21, b21, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe658 run1 run2 C1 C2 (ex_mov 1#5 22#5 (by decide) (by decide))
    (ex_mov 1#5 22#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe65c run1 run2 C1 C2 (ex_mov 0#5 22#5 (by decide) (by decide))
    (ex_mov 0#5 22#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe660 run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 20#5 (by decide))
    (ex_blr _ _ _ _ _ _ _ _ 20#5 (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, a20, b20, mkS_mem] at C1 C2 ⊢
  have hf := ctPublicCallOk_aes_v8_encrypt.2.2 g.pl g.ex H.env
  have split : ∀ (q : Q) (m : Memory) (w : CV) (y : List (BitVec 8)),
      Mem g q m { w with H := y } ↔ m ⊨ (((g.c + 80#64) ↦ₛ y) ∗
        bytesIn g.roK g.kp q.ks) ∗ lib.dataInit g.pl ∗ ((g.c ↦ₛ w.Y) ∗
        ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
        ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
        ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
        ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
        ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q ∗
        armcapRes g.pl g.ca g.cap ∗ stackFrameAt g.T 4096 ∗ q.F) := by
    intro q m w y
    have e : ({ w with H := y }.mem g.c ∗ lib.dataInit g.pl ∗ Rest g q) =
        ((((g.c + 80#64) ↦ₛ y) ∗
        bytesIn g.roK g.kp q.ks) ∗ lib.dataInit g.pl ∗ ((g.c ↦ₛ w.Y) ∗
        ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
        ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
        ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
        ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
        ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q ∗
        armcapRes g.pl g.ca g.cap ∗ stackFrameAt g.T 4096 ∗ q.F)) := by
      unfold CV.mem Rest; simp only [sepConj_assoc]; ac_rfl
    unfold Mem; rw [e]
  have pre : ∀ (q : Q) (y : List (BitVec 8)) (c : State) (R : SepProp), KsOk q.ks →
      y.length = 16 → c.readReg64 .x0 = g.c + 80#64 → c.readReg64 .x1 = g.c + 80#64 →
      c.readReg64 .x2 = g.kp →
      (c.mem ⊨ (((g.c + 80#64) ↦ₛ y) ∗ bytesIn g.roK g.kp q.ks) ∗ R) →
      c.mem ⊨ encryptPre g.pl (none, g.roK, q.ks, y, y) c ∗ R := by
    intro q y c R hk hy h0 h1 h2 h
    simp only [encryptPre, ioPre, h0, h1, h2, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨hk, hy, hy⟩, ?_⟩
    rw [sat_pure_sep]
    exact ⟨trivial, Satisfies.of_eq h (by simp only [sepConj_assoc])⟩
  have s1 := (split q1 n1 { zv with blk := lib.fnAddr g.pl "aes_v8_encrypt", key := g.kp }
    zv.H).mp N1
  have s2 := (split q2 n2 { zv with blk := lib.fnAddr g.pl "aes_v8_encrypt", key := g.kp }
    zv.H).mp N2
  refine hf g.stop1 g.stop2 H.stop _ _ (none, g.roK, q1.ks, zv.H, zv.H)
    (none, g.roK, q2.ks, zv.H, zv.H) _ _
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, H.Tal, by simp [mkS, upd]⟩ ?_
    ⟨rfl, rfl, H.rounds⟩
    (pre q1 _ _ _ H.h1.ks zv_wf.H (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) s1)
    (pre q2 _ _ _ H.h2.ks zv_wf.H (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) s2) ?_
  · intro j hj
    have : j = 0#5 ∨ j = 1#5 ∨ j = 2#5 := by
      have : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
    rcases this with rfl | rfl | rfl <;> simp [mkS, upd]
  intro f1 f2 R1 R2 hpost
  simp only [encryptPost, encryptRet] at hpost
  obtain ⟨⟨y1, ly1, P1⟩, ⟨y2, ly2, P2⟩⟩ := hpost
  have back : ∀ (q : Q) (y : List (BitVec 8)) (w : CV) (c f : State),
      c.readReg64 .x0 = g.c + 80#64 → c.readReg64 .x1 = g.c + 80#64 → c.readReg64 .x2 = g.kp →
      Returns g.pl (ioPost none (c.readReg64 .x0) (c.readReg64 .x1) zv.H y ∗
        bytesIn g.roK (c.readReg64 .x2) q.ks) ((g.c ↦ₛ w.Y) ∗
        ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
        ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
        ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
        ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
        ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q ∗
        armcapRes g.pl g.ca g.cap ∗ stackFrameAt g.T 4096 ∗ q.F) f →
      Mem g q f.mem { w with H := y } := by
    intro q y w c f h0 h1 h2 h
    rw [split]
    unfold Returns at h
    rw [h0, h2] at h
    simp only [ioPost] at h
    exact Satisfies.of_eq h (by simp only [sepConj_assoc])
  have D1 := back q1 y1 { zv with blk := lib.fnAddr g.pl "aes_v8_encrypt", key := g.kp } _ f1
    (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) P1
  have D2 := back q2 y2 { zv with blk := lib.fnAddr g.pl "aes_v8_encrypt", key := g.kp } _ f2
    (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) P2
  have p1 : f1.pc = g.pl.base + BitVec.ofNat 64 0xe664 := by rw [R1.pc]; simp [mkS, upd]
  have p2 : f2.pc = g.pl.base + BitVec.ofNat 64 0xe664 := by rw [R2.pc]; simp [mkS, upd]
  have t1 : f1.sp = g.T := R1.sp
  have t2 : f2.sp = g.T := R2.sp
  have kr : ∀ (q : Q) (r f : BitVec 5 → BitVec 64), r 19#5 = g.c →
      (∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → r j = q.r0 j) →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 →
        f j = upd (upd (upd (upd (upd r 22#5 (g.c + 80#64)) 2#5 g.kp) 1#5 (g.c + 80#64)) 0#5
          (g.c + 80#64)) 30#5 (g.pl.base + BitVec.ofNat 64 (0xe660 + 4)) j) →
      Regs g q f := by
    intro q r f h19 hk h
    refine ⟨?_, ?_, fun j a b => ?_⟩
    · rw [h _ (by decide) (by decide)]; simp [upd, h19]
    · rw [h _ (by decide) (by decide)]; simp [upd]
    · have ne : ∀ i : BitVec 5, i.toNat < 23 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
        subst e; omega
      rw [h j (by omega) (by omega)]
      simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 0#5 (by decide)),
        if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 22#5 (by decide))]
      exact hk j a b
  have G1 : Regs g q1 f1.regs.regs := kr q1 r1 _ a19 k1 (fun j a b => R1.kept j a b)
  have G2 : Regs g q2 f2.regs.regs := kr q2 r2 _ b19 k2 (fun j a b => R2.kept j a b)
  have wf : ∀ y : List (BitVec 8), y.length = 16 →
      ({ { zv with blk := lib.fnAddr g.pl "aes_v8_encrypt", key := g.kp } with H := y } : CV).WF :=
    fun y ly => ⟨zv_wf.Y, zv_wf.EKi, zv_wf.EK0, zv_wf.X, ly, zv_wf.HT, zv_wf.HR, zv_wf.gi,
      zv_wf.mres, zv_wf.ares, zv_wf.Xn⟩
  have K := mid H _ _ (wf y1 ly1) (wf y2 ly2) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ f1 f2 R1.run R2.run f1.regs.regs f2.regs.regs f1.pstate
    f2.pstate f1.mem f2.mem f1.vregs.regs f2.vregs.regs R1.code R2.code D1 D2 G1 G2
  exact oe_congr (by rw [← p1, ← t1]; exact (mkS_self f1).symm)
    (by rw [← p2, ← t2]; exact (mkS_self f2).symm) K

/-- One run at the entry. -/
theorem side {pl : Placement} {c : State} {cb ks : List (BitVec 8)} {roK : Bool}
    {ca : BitVec 64} {cap : BitVec 32} {F : SepProp}
    (hm : c.mem ⊨ gcmInitPre pl (roK, cb, ks, ca, cap) c ∗ lib.dataInit pl ∗ F) :
    cb.length = 448 ∧ KsOk ks ∧ CapOk cap ∧
      c.readReg64 .x2 = lib.fnAddr pl "aes_v8_encrypt" ∧
    c.mem.canWrite (c.sp - 48#64) 8 = true ∧ c.mem.canWrite (c.sp - 40#64) 8 = true ∧
    c.mem.canWrite (c.sp - 32#64) 8 = true ∧ c.mem.canWrite (c.sp - 24#64) 8 = true ∧
    c.mem.canWrite (c.sp - 16#64) 8 = true ∧ c.mem.canWrite (c.sp - 8#64) 8 = true ∧
    ∀ a b d e f g : BitVec 64,
      ((((((c.mem.write64 (c.sp - 48#64) a).write64 (c.sp - 40#64) b).write64
        (c.sp - 32#64) d).write64 (c.sp - 24#64) e).write64 (c.sp - 16#64) f).write64
        (c.sp - 8#64) g ⊨ ((c.readReg64 .x0) ↦ₛ cb) ∗
          (((c.sp - 48#64) ↦₆₄ a) ∗ ((c.sp - 40#64) ↦₆₄ b) ∗ ((c.sp - 32#64) ↦₆₄ d) ∗
          ((c.sp - 24#64) ↦₆₄ e) ∗ ((c.sp - 16#64) ↦₆₄ f) ∗ ((c.sp - 8#64) ↦₆₄ g)) ∗
          bytesIn roK (c.readReg64 .x1) ks ∗ armcapRes pl ca cap ∗
          stackFrameAt (c.sp - 48#64) 4096 ∗ lib.dataInit pl ∗ F) := by
  unfold gcmInitPre at hm
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨⟨hl, hK, hcap, hx2⟩, hm⟩ := hm
  rw [region_frame c 4144 rfl (by omega) (by omega),
    frame_split c.sp 48 4096 4144 rfl rfl (by omega) rfl (by omega), frame48,
    show BitVec.ofNat 64 48 = 48#64 from rfl] at hm
  have hm2 : c.mem ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64,
      ∃∗ v3 : BitVec 64, ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64,
      ((c.sp - 48#64) ↦₆₄ v0) ∗ ((c.sp - 40#64) ↦₆₄ v1) ∗ ((c.sp - 32#64) ↦₆₄ v2) ∗
      ((c.sp - 24#64) ↦₆₄ v3) ∗ ((c.sp - 16#64) ↦₆₄ v4) ∗ ((c.sp - 8#64) ↦₆₄ v5)) ∗
      (((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK (c.readReg64 .x1) ks ∗ armcapRes pl ca cap ∗
        stackFrameAt (c.sp - 48#64) 4096 ∗ lib.dataInit pl ∗ F) :=
    Satisfies.of_eq hm (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨o0, o1, o2, o3, o4, o5, hm2⟩ := hm2
  simp only [sepConj_assoc] at hm2
  refine ⟨hl, hK, hcap, hx2, ?_⟩
  generalize c.mem = m at hm2 ⊢
  generalize hQ : (((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK (c.readReg64 .x1) ks ∗
    armcapRes pl ca cap ∗ stackFrameAt (c.sp - 48#64) 4096 ∗ lib.dataInit pl ∗ F) = Q
  have hm3 : m ⊨ ((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 40#64) ↦₆₄ o1) ∗
      ((c.sp - 32#64) ↦₆₄ o2) ∗ ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗
      ((c.sp - 8#64) ↦₆₄ o5) ∗ Q := by
    rw [← hQ]; exact hm2
  have cw : ∀ (x w : BitVec 64) (R : SepProp), (m ⊨ (x ↦₆₄ w) ∗ R) → m.canWrite x 8 = true :=
    fun x w R h => (sat64_read h).2.2
  refine ⟨cw _ _ _ hm3,
    cw (c.sp - 40#64) o1 (((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 32#64) ↦₆₄ o2) ∗
      ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)),
    cw (c.sp - 32#64) o2 (((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 40#64) ↦₆₄ o1) ∗
      ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)),
    cw (c.sp - 24#64) o3 (((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 40#64) ↦₆₄ o1) ∗
      ((c.sp - 32#64) ↦₆₄ o2) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)),
    cw (c.sp - 16#64) o4 (((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 40#64) ↦₆₄ o1) ∗
      ((c.sp - 32#64) ↦₆₄ o2) ∗ ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)),
    cw (c.sp - 8#64) o5 (((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 40#64) ↦₆₄ o1) ∗
      ((c.sp - 32#64) ↦₆₄ o2) ∗ ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)), fun a b d e f g => ?_⟩
  have n0 := sat64_write hm3 a
  have n1 := sat64_write (a := c.sp - 40#64) (v := o1) (F := ((c.sp - 48#64) ↦₆₄ a) ∗
    ((c.sp - 32#64) ↦₆₄ o2) ∗ ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗
    ((c.sp - 8#64) ↦₆₄ o5) ∗ Q) (Satisfies.of_eq n0 (by ac_rfl)) b
  have n2 := sat64_write (a := c.sp - 32#64) (v := o2) (F := ((c.sp - 48#64) ↦₆₄ a) ∗
    ((c.sp - 40#64) ↦₆₄ b) ∗ ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗
    ((c.sp - 8#64) ↦₆₄ o5) ∗ Q) (Satisfies.of_eq n1 (by ac_rfl)) d
  have n3 := sat64_write (a := c.sp - 24#64) (v := o3) (F := ((c.sp - 48#64) ↦₆₄ a) ∗
    ((c.sp - 40#64) ↦₆₄ b) ∗ ((c.sp - 32#64) ↦₆₄ d) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗
    ((c.sp - 8#64) ↦₆₄ o5) ∗ Q) (Satisfies.of_eq n2 (by ac_rfl)) e
  have n4 := sat64_write (a := c.sp - 16#64) (v := o4) (F := ((c.sp - 48#64) ↦₆₄ a) ∗
    ((c.sp - 40#64) ↦₆₄ b) ∗ ((c.sp - 32#64) ↦₆₄ d) ∗ ((c.sp - 24#64) ↦₆₄ e) ∗
    ((c.sp - 8#64) ↦₆₄ o5) ∗ Q) (Satisfies.of_eq n3 (by ac_rfl)) f
  have n5 := sat64_write (a := c.sp - 8#64) (v := o5) (F := ((c.sp - 48#64) ↦₆₄ a) ∗
    ((c.sp - 40#64) ↦₆₄ b) ∗ ((c.sp - 32#64) ↦₆₄ d) ∗ ((c.sp - 24#64) ↦₆₄ e) ∗
    ((c.sp - 16#64) ↦₆₄ f) ∗ Q) (Satisfies.of_eq n4 (by ac_rfl)) g
  exact Satisfies.of_eq n5 (by rw [← hQ]; ac_rfl)

theorem sub_add_off (x a b c : BitVec 64) (h : c + b = a) : x - a + b = x - c := by
  subst h; bv_omega

theorem sub_neg48 (x : BitVec 64) : x - 48#64 = x + 0xffffffffffffffd0#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem init_call {pl : Placement} {ex : String → Option (State → State)} (hEnv : EnvOk pl ex) :
    CallCT pl ex (pl.base + BitVec.ofNat 64 0xe620) 3 gcmInitPre gcmInitPub
      (gcmInitPost pl) := by
  intro stop1 stop2 hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨roK, cb1, ks1, ca, cap⟩ := x1
  obtain ⟨roK2, cb2, ks2, ca2, cap2⟩ := x2
  obtain ⟨hro, hrounds, hca, hcap⟩ := hpub
  subst hro hca hcap
  have hP := placeable hEnv
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  have S1 := side hm1
  have S2 := side hm2
  obtain ⟨hl1, hK1, hcapok, hx21, w10, w11, w12, w13, w14, w15, W1⟩ := S1
  obtain ⟨hl2, hK2, _, hx22, w20, w21, w22, w23, w24, w25, W2⟩ := S2
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a11 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have a22 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  have e10 : c1.readReg64 .x0 = c1.regs.regs 0#5 := rfl
  have e20 : c2.readReg64 .x0 = c1.regs.regs 0#5 := a0
  have e11 : c1.readReg64 .x1 = c1.regs.regs 1#5 := rfl
  have e21 : c2.readReg64 .x1 = c1.regs.regs 1#5 := a11
  have hx2 : c1.regs.regs 2#5 = lib.fnAddr pl "aes_v8_encrypt" := hx21
  let g : G := ⟨pl, ex, stop1, stop2, c1.regs.regs 0#5, c1.regs.regs 1#5, c1.sp, roK, ca, cap⟩
  let q1 : Q := ⟨c1, ks1, F1⟩
  let q2 : Q := ⟨c2, ks2, F2⟩
  have H : Hyp g q1 q2 := by
    refine ⟨hEnv, hc, ⟨hK1, rfl, rfl, rfl, hx2⟩, ⟨hK2, hsp.symm, a0, a11, a22.trans hx2⟩,
      hal, hrounds, hcapok, hlr, ?_⟩
    intro f1 f2 cb1 cb2 R1 R2 k1 k2 kp' P1 P2
    refine hk f1 f2 R1 R2 ⟨cb1, cb2, ?_, ?_, kp', ?_, ?_⟩
    · exact k1
    · rw [e21]; exact k2
    · exact P1
    · show Returns pl ((c2.readReg64 .x0 ↦ₛ cb2) ∗ bytesIn roK (c2.readReg64 .x1) ks2 ∗
        armcapRes pl ca cap ∗ stackFrame c2 4144) F2 f2
      rw [e20, e21]; exact P2
  rw [← mkS_self c1, ← mkS_self c2, hpc1, hpc2, ← hsp]
  have eneg : c1.sp + 0xffffffffffffffd0#64 = g.T := (sub_neg48 c1.sp).symm
  have t : ∀ (a b : BitVec 64), b + a = 48#64 → g.T + a = c1.sp - b :=
    fun a b h => sub_add_off c1.sp 48#64 a b h
  have t8 : g.T + 8#64 = c1.sp - 40#64 := t 8#64 40#64 (by decide)
  have t16 : g.T + 16#64 = c1.sp - 32#64 := t 16#64 32#64 (by decide)
  have t24 : g.T + 24#64 = c1.sp - 24#64 := t 24#64 24#64 (by decide)
  have t32 : g.T + 32#64 = c1.sp - 16#64 := t 32#64 16#64 (by decide)
  have t40 : g.T + 40#64 = c1.sp - 8#64 := t 40#64 8#64 (by decide)
  have eT : c1.sp - 48#64 = g.T := rfl
  rw [← hsp] at W2 w20 w21 w22 w23 w24 w25
  rw [e20, e21] at W2
  rw [e10, e11] at W1
  have M1 := W1 (c1.regs.regs 29#5) (c1.regs.regs 30#5) (c1.regs.regs 19#5)
    (c1.regs.regs 20#5) (c1.regs.regs 21#5) (c1.regs.regs 22#5)
  have M2 := W2 (c2.regs.regs 29#5) (c2.regs.regs 30#5) (c2.regs.regs 19#5)
    (c2.regs.regs 20#5) (c2.regs.regs 21#5) (c2.regs.regs 22#5)
  clear W1 W2
  have e10r : q1.r0 = c1.regs.regs := rfl
  have e20r : q2.r0 = c2.regs.regs := rfl
  generalize hr1 : c1.regs.regs = r1 at *
  generalize hr2 : c2.regs.regs = r2 at *
  generalize hmm1 : c1.mem = m1 at *
  generalize hmm2 : c2.mem = m2 at *
  generalize c1.pstate = ps1
  generalize c2.pstate = ps2
  generalize c1.vregs.regs = v1
  generalize c2.vregs.regs = v2
  have cw : ∀ (m : Memory) (a b x : BitVec 64), m.canWrite x 8 = true →
      (m.write64 a b).canWrite x 8 = true := fun m a b x h => (mono_write64 m a b x 8).2 h
  have ec : g.c = r1 0#5 := by show c1.regs.regs 0#5 = _; rw [hr1]
  have ek : g.kp = r1 1#5 := by show c1.regs.regs 1#5 = _; rw [hr1]
  refine ga H 0xe620 hrun1 hrun2 hCL1 hCL2 (ex_hint _) (ex_hint _) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe624 hrun1 hrun2 C1 C2
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffd0#64 hal
      (by rw [eneg]; exact w10) (by rw [eneg, t8]; exact w11))
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffd0#64 hal
      (by rw [eneg]; exact w20) (by rw [eneg, t8]; exact w21)) rfl fun C1 C2 => ?_
  simp only [pc4, eneg, t8, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe628 hrun1 hrun2 C1 C2 (ex_add_gpr_sp 29#5 (by decide) 0#12)
    (ex_add_gpr_sp 29#5 (by decide) 0#12) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  have e18 : g.T + 16#64 + 8#64 = g.T + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e28 : g.T + 32#64 + 8#64 = g.T + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine ga H 0xe62c hrun1 hrun2 C1 C2
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal
      (by rw [t16]; exact cw _ _ _ _ (cw _ _ _ _ w12))
      (by rw [e18, t24]; exact cw _ _ _ _ (cw _ _ _ _ w13)))
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal
      (by rw [t16]; exact cw _ _ _ _ (cw _ _ _ _ w22))
      (by rw [e18, t24]; exact cw _ _ _ _ (cw _ _ _ _ w23))) rfl fun C1 C2 => ?_
  simp only [pc4, e18, t16, t24, sub_add_off c1.sp 32#64 8#64 24#64 (by decide), upd_apply,
    BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe630 hrun1 hrun2 C1 C2 (ex_mov 19#5 0#5 (by decide) (by decide))
    (ex_mov 19#5 0#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a0, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe634 hrun1 hrun2 C1 C2 (ex_mov 20#5 2#5 (by decide) (by decide))
    (ex_mov 20#5 2#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a22, hx2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe638 hrun1 hrun2 C1 C2 (ex_movz64 2#5 (by decide) 0x1c0#16)
    (ex_movz64 2#5 (by decide) 0x1c0#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe63c hrun1 hrun2 C1 C2
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal
      (by rw [t32]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w14))))
      (by rw [e28, t40]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w15)))))
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal
      (by rw [t32]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w24))))
      (by rw [e28, t40]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w25)))))
    rfl fun C1 C2 => ?_
  simp only [pc4, e28, t32, t40, sub_add_off c1.sp 16#64 8#64 8#64 (by decide), upd_apply,
    BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  generalize ((((((m1.write64 g.T (r1 29#5)).write64 (c1.sp - 40#64)
    (r1 30#5)).write64 (c1.sp - 32#64) (r1 19#5)).write64 (c1.sp - 24#64) (r1 20#5)).write64
    (c1.sp - 16#64) (r1 21#5)).write64 (c1.sp - 8#64) (r1 22#5)) = n1 at M1 C1 ⊢
  generalize ((((((m2.write64 g.T (r2 29#5)).write64 (c1.sp - 40#64)
    (r2 30#5)).write64 (c1.sp - 32#64) (r2 19#5)).write64 (c1.sp - 24#64) (r2 20#5)).write64
    (c1.sp - 16#64) (r2 21#5)).write64 (c1.sp - 8#64) (r2 22#5)) = n2 at M2 C2 ⊢
  refine ga H 0xe640 hrun1 hrun2 C1 C2 (ex_mov 21#5 1#5 (by decide) (by decide))
    (ex_mov 21#5 1#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a11, ← ek, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe644 hrun1 hrun2 C1 C2 (ex_movz32' 1#5 (by decide) 0#16)
    (ex_movz32' 1#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  -- bl memset
  have hrel : T.relocAt? 0xe648 =
      some { off := 0xe648, kind := .call26, sym := "memset" } := by decide +kernel
  have htgt : T.target pl { off := 0xe648, kind := .call26, sym := "memset" } = pl.ρ "memset" :=
    target_extern rfl rfl (by decide +kernel)
  have fb : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m
      (pl.base + BitVec.ofNat 64 0xe648) = some (.bl (T.target pl
        { off := 0xe648, kind := .call26, sym := "memset" } -
        (pl.base + BitVec.ofNat 64 0xe648))) := fun m h =>
    fetch_bl hP h hrel rfl (by decide +kernel) (wa 10 0xe648 0x94000000#32 rfl rfl)
  refine rstep hc hrun1 hrun2 (fb _ C1) (fb _ C2) rfl ?_
  rw [ex_bl, ex_bl, htgt, add_sub_self', pc4]
  have hmem : "memset" ∈ opensslDebianAesGcmCtText.externs := by decide +kernel
  have hs : HookSat ex "memset" VerifiedLibraries.Musl.cryptoMemsetSpec := memsetOk hEnv
  -- what the hook needs and gives, in one run
  have go : ∀ (q : Q) (cb : List (BitVec 8)) (c : State), cb.length = 448 → c.sp = g.T →
      c.readReg64 .x0 = g.c → (c.readReg32 .x1).truncate 8 = 0#8 →
      (c.readReg64 .x2).toNat = 448 →
      (c.mem ⊨ (g.c ↦ₛ cb) ∗
        (((c1.sp - 48#64) ↦₆₄ q.r0 29#5) ∗ ((c1.sp - 40#64) ↦₆₄ q.r0 30#5) ∗
        ((c1.sp - 32#64) ↦₆₄ q.r0 19#5) ∗ ((c1.sp - 24#64) ↦₆₄ q.r0 20#5) ∗
        ((c1.sp - 16#64) ↦₆₄ q.r0 21#5) ∗ ((c1.sp - 8#64) ↦₆₄ q.r0 22#5)) ∗
        bytesIn g.roK g.kp q.ks ∗ armcapRes pl ca cap ∗
        stackFrameAt (c1.sp - 48#64) 4096 ∗ lib.dataInit pl ∗ q.F) →
      c.mem ⊨ VerifiedLibraries.Musl.cryptoMemsetSpec.pre (g.c, 0#8, 448) c ∗
        (Slots g q ∗ bytesIn g.roK g.kp q.ks ∗ armcapRes pl ca cap ∗ lib.dataInit pl ∗ q.F) := by
    intro q cb c hl hs h0 h1 h2 h
    simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
      ProofLib.stackAt, VerifiedLibraries.Musl.externStack, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨h0, h1, h2⟩, ?_⟩
    have e4096 : stackFrameAt g.T 4096 = memRegion (g.T - BitVec.ofNat 64 4096) 4096 :=
      (region_frame (mkS default 0 (fun _ => 0) g.T default default (fun _ => 0)) 4096 rfl
        (by omega) (by omega)).symm
    rw [show c1.sp - 48#64 = g.T from rfl, e4096, ← t8, ← t16, ← t24, ← t32, ← t40] at h
    have h' : c.mem ⊨ (g.c ↦ₛ cb) ∗ (memRegion (g.T - BitVec.ofNat 64 4096) 4096 ∗ Slots g q ∗
        bytesIn g.roK g.kp q.ks ∗ armcapRes pl ca cap ∗ lib.dataInit pl ∗ q.F) := by
      unfold Slots
      exact Satisfies.of_eq h (by simp only [sepConj_assoc]; ac_rfl)
    have h2 := sat_sep_mono h' (bytes_entails_memRegion g.c cb)
    rw [hl] at h2
    rw [hs]
    exact Satisfies.of_eq h2 (by ac_rfl)
  rw [← ec, ← ek, e10r.symm] at M1
  rw [← ec, ← ek, e20r.symm] at M2
  have pre1 := go q1 cb1
  have pre2 := go q2 cb2
  refine oe_extern hEnv "memset" hmem hs hc rfl rfl hrun1 hrun2 rfl
    (by simpa [State.spAligned] using H.Tal) (by simpa [State.spAligned] using H.Tal)
    (argsEq3 (by simp [mkS, upd, a0, ← ec]) (by simp [mkS, upd]) (by simp [mkS, upd]))
    (g.c, 0#8, 448) (g.c, 0#8, 448) _ _
    (pre1 (mkS c1 (pl.ρ "memset") _ g.T _ n1 _) hl1 rfl
      (by simp [mkS_readGpr, upd, ← ec])
      (by rfl)
      (by simp [mkS_readGpr, upd]) M1)
    (pre2 (mkS c2 (pl.ρ "memset") _ g.T _ n2 _) hl2 rfl
      (by simp [mkS_readGpr, upd, a0, ← ec])
      (by rfl)
      (by simp [mkS_readGpr, upd]) M2) ?_
  intro f hf O1 O2
  have E1 := extern_ret hs hf (by
      rw [mkS_pc, hook_extern (linkOk hEnv) "memset" hmem, hf]) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simpa using hrun1)
    (pre1 (mkS c1 (pl.ρ "memset") _ g.T _ n1 _) hl1 rfl
      (by simp [mkS_readGpr, upd, ← ec])
      (by rfl)
      (by simp [mkS_readGpr, upd]) M1)
    (by simpa [State.spAligned] using H.Tal) (by simpa using C1) O1
  have E2 := extern_ret hs hf (by
      rw [mkS_pc, hook_extern (linkOk hEnv) "memset" hmem, hf]) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simpa using hrun2)
    (pre2 (mkS c2 (pl.ρ "memset") _ g.T _ n2 _) hl2 rfl
      (by simp [mkS_readGpr, upd, a0, ← ec])
      (by rfl)
      (by simp [mkS_readGpr, upd]) M2)
    (by simpa [State.spAligned] using H.Tal) (by simpa using C2) O2
  obtain ⟨q1pc, q1sp, q1run, q1code, q1kept, q1post⟩ := E1
  obtain ⟨q2pc, q2sp, q2run, q2code, q2kept, q2post⟩ := E2
  have post : ∀ (q : Q) (c d : State), c.sp = g.T →
      (d.mem ⊨ VerifiedLibraries.Musl.cryptoMemsetSpec.post (g.c, 0#8, 448) c d ∗
        (Slots g q ∗ bytesIn g.roK g.kp q.ks ∗ armcapRes pl ca cap ∗ lib.dataInit pl ∗ q.F)) →
      Mem g q d.mem zv := by
    intro q c d hs h
    simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
      ProofLib.stackAt, VerifiedLibraries.Musl.externStack, sepConj_assoc] at h
    rw [sat_pure_sep] at h
    obtain ⟨_, h⟩ := h
    have e4096 : stackFrameAt g.T 4096 = memRegion (g.T - BitVec.ofNat 64 4096) 4096 :=
      (region_frame (mkS default 0 (fun _ => 0) g.T default default (fun _ => 0)) 4096 rfl
        (by omega) (by omega)).symm
    rw [hs, ← e4096, ← zv_list, CV.mem_eq zv_wf] at h
    unfold Mem Rest
    exact Satisfies.of_eq h (by ac_rfl)
  have D1 := post q1 _ _ rfl q1post
  have D2 := post q2 _ _ rfl q2post
  generalize hf1 : f (mkS c1 (pl.ρ "memset") _ g.T _ n1 _) = f1 at *
  generalize hf2 : f (mkS c2 (pl.ρ "memset") _ g.T _ n2 _) = f2 at *
  have p1 : f1.pc = pl.base + BitVec.ofNat 64 0xe64c := by rw [q1pc]; simp [mkS, upd, g]
  have p2 : f2.pc = pl.base + BitVec.ofNat 64 0xe64c := by rw [q2pc]; simp [mkS, upd, g]
  have s1' : f1.sp = g.T := q1sp
  have s2' : f2.sp = g.T := q2sp
  have ne : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → ∀ i : BitVec 5,
      i.toNat < 23 ∨ 29 ≤ i.toNat → j ≠ i := fun j a b i hi e => by subst e; omega
  have K := after_memset H f1 f2 q1run q2run f1.regs.regs f2.regs.regs f1.pstate f2.pstate
    f1.mem f2.mem f1.vregs.regs f2.vregs.regs q1code q2code D1 D2
    (by rw [q1kept _ (by decide) (by decide)]; simp [mkS, upd, ec])
    (by rw [q2kept _ (by decide) (by decide)]; simp [mkS, upd, ec])
    (by rw [q1kept _ (by decide) (by decide)]; simp [mkS, upd, g])
    (by rw [q2kept _ (by decide) (by decide)]; simp [mkS, upd, g])
    (by rw [q1kept _ (by decide) (by decide)]; simp [mkS, upd])
    (by rw [q2kept _ (by decide) (by decide)]; simp [mkS, upd])
    (fun j a b => by
      have n := ne j a b
      rw [q1kept j (by omega) (by omega), e10r]
      simp [mkS, upd, n 1#5 (by decide), n 21#5 (by decide), n 2#5 (by decide),
        n 20#5 (by decide), n 19#5 (by decide), n 29#5 (by decide), n 30#5 (by decide)])
    (fun j a b => by
      have n := ne j a b
      rw [q2kept j (by omega) (by omega), e20r]
      simp [mkS, upd, n 1#5 (by decide), n 21#5 (by decide), n 2#5 (by decide),
        n 20#5 (by decide), n 19#5 (by decide), n 29#5 (by decide), n 30#5 (by decide)])
  exact oe_congr (by rw [← p1, ← s1']; exact (mkS_self f1).symm)
    (by rw [← p2, ← s2']; exact (mkS_self f2).symm) K

end AesGcmCtGcm.Init

open AesGcmDebianCt in
theorem AesGcmCtGcm.Init.init_proof :
    ctPublicCallOk "CRYPTO_gcm128_init" 3 gcmInitPre gcmInitPub gcmInitPost :=
  AesGcmCtFw.publicCallOk_intro 0xe620
    (by unfold lib opensslDebianAesGcmCtLib; decide +kernel) (by decide +kernel)
    fun _ _ hE => AesGcmCtGcm.Init.init_call hE
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "CRYPTO_gcm128_init" 3 gcmInitPre gcmInitPub
      gcmInitPost :=
  AesGcmCtGcm.Init.init_proof
