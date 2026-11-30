-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_setiv
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T02:20:40.526651+00:00
-- url     : https://prove2.me/submissions/0e992231-19ab-4e81-9ab5-a5d804603941

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Theorems.hex_35.hex_56.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_gmult_v8
import Theorems.hex_7c.hex_c2.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_encrypt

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

theorem lib_text : opensslDebianAesGcmCtLib.text = opensslDebianAesGcmCtText := by
  unfold opensslDebianAesGcmCtLib; rfl

theorem text_code : opensslDebianAesGcmCtText.code = opensslDebianAesGcmCtPlacedCode := by
  unfold opensslDebianAesGcmCtText; rfl

theorem code_length : opensslDebianAesGcmCtPlacedCode.length = 67272 := by decide +kernel

theorem text_length : opensslDebianAesGcmCtLib.text.code.length = 67272 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmCtText.align = 32 := by unfold opensslDebianAesGcmCtText; rfl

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

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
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

theorem ex_strb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + r k) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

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

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ldrb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + r k)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_str64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega
theorem c_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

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

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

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

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ AesGcmDebian.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

theorem leBytes16_split (v : BitVec 128) :
    leBytes 16 v = unpack64 (v.extractLsb' 0 64) ++ unpack64 (v.extractLsb' 64 64) := by
  apply List.ext_getElem (by simp [leBytes_length])
  intro j h1 h2
  rw [leBytes_getElem]
  rw [leBytes_length] at h1
  rw [List.getElem_append]
  split
  · rename_i h
    rw [unpack64_length] at h
    rw [unpack64_getElem _ _ h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * j + i < 64 by omega]
  · rename_i h
    rw [unpack64_length] at h
    simp only [unpack64_length]
    rw [unpack64_getElem _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * (j - 8) + i < 64 by omega,
      show 64 + (8 * (j - 8) + i) = 8 * j + i by omega]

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

/-- A 128-bit store at offset `off` of owned bytes. -/
theorem sat_write128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 16 ≤ bs.length) (w : BitVec 128) :
    m.canWrite (a + BitVec.ofNat 64 off) 16 = true ∧
    m.write128 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (leBytes 16 w)) ∗ F := by
  have h1 := sat_write64' hs off (by omega) (w.extractLsb' 0 64)
  have l1 : (splice bs off (unpack64 (w.extractLsb' 0 64))).length = bs.length :=
    splice_length _ _ _ (by simp; omega)
  have h2 := sat_write64' h1.2 (off + 8) (by omega) (w.extractLsb' 64 64)
  have h0 := sat_write64' hs (off + 8) (by omega) (w.extractLsb' 64 64)
  refine ⟨?_, ?_⟩
  · refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hs (off + i) (by omega)
    rw [add_add_ofNat]; exact this.2.1
  · have e : splice (splice bs off (unpack64 (w.extractLsb' 0 64))) (off + 8)
        (unpack64 (w.extractLsb' 64 64)) = splice bs off (leBytes 16 w) := by
      rw [leBytes16_split]
      unfold splice
      simp only [unpack64_length, List.length_append]
      have lt : (bs.take off).length = off := by simp; omega
      have l2 : (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length = off + 8 := by
        rw [List.length_append, lt, unpack64_length]
      rw [List.take_left' l2, show off + 8 + 8 = off + 16 by omega, List.drop_append,
        List.drop_of_length_le (show (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length ≤ off + 16
          by omega), l2, List.nil_append, List.drop_drop,
        show off + 8 + (off + 16 - (off + 8)) = off + (8 + 8) by omega]
      simp only [List.append_assoc]
    rw [← e]
    simp only [Memory.write128, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    exact h2.2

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

theorem ex_ldrq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canRead (r n + off) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n + off))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, hc]

theorem ex_strq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canWrite (r n + off) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write128 (r n + off) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hn, hc]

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

/-! ## Stores and loads of single cells -/

theorem cell_read {m : Memory} {a v : BitVec 64} {P F : SepProp} (hs : m ⊨ P)
    (e : P = (a ↦₆₄ v) ∗ F) : m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  subst e; exact sat64_read hs

/-! ## Words inside readable bytes -/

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

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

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

/-! ## Instructions and memory (ported from mission B) -/

/-! ## Carving a slice out of owned bytes -/

/-- Owned bytes `bs` at `a` without the `n` bytes at offset `off`. -/
theorem sat_write8 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off < bs.length) (b : BitVec 8) :
    m.canWrite (a + BitVec.ofNat 64 off) 1 = true ∧
    m.write8 (a + BitVec.ofNat 64 off) b ⊨ (a ↦ₛ bs.set off b) ∗ F := by
  refine ⟨canWrite_of fun i hi => ?_, sat_bytes_write hs off h b⟩
  have := (sat_bytes_read hs off h).2.1
  have e : i = 0 := by omega
  subst e
  simpa using this

theorem set4_eq_splice (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length)
    (a b c d : BitVec 8) :
    (((bs.set off a).set (off + 1) b).set (off + 2) c).set (off + 3) d =
      splice bs off [a, b, c, d] := by
  apply List.ext_getElem
  · simp [splice]; omega
  · intro i h1 h2
    simp only [splice, List.getElem_set, List.getElem_append, List.getElem_take, List.getElem_drop,
      List.length_append, List.length_take, List.length_cons, List.length_nil,
      Nat.min_eq_left (show off ≤ bs.length by omega)]
    by_cases h3 : i < off
    · simp [h3, show i < off + 4 by omega, show off + 3 ≠ i by omega, show off + 2 ≠ i by omega,
        show off + 1 ≠ i by omega, show off ≠ i by omega]
    · by_cases h4 : i < off + 4
      · have : i = off ∨ i = off + 1 ∨ i = off + 2 ∨ i = off + 3 := by omega
        rcases this with e | e | e | e <;> subst e <;> simp
      · simp [h3, h4, show off + 3 ≠ i by omega, show off + 2 ≠ i by omega,
          show off + 1 ≠ i by omega, show off ≠ i by omega,
          show off + (0 + 1 + 1 + 1 + 1) + (i - (off + (0 + 1 + 1 + 1 + 1))) = i by omega]

theorem sat_write32 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 4 ≤ bs.length) (w : BitVec 32) :
    m.canWrite (a + BitVec.ofNat 64 off) 4 = true ∧
    m.write32 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (leBytes 4 w)) ∗ F := by
  have e : leBytes 4 w = [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8,
      w.extractLsb' 24 8] := by simp [leBytes, List.range_succ]
  refine ⟨canWrite_of fun i hi => ?_, ?_⟩
  · rw [add_add_ofNat]; exact (sat_bytes_read hs (off + i) (by omega)).2.1
  have s0 := (sat_write8 hs off (by omega) (w.extractLsb' 0 8)).2
  have s1 := (sat_write8 s0 (off + 1) (by simp; omega) (w.extractLsb' 8 8)).2
  have s2 := (sat_write8 s1 (off + 2) (by simp; omega) (w.extractLsb' 16 8)).2
  have s3 := (sat_write8 s2 (off + 3) (by simp; omega) (w.extractLsb' 24 8)).2
  rw [set4_eq_splice _ _ h, ← e] at s3
  simp only [Memory.write32, show a + BitVec.ofNat 64 off + 0#64 = a + BitVec.ofNat 64 off from
      BitVec.add_zero _,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, add_add_ofNat]
  exact s3

/-! ## Extra instructions -/

variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_strw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ^^^ (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn, hk]

theorem ex_add_imm32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + imm.zeroExtend 32).zeroExtend 64)) sp ps m v := by
  have e : ∀ x y : BitVec 32, (AddWithCarry32 x y false).1 = x + y := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_setWidth]
    omega
  have e2 : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, e, hd, hn]
  try rw [← e2]; rfl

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

theorem chunk (l : List (BitVec 8)) (k n : Nat) (h : l.length = n) (hk : k ≤ n) :
    ∃ a b : List (BitVec 8), l = a ++ b ∧ a.length = k ∧ b.length = n - k :=
  ⟨l.take k, l.drop k, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩

theorem CV.split (cb : List (BitVec 8)) (h : cb.length = 448) :
    ∃ v : CV, v.WF ∧ cb = v.list := by
  obtain ⟨Y, c1, rfl, hY, h1⟩ := chunk cb 16 448 h (by omega)
  obtain ⟨EKi, c2, rfl, hEKi, h2⟩ := chunk c1 16 _ h1 (by omega)
  obtain ⟨EK0, c3, rfl, hEK0, h3⟩ := chunk c2 16 _ h2 (by omega)
  obtain ⟨L, c4, rfl, hL, h4⟩ := chunk c3 8 _ h3 (by omega)
  obtain ⟨M, c5, rfl, hM, h5⟩ := chunk c4 8 _ h4 (by omega)
  obtain ⟨X, c6, rfl, hX, h6⟩ := chunk c5 16 _ h5 (by omega)
  obtain ⟨H, c7, rfl, hH, h7⟩ := chunk c6 16 _ h6 (by omega)
  obtain ⟨HT, c8, rfl, hHT, h8⟩ := chunk c7 192 _ h7 (by omega)
  obtain ⟨HR, c9, rfl, hHR, h9⟩ := chunk c8 64 _ h8 (by omega)
  obtain ⟨gi, c10, rfl, hgi, h10⟩ := chunk c9 8 _ h9 (by omega)
  obtain ⟨gh, c11, rfl, hgh, h11⟩ := chunk c10 8 _ h10 (by omega)
  obtain ⟨gm, c12, rfl, hgm, h12⟩ := chunk c11 8 _ h11 (by omega)
  obtain ⟨mres, c13, rfl, hmres, h13⟩ := chunk c12 4 _ h12 (by omega)
  obtain ⟨ares, c14, rfl, hares, h14⟩ := chunk c13 4 _ h13 (by omega)
  obtain ⟨blk, c15, rfl, hblk, h15⟩ := chunk c14 8 _ h14 (by omega)
  obtain ⟨key, Xn, rfl, hkey, h16⟩ := chunk c15 8 _ h15 (by omega)
  obtain ⟨wL, rfl⟩ := bytes8_word L hL
  obtain ⟨wM, rfl⟩ := bytes8_word M hM
  obtain ⟨wgh, rfl⟩ := bytes8_word gh hgh
  obtain ⟨wgm, rfl⟩ := bytes8_word gm hgm
  obtain ⟨wblk, rfl⟩ := bytes8_word blk hblk
  obtain ⟨wkey, rfl⟩ := bytes8_word key hkey
  exact ⟨⟨Y, EKi, EK0, wL, wM, X, H, HT, HR, gi, wgh, wgm, mres, ares, wblk, wkey, Xn⟩,
    ⟨hY, hEKi, hEK0, hX, hH, hHT, hHR, hgi, hmres, hares, by simpa using h16⟩, rfl⟩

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

theorem CV.of_ctx {pl : Placement} {kp : BitVec 64} {cb : List (BitVec 8)} (h : CtxOk pl kp cb) :
    ∃ v : CV, v.Ok pl kp ∧ cb = v.list := by
  obtain ⟨v, hv, rfl⟩ := CV.split cb h.1
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := h
  rw [CV.at360 hv] at h1
  rw [CV.at368 hv] at h2
  rw [CV.at384 hv] at h3
  rw [CV.at392 hv] at h4
  rw [CV.at376 hv] at h5
  rw [CV.at380 hv] at h6
  exact ⟨v, ⟨hv, BitVec.eq_of_toNat_eq h1, BitVec.eq_of_toNat_eq h2, BitVec.eq_of_toNat_eq h3,
    BitVec.eq_of_toNat_eq h4, h5, h6⟩, rfl⟩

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

/-- Equal public bytes: equal public fields. -/
theorem CV.pub_inj {v w : CV} (h : v.WF) (k : w.WF)
    (e : ctxPubBytes v.list = ctxPubBytes w.list) :
    v.L = w.L ∧ v.M = w.M ∧ v.gh = w.gh ∧ v.gm = w.gm ∧ v.mres = w.mres ∧ v.ares = w.ares ∧
      v.blk = w.blk ∧ v.key = w.key := by
  rw [CV.pub_eq h, CV.pub_eq k] at e
  have inj : ∀ x y : BitVec 64, unpack64 x = unpack64 y → x = y := fun x y h => by
    have := congrArg (fun l => uAt 8 l 0) h
    simp only [uAt_unpack] at this
    exact BitVec.eq_of_toNat_eq this
  obtain ⟨a, e⟩ := List.append_inj e (by simp only [List.length_append, unpack64_length])
  obtain ⟨a1, a2⟩ := List.append_inj a (by simp only [unpack64_length])
  obtain ⟨b1, e⟩ := List.append_inj e (by simp only [unpack64_length])
  obtain ⟨b2, e⟩ := List.append_inj e (by simp only [unpack64_length])
  obtain ⟨b3, e⟩ := List.append_inj e (by rw [h.mres, k.mres])
  obtain ⟨b4, e⟩ := List.append_inj e (by rw [h.ares, k.ares])
  obtain ⟨b5, b6⟩ := List.append_inj e (by simp only [unpack64_length])
  exact ⟨inj _ _ a1, inj _ _ a2, inj _ _ b1, inj _ _ b2, b3, b4, inj _ _ b5, inj _ _ b6⟩

theorem CV.pub_of {v w : CV} (h : v.WF) (k : w.WF) (e : v.L = w.L ∧ v.M = w.M ∧ v.gh = w.gh ∧
    v.gm = w.gm ∧ v.mres = w.mres ∧ v.ares = w.ares ∧ v.blk = w.blk ∧ v.key = w.key) :
    ctxPubBytes v.list = ctxPubBytes w.list := by
  rw [CV.pub_eq h, CV.pub_eq k]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

end AesGcmCtGcm.A
end

section
/-! `CRYPTO_gcm128_setiv`: text offsets `0xe6e8`–`0xe888`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_CRYPTO_gcm128_setiv : List (BitVec 32) := [0xd503233f#32, 0x4f00041f#32, 0xa9bb7bfd#32, 0x910003fd#32, 0xa90153f3#32, 0xaa0103f4#32,
  0xa9046bf9#32, 0xaa0003fa#32, 0x3d800c1f#32, 0xf900bc1f#32, 0xf100305f#32, 0x54000a40#32,
  0xa9025bf5#32, 0x91010013#32, 0xaa0203f5#32, 0xa90363f7#32, 0x3d80101f#32, 0xf1003c5f#32,
  0x54000a49#32, 0xd1004058#32, 0xaa0103f9#32, 0x927cef16#32, 0x91018017#32, 0x910042d6#32,
  0x8b160036#32, 0xd2800003#32, 0x38636a64#32, 0x38636b25#32, 0x4a050084#32, 0x38236a64#32,
  0x91000463#32, 0xf100407f#32, 0x54ffff41#32, 0xf940bb42#32, 0x91004339#32, 0xaa1703e1#32,
  0xaa1303e0#32, 0xd63f0040#32, 0xeb1902df#32, 0x54fffe41#32, 0x927cef18#32, 0x91004294#32,
  0x8b140314#32, 0x92400ea3#32, 0xb40001a3#32, 0xd2800000#32, 0x38606a61#32, 0x38606a82#32,
  0x4a020021#32, 0x38206a61#32, 0x91000400#32, 0xeb03001f#32, 0x54ffff41#32, 0xf940bb42#32,
  0xaa1703e1#32, 0xaa1303e0#32, 0xd63f0040#32, 0xf9402741#32, 0xd37df2a0#32, 0xf940bb42#32,
  0xdac00c00#32, 0xca000020#32, 0xf9002740#32, 0xaa1703e1#32, 0xaa1303e0#32, 0xd63f0040#32,
  0x3dc0135f#32, 0xb9404f40#32, 0x5ac00800#32, 0x3d80035f#32, 0x11000413#32, 0xa9425bf5#32,
  0xa94363f7#32, 0xa9047f5f#32, 0x91008341#32, 0xa9580b43#32, 0xaa1a03e0#32, 0xd63f0060#32,
  0x5ac00a60#32, 0xb9000f40#32, 0xa94153f3#32, 0xa9446bf9#32, 0xa8c57bfd#32, 0xd50323bf#32,
  0xd2800000#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32,
  0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xf9400282#32, 0x52a02001#32, 0xb9400a80#32,
  0x52800053#32, 0xf9000342#32, 0x29010740#32, 0x17ffffe6#32, 0xaa0203e3#32, 0x91018017#32,
  0xb4fffa63#32, 0x17ffffc6#32]

theorem s_CRYPTO_gcm128_setiv : Slice 0xe6e8 w_CRYPTO_gcm128_setiv := by unfold Slice w_CRYPTO_gcm128_setiv; decide +kernel

end AesGcmCtFw
end

section
/-! # `CRYPTO_gcm128_setiv`: the memory of one run -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Setiv

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Further instructions (ported from mission B) -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_movi0 :
    execInstWithSvc svc (.simdImmShift true false 0x0#4 0x0#3 0x00#5 0x00#5 0x1f#5)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v 31#5 0#128) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

theorem ex_eor64 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ^^^ r k)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]

theorem ex_movz32_hw (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (hw : Nat) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm hw) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((imm.zeroExtend 64 <<< hw).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_ubfm_lsl3 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n <<< 3)) sp ps m v := by
  rw [ex_bitfield _ _ _ hd hn]
  have key : (r n &&& 2305843009213693951#64) <<< 3 = r n <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    interval_cases i <;> simp
  have : evalBitfield .W64 .UBFM (r d) (r n) 61 60 = r n <<< 3 := by
    simp [evalBitfield, key]
  rw [this]

theorem ex_rev (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W64 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (Arm64.rev64 (r n))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_rev_w (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((rev32_64 (((r n).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, hn]

theorem ex_stpw (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 4 = true)
    (hw2 : m.canWrite (r n + off + 4#64) 4 = true) :
    execInstWithSvc svc (.stp .W32 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write32 (r n + off) ((r a).truncate 32)).write32 (r n + off + 4#64)
          ((r b).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp_xzr (n : BitVec 5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## The data of the runs -/

/-- The data both runs share. -/
structure G where
  pl : Placement
  ex : String → Option (State → State)
  stop1 : State → Prop
  stop2 : State → Prop
  c : BitVec 64
  p : BitVec 64
  sp : BitVec 64
  n : Nat
  kp : BitVec 64
  roK : Bool
  ro : Bool

/-- The data of one run. -/
structure Q where
  c0 : State
  v : CV
  a : List (BitVec 8)
  ks : List (BitVec 8)
  F : SepProp

abbrev G.T (g : G) : BitVec 64 := g.sp - 80#64
abbrev Q.r0 (q : Q) : BitVec 5 → BitVec 64 := q.c0.regs.regs

/-- The four slots of `x21`–`x24`, saved only on the long paths. -/
structure Sv where
  s2 : BitVec 64
  s3 : BitVec 64
  s4 : BitVec 64
  s5 : BitVec 64

def Slots (g : G) (q : Q) (s : Sv) : SepProp :=
  (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
  ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ s.s2) ∗ ((g.T + 40#64) ↦₆₄ s.s3) ∗
  ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
  ((g.T + 72#64) ↦₆₄ q.r0 26#5)

def Rest (g : G) (q : Q) (s : Sv) : SepProp :=
  Slots g q s ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗ bytesIn g.roK g.kp q.ks ∗ q.F

/-- Everything the call owns, with the context fields `w`. -/
def Mem (g : G) (q : Q) (m : Memory) (w : CV) (s : Sv) : Prop :=
  m ⊨ w.mem g.c ∗ Rest g q s

/-- The context fields the function writes may differ from those at entry; the others do not, and
the lengths are kept. -/
structure Wv (q : Q) (w : CV) : Prop where
  wf : w.WF
  H : w.H = q.v.H
  HT : w.HT = q.v.HT
  gh : w.gh = q.v.gh
  gm : w.gm = q.v.gm
  blk : w.blk = q.v.blk
  key : w.key = q.v.key

/-- The lengths and residues are zero. -/
structure Z (w : CV) : Prop where
  L : w.L = 0#64
  M : w.M = 0#64
  mres : w.mres = [0, 0, 0, 0]
  ares : w.ares = [0, 0, 0, 0]

structure HQ (g : G) (q : Q) : Prop where
  ok : q.v.Ok g.pl g.kp
  len : q.a.length = g.n
  ks : KsOk q.ks
  sp : q.c0.sp = g.sp
  x0 : q.c0.regs.regs 0#5 = g.c
  x1 : q.c0.regs.regs 1#5 = g.p
  x2 : q.c0.regs.regs 2#5 = BitVec.ofNat 64 g.n

def Fin (g : G) (q1 q2 : Q) : Prop :=
  ∀ (f1 f2 : State) (cb1 cb2 : List (BitVec 8)),
    Ret g.pl g.ex q1.c0 f1 → Ret g.pl g.ex q2.c0 f2 →
    CtxOk g.pl g.kp cb1 → CtxOk g.pl g.kp cb2 → ctxPubBytes cb1 = ctxPubBytes cb2 →
    Returns g.pl (gcmCtx g.pl g.c (g.kp, cb1, g.roK, q1.ks) ∗ bytesIn g.ro g.p q1.a ∗
      stackFrame q1.c0 80) q1.F f1 →
    Returns g.pl (gcmCtx g.pl g.c (g.kp, cb2, g.roK, q2.ks) ∗ bytesIn g.ro g.p q2.a ∗
      stackFrame q2.c0 80) q2.F f2 →
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2 f1 f2

structure Hyp (g : G) (q1 q2 : Q) : Prop where
  env : EnvOk g.pl g.ex
  stop : StopCompat g.stop1 g.stop2
  h1 : HQ g q1
  h2 : HQ g q2
  nlt : g.n < 2 ^ 64
  al : g.sp &&& 0b1111#64 = 0#64
  rounds : roundsOf q1.ks = roundsOf q2.ks
  fin : Fin g q1 q2

theorem Hyp.Tal {g : G} {q1 q2 : Q} (h : Hyp g q1 q2) : g.T &&& 0b1111#64 = 0#64 :=
  al16_sub _ 80 (by decide) (by decide) h.al

/-- The registers kept through the body. -/
structure Regs (g : G) (q : Q) (r : BitVec 5 → BitVec 64) : Prop where
  r26 : r 26#5 = g.c
  hi : ∀ j : BitVec 5, 27 ≤ j.toNat → j.toNat < 29 → r j = q.r0 j

theorem Regs.upd {g : G} {q : Q} {r : BitVec 5 → BitVec 64} (h : Regs g q r) (j : BitVec 5)
    (y : BitVec 64) (hj : j.toNat < 26 ∨ j = 29#5 ∨ j = 30#5) :
    Regs g q (AesGcmCtFw.upd r j y) := by
  have ne : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → k ≠ j := by
    intro k a b e
    subst e
    rcases hj with h | h | h
    · omega
    all_goals subst h; simp at b
  refine ⟨?_, fun k a b => ?_⟩
  · rw [upd_ne _ _ (ne _ (by decide) (by decide))]; exact h.r26
  · rw [upd_ne _ _ (ne _ (by omega) b)]; exact h.hi k a b

theorem Regs.kept {g : G} {q : Q} {r f : BitVec 5 → BitVec 64} (h : Regs g q r)
    (k : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f j = r j) : Regs g q f := by
  refine ⟨?_, fun j a b => ?_⟩
  · rw [k _ (by decide) (by decide)]; exact h.r26
  · rw [k j (by omega) (by omega)]; exact h.hi j a b

/-- One instruction of the function, in both runs. -/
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
    (hd : (w_CRYPTO_gcm128_setiv[(off - 0xe6e8) / 4]?).bind decode = some ins := by rfl)
    (hoff : 0xe6e8 ≤ off ∧ (off - 0xe6e8) % 4 = 0 ∧ off % 4 = 0 ∧ off + 4 ≤ 67272 := by decide)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none := by decide +kernel) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  obtain ⟨w, hw, hd⟩ := Option.bind_eq_some_iff.mp hd
  exact st H.stop s_CRYPTO_gcm128_setiv off hw hoff hr hd (placeable H.env) h1 h2 hC1 hC2 e1 e2
    hl h

/-! ## Memory accesses -/

section mem
variable {g : G} {q : Q} {m : Memory} {w : CV} {s : Sv}

/-- The context without the field at offset `k`. -/
def noY (g : G) (w : CV) : SepProp :=
  ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
  ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
  ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
  ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
  ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
  ((g.c + 400#64) ↦ₛ w.Xn)

def noX (g : G) (w : CV) : SepProp :=
  (g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗
  ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗
  ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
  ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗
  ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
  ((g.c + 400#64) ↦ₛ w.Xn)

theorem split_Y : Mem g q m w s ↔ m ⊨ (g.c ↦ₛ w.Y) ∗ (noY g w ∗ Rest g q s) := by
  have e : (w.mem g.c ∗ Rest g q s) = ((g.c ↦ₛ w.Y) ∗ (noY g w ∗ Rest g q s)) := by
    unfold CV.mem noY; simp only [sepConj_assoc]
  unfold Mem; rw [e]

theorem split_X : Mem g q m w s ↔ m ⊨ ((g.c + 64#64) ↦ₛ w.X) ∗ (noX g w ∗ Rest g q s) := by
  have e : (w.mem g.c ∗ Rest g q s) = (((g.c + 64#64) ↦ₛ w.X) ∗ (noX g w ∗ Rest g q s)) := by
    unfold CV.mem noX; simp only [sepConj_assoc]; ac_rfl
  unfold Mem; rw [e]

/-- A 64-bit cell of the memory. -/
theorem cell (h : Mem g q m w s) (a v : BitVec 64) (R : SepProp)
    (e : (w.mem g.c ∗ Rest g q s) = ((a ↦₆₄ v) ∗ R)) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true :=
  cell_read h e

theorem rd_gm (h : Mem g q m w s) :
    m.read64 (g.c + 368#64) = w.gm ∧ m.canRead (g.c + 368#64) 8 = true := by
  have := cell h (g.c + 368#64) w.gm ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
    ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
    ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
    ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
    ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
    ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Rest g q s)
    (by unfold CV.mem; simp only [sepConj_assoc]; ac_rfl)
  exact ⟨this.1, this.2.1⟩

theorem rd_blk (h : Mem g q m w s) :
    (m.read64 (g.c + 384#64) = w.blk ∧ m.canRead (g.c + 384#64) 8 = true) ∧
    (m.read64 (g.c + 392#64) = w.key ∧ m.canRead (g.c + 392#64) 8 = true) := by
  have a := cell h (g.c + 384#64) w.blk ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
    ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
    ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
    ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
    ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
    ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Rest g q s)
    (by unfold CV.mem; simp only [sepConj_assoc]; ac_rfl)
  have b := cell h (g.c + 392#64) w.key ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
    ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
    ((g.c + 64#64) ↦ₛ w.X) ∗ ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗
    ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗
    ((g.c + 368#64) ↦₆₄ w.gm) ∗ ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
    ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 400#64) ↦ₛ w.Xn) ∗ Rest g q s)
    (by unfold CV.mem; simp only [sepConj_assoc]; ac_rfl)
  exact ⟨⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩⟩

/-- `str q, [ctx, #0x30]`: both lengths. -/
theorem wr_len (h : Mem g q m w s) (x : BitVec 128) :
    m.canWrite (g.c + 48#64) 16 = true ∧
    Mem g q (m.write128 (g.c + 48#64) x)
      { w with L := x.extractLsb' 0 64, M := x.extractLsb' 64 64 } s := by
  have e : ∀ L M : BitVec 64, ({ w with L := L, M := M }.mem g.c ∗ Rest g q s) =
      (((g.c + 48#64) ↦ₛ (unpack64 L ++ unpack64 M)) ∗ (((g.c ↦ₛ w.Y) ∗
      ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
      ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗
      ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
      ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗ ((g.c + 384#64) ↦₆₄ w.blk) ∗
      ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn)) ∗ Rest g q s)) := by
    intro L M
    rw [pointsToBytes_append, unpack64_length, show g.c + 48#64 + BitVec.ofNat 64 8 = g.c + 56#64
      by rw [BitVec.add_assoc]; rfl, ← pointsTo64_eq_bytes, ← pointsTo64_eq_bytes]
    unfold CV.mem; simp only [sepConj_assoc]; ac_rfl
  unfold Mem at h ⊢
  have h' : m ⊨ ({ w with L := w.L, M := w.M }.mem g.c ∗ Rest g q s) := h
  rw [e] at h'
  have z : g.c + 48#64 + BitVec.ofNat 64 0 = g.c + 48#64 := BitVec.add_zero _
  have W := sat_write128 h' 0 (by simp) x
  rw [z] at W
  refine ⟨W.1, ?_⟩
  rw [e]
  have es : splice (unpack64 w.L ++ unpack64 w.M) 0 (leBytes 16 x) =
      unpack64 (x.extractLsb' 0 64) ++ unpack64 (x.extractLsb' 64 64) := by
    unfold splice
    rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by simp [leBytes_length]),
      List.append_nil, leBytes16_split, unpack64_eq_leBytes, unpack64_eq_leBytes]
  rw [es] at W
  exact W.2

/-- `str xzr, [ctx, #0x178]`: both residues. -/
theorem wr_res (h : Mem g q m w s) (hm : w.mres.length = 4) (ha : w.ares.length = 4) :
    m.canWrite (g.c + 376#64) 8 = true ∧
    Mem g q (m.write64 (g.c + 376#64) 0#64)
      { w with mres := [0, 0, 0, 0], ares := [0, 0, 0, 0] } s := by
  have e : ∀ x y : List (BitVec 8), x.length = 4 →
      ({ w with mres := x, ares := y }.mem g.c ∗ Rest g q s) =
      (((g.c + 376#64) ↦ₛ (x ++ y)) ∗ (((g.c ↦ₛ w.Y) ∗
      ((g.c + 16#64) ↦ₛ w.EKi) ∗ ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗
      ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
      ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗
      ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
      ((g.c + 384#64) ↦₆₄ w.blk) ∗
      ((g.c + 392#64) ↦₆₄ w.key) ∗ ((g.c + 400#64) ↦ₛ w.Xn)) ∗ Rest g q s)) := by
    intro x y hx
    rw [pointsToBytes_append, hx, show g.c + 376#64 + BitVec.ofNat 64 4 = g.c + 380#64
      by rw [BitVec.add_assoc]; rfl]
    unfold CV.mem; simp only [sepConj_assoc]; ac_rfl
  unfold Mem at h ⊢
  have h' : m ⊨ ({ w with mres := w.mres, ares := w.ares }.mem g.c ∗ Rest g q s) := h
  rw [e _ _ hm] at h'
  have z : g.c + 376#64 + BitVec.ofNat 64 0 = g.c + 376#64 := BitVec.add_zero _
  have W := sat_write64' h' 0 (by simp [hm, ha]) 0#64
  rw [z] at W
  refine ⟨W.1, ?_⟩
  rw [e _ _ rfl]
  have es : splice (w.mres ++ w.ares) 0 (unpack64 0#64) =
      ([0, 0, 0, 0] : List (BitVec 8)) ++ [0, 0, 0, 0] := by
    unfold splice
    rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by simp [hm, ha]),
      List.append_nil]
    decide
  rw [es] at W
  exact W.2

/-- A store of 16 bytes into `Xi`. -/
theorem wr_Xq (h : Mem g q m w s) (hx : w.X.length = 16) (x : BitVec 128) :
    m.canWrite (g.c + 64#64) 16 = true ∧
    Mem g q (m.write128 (g.c + 64#64) x) { w with X := leBytes 16 x } s := by
  have h' := split_X.mp h
  have z : g.c + 64#64 + BitVec.ofNat 64 0 = g.c + 64#64 := BitVec.add_zero _
  have W := sat_write128 h' 0 (by omega) x
  rw [z] at W
  refine ⟨W.1, split_X.mpr ?_⟩
  have es : splice w.X 0 (leBytes 16 x) = leBytes 16 x := by
    unfold splice
    rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by simp [leBytes_length, hx]),
      List.append_nil]
  rw [es] at W
  exact W.2

/-- A store of 16 bytes into `Yi`. -/
theorem wr_Yq (h : Mem g q m w s) (hx : w.Y.length = 16) (x : BitVec 128) :
    m.canWrite g.c 16 = true ∧ Mem g q (m.write128 g.c x) { w with Y := leBytes 16 x } s := by
  have h' := split_Y.mp h
  have z : g.c + BitVec.ofNat 64 0 = g.c := BitVec.add_zero _
  have W := sat_write128 h' 0 (by omega) x
  rw [z] at W
  refine ⟨W.1, split_Y.mpr ?_⟩
  have es : splice w.Y 0 (leBytes 16 x) = leBytes 16 x := by
    unfold splice
    rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by simp [leBytes_length, hx]),
      List.append_nil]
  rw [es] at W
  exact W.2

/-- A 64-bit store into `Yi` at offset 0. -/
theorem wr_Y8 (h : Mem g q m w s) (hx : w.Y.length = 16) (x : BitVec 64) :
    m.canWrite g.c 8 = true ∧ ∃ y : List (BitVec 8), y.length = 16 ∧
      Mem g q (m.write64 g.c x) { w with Y := y } s := by
  have h' := split_Y.mp h
  have z : g.c + BitVec.ofNat 64 0 = g.c := BitVec.add_zero _
  have W := sat_write64' h' 0 (by omega) x
  rw [z] at W
  exact ⟨W.1, splice w.Y 0 (unpack64 x),
    (splice_length _ _ _ (by simp [hx])).trans hx, split_Y.mpr W.2⟩

/-- A 32-bit store into `Yi`. -/
theorem wr_Y4 (h : Mem g q m w s) (hx : w.Y.length = 16) (off : Nat) (ho : off + 4 ≤ 16)
    (x : BitVec 32) :
    m.canWrite (g.c + BitVec.ofNat 64 off) 4 = true ∧ ∃ y : List (BitVec 8), y.length = 16 ∧
      Mem g q (m.write32 (g.c + BitVec.ofNat 64 off) x) { w with Y := y } s := by
  have h' := split_Y.mp h
  have W := sat_write32 h' off (by omega) x
  exact ⟨W.1, splice w.Y off (leBytes 4 x),
    (splice_length _ _ _ (by rw [leBytes_length]; omega)).trans hx, split_Y.mpr W.2⟩

/-- A byte of `Xi`. -/
theorem xi_byte (h : Mem g q m w s) (j : Nat) (hj : j < w.X.length) :
    m.canRead (g.c + 64#64 + BitVec.ofNat 64 j) 1 = true ∧
    m.canWrite (g.c + 64#64 + BitVec.ofNat 64 j) 1 = true ∧
    ∀ b : BitVec 8, Mem g q (m.write8 (g.c + 64#64 + BitVec.ofNat 64 j) b)
      { w with X := w.X.set j b } s := by
  have a := split_X.mp h
  have rd := readable_of_rw a
  refine ⟨canRead_slice rd j 1 (by omega), (sat_write8 a j hj 0).1, fun b => split_X.mpr ?_⟩
  exact (sat_write8 a j hj b).2

/-- The high half of `Xi` and its last word. -/
theorem xi_hi (h : Mem g q m w s) (hx : w.X.length = 16) :
    m.canRead (g.c + 72#64) 8 = true ∧ m.canWrite (g.c + 72#64) 8 = true ∧
    m.canRead (g.c + 76#64) 4 = true ∧ m.canRead (g.c + 64#64) 16 = true ∧
    ∀ x : BitVec 64, ∃ y : List (BitVec 8), y.length = 16 ∧
      Mem g q (m.write64 (g.c + 72#64) x) { w with X := y } s := by
  have a := split_X.mp h
  have rd := readable_of_rw a
  have e8 : g.c + 64#64 + BitVec.ofNat 64 8 = g.c + 72#64 := by rw [BitVec.add_assoc]; rfl
  have e12 : g.c + 64#64 + BitVec.ofNat 64 12 = g.c + 76#64 := by rw [BitVec.add_assoc]; rfl
  have z : g.c + 64#64 + BitVec.ofNat 64 0 = g.c + 64#64 := BitVec.add_zero _
  have c8 := canRead_slice rd 8 8 (by omega)
  have c12 := canRead_slice rd 12 4 (by omega)
  have c16 := canRead_slice rd 0 16 (by omega)
  rw [e8] at c8
  rw [e12] at c12
  rw [z] at c16
  have w0 := (sat_write64' a 8 (by omega) 0#64).1
  rw [e8] at w0
  refine ⟨c8, w0, c12, c16, fun x => ?_⟩
  have W := (sat_write64' a 8 (by omega) x).2
  rw [e8] at W
  exact ⟨splice w.X 8 (unpack64 x), (splice_length _ _ _ (by simp [hx])).trans hx,
    split_X.mpr W⟩

/-- A byte of the input, and wider reads of it. -/
theorem in_rd (h : Mem g q m w s) (j k : Nat) (hj : j + k ≤ q.a.length) :
    m.canRead (g.p + BitVec.ofNat 64 j) k = true := by
  unfold Mem Rest at h
  have a : m ⊨ bytesIn g.ro g.p q.a ∗ (w.mem g.c ∗ Slots g q s ∗ lib.dataInit g.pl ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) := Satisfies.of_eq h (by ac_rfl)
  exact canRead_slice (readable_of_bytesIn a) j k hj

/-- The saved registers. -/
theorem rd_slots (h : Mem g q m w s) :
    (m.read64 g.T = q.r0 29#5 ∧ m.canRead g.T 8 = true) ∧
    (m.read64 (g.T + 8#64) = q.r0 30#5 ∧ m.canRead (g.T + 8#64) 8 = true) ∧
    (m.read64 (g.T + 16#64) = q.r0 19#5 ∧ m.canRead (g.T + 16#64) 8 = true) ∧
    (m.read64 (g.T + 24#64) = q.r0 20#5 ∧ m.canRead (g.T + 24#64) 8 = true) ∧
    (m.read64 (g.T + 32#64) = s.s2 ∧ m.canRead (g.T + 32#64) 8 = true) ∧
    (m.read64 (g.T + 40#64) = s.s3 ∧ m.canRead (g.T + 40#64) 8 = true) ∧
    (m.read64 (g.T + 48#64) = s.s4 ∧ m.canRead (g.T + 48#64) 8 = true) ∧
    (m.read64 (g.T + 56#64) = s.s5 ∧ m.canRead (g.T + 56#64) 8 = true) ∧
    (m.read64 (g.T + 64#64) = q.r0 25#5 ∧ m.canRead (g.T + 64#64) 8 = true) ∧
    (m.read64 (g.T + 72#64) = q.r0 26#5 ∧ m.canRead (g.T + 72#64) 8 = true) := by
  unfold Mem Rest Slots at h
  simp only [sepConj_assoc] at h
  generalize hQ : w.mem g.c = C at h
  have r : ∀ (a v : BitVec 64) (R : SepProp), m ⊨ (a ↦₆₄ v) ∗ R →
      m.read64 a = v ∧ m.canRead a 8 = true := fun a v R h => ⟨(sat64_read h).1, (sat64_read h).2.1⟩
  generalize lib.dataInit g.pl = D, bytesIn g.ro g.p q.a = I, bytesIn g.roK g.kp q.ks = K,
    q.F = F at h
  refine ⟨r _ _ (C ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ s.s2) ∗ ((g.T + 40#64) ↦₆₄ s.s3) ∗
      ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ s.s2) ∗ ((g.T + 40#64) ↦₆₄ s.s3) ∗
      ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ s.s2) ∗ ((g.T + 40#64) ↦₆₄ s.s3) ∗
      ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 32#64) ↦₆₄ s.s2) ∗ ((g.T + 40#64) ↦₆₄ s.s3) ∗
      ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 40#64) ↦₆₄ s.s3) ∗
      ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ s.s2) ∗
      ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ s.s2) ∗ ((g.T + 40#64) ↦₆₄ s.s3) ∗
      ((g.T + 56#64) ↦₆₄ s.s5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ s.s2) ∗ ((g.T + 40#64) ↦₆₄ s.s3) ∗
      ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ s.s2) ∗ ((g.T + 40#64) ↦₆₄ s.s3) ∗
      ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗
      ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ (C ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ s.s2) ∗ ((g.T + 40#64) ↦₆₄ s.s3) ∗
      ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗
      ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗ D ∗ I ∗ K ∗ F) (Satisfies.of_eq h (by ac_rfl))⟩

end mem

end AesGcmCtGcm.Setiv
end

section
/-! # `CRYPTO_gcm128_setiv`: the calls and the common end -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Setiv

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable {g : G} {q1 q2 : Q}

theorem br_to (b off : BitVec 64) (k t : Nat) (h : BitVec.ofNat 64 k + off = BitVec.ofNat 64 t) :
    b + BitVec.ofNat 64 k + off = b + BitVec.ofNat 64 t := by
  rw [BitVec.add_assoc, h]

/-- At `gcm_gmult_v8` with the return address at text offset `ret`. -/
theorem gmult_at (H : Hyp g q1 q2) (ret : Nat) (w1 w2 : CV) (s1 s2 : Sv)
    (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1 s1) (M2 : Mem g q2 m2 w2 s2)
    (a01 : r1 0#5 = g.c + 64#64) (a02 : r2 0#5 = g.c + 64#64)
    (a11 : r1 1#5 = g.c + 96#64) (a12 : r2 1#5 = g.c + 96#64)
    (l1 : r1 30#5 = g.pl.base + BitVec.ofNat 64 ret)
    (l2 : r2 30#5 = g.pl.base + BitVec.ofNat 64 ret)
    (cont : ∀ (f1 f2 : State) (y1 y2 : List (BitVec 8)), y1.length = 16 → y2.length = 16 →
      f1.status = .Running → f2.status = .Running → (P g.pl g.ex).CodeLoaded f1.mem →
      (P g.pl g.ex).CodeLoaded f2.mem → Mem g q1 f1.mem { w1 with X := y1 } s1 →
      Mem g q2 f2.mem { w2 with X := y2 } s2 →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f1.regs.regs j = r1 j) →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f2.regs.regs j = r2 j) →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS f1 (g.pl.base + BitVec.ofNat 64 ret) f1.regs.regs g.T f1.pstate f1.mem
          f1.vregs.regs)
        (mkS f2 (g.pl.base + BitVec.ofNat 64 ret) f2.regs.regs g.T f2.pstate f2.mem
          f2.vregs.regs)) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (lib.fnAddr g.pl "gcm_gmult_v8") r1 g.T ps1 m1 v1)
      (mkS sb2 (lib.fnAddr g.pl "gcm_gmult_v8") r2 g.T ps2 m2 v2) := by
  have hf := ctPublicCallOk_gcm_gmult_v8.2.2 g.pl g.ex H.env
  have split : ∀ (q : Q) (m : Memory) (w : CV) (s : Sv) (x : List (BitVec 8)),
      Mem g q m { w with X := x } s ↔ m ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ w.HT)) ∗
        lib.dataInit g.pl ∗ ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
        ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q s ∗ bytesIn g.ro g.p q.a ∗
        bytesIn g.roK g.kp q.ks ∗ q.F) := by
    intro q m w s x
    have e : ({ w with X := x }.mem g.c ∗ Rest g q s) =
        ((((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ w.HT)) ∗
        lib.dataInit g.pl ∗ ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
        ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q s ∗ bytesIn g.ro g.p q.a ∗
        bytesIn g.roK g.kp q.ks ∗ q.F)) := by
      unfold CV.mem Rest; simp only [sepConj_assoc]; ac_rfl
    unfold Mem; rw [e]
  have pre : ∀ (q : Q) (x ht : List (BitVec 8)) (c : State) (R : SepProp), x.length = 16 →
      ht.length = 192 → c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.c + 96#64 →
      (c.mem ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ ht)) ∗ R) →
      c.mem ⊨ gmultPre g.pl (false, x, ht) c ∗ R := by
    intro q x ht c R hx hh h0 h1 h
    simp only [gmultPre, h0, h1, bytesIn_false, sepConj_assoc]
    rw [sat_pure_sep]
    exact ⟨⟨hx, hh⟩, Satisfies.of_eq h (by simp only [sepConj_assoc])⟩
  have s1' := (split q1 m1 w1 s1 w1.X).mp M1
  have s2' := (split q2 m2 w2 s2 w2.X).mp M2
  refine hf g.stop1 g.stop2 H.stop _ _ (false, w1.X, w1.HT) (false, w2.X, w2.HT) _ _
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, H.Tal, by simp [mkS, l1, l2]⟩ ?_ rfl
    (pre q1 _ _ _ _ W1.wf.X W1.wf.HT (by simp [mkS_readGpr, a01])
      (by simp [mkS_readGpr, a11]) s1')
    (pre q2 _ _ _ _ W2.wf.X W2.wf.HT (by simp [mkS_readGpr, a02])
      (by simp [mkS_readGpr, a12]) s2') ?_
  · intro j hj
    have : j = 0#5 ∨ j = 1#5 := by
      have : j.toNat = 0 ∨ j.toNat = 1 := by omega
      rcases this with h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (BitVec.eq_of_toNat_eq h)
    rcases this with rfl | rfl <;> simp [mkS, a01, a02, a11, a12]
  intro f1 f2 R1 R2 hpost
  simp only [gmultPost] at hpost
  obtain ⟨⟨y1, ly1, P1⟩, ⟨y2, ly2, P2⟩⟩ := hpost
  have back : ∀ (q : Q) (y : List (BitVec 8)) (w : CV) (s : Sv) (c f : State),
      c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.c + 96#64 →
      Returns g.pl ((c.readReg64 .x0 ↦ₛ y) ∗ bytesIn false (c.readReg64 .x1) w.HT)
        ((g.c ↦ₛ w.Y) ∗ ((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 32#64) ↦ₛ w.EK0) ∗ ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗ ((g.c + 352#64) ↦ₛ w.gi) ∗
        ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
        ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q s ∗ bytesIn g.ro g.p q.a ∗
        bytesIn g.roK g.kp q.ks ∗ q.F) f →
      Mem g q f.mem { w with X := y } s := by
    intro q y w s c f h0 h1 h
    rw [split]
    unfold Returns at h
    rwa [h0, h1, bytesIn_false] at h
  have B1 := back q1 y1 w1 s1 _ f1 (by simp [mkS_readGpr, a01]) (by simp [mkS_readGpr, a11]) P1
  have B2 := back q2 y2 w2 s2 _ f2 (by simp [mkS_readGpr, a02]) (by simp [mkS_readGpr, a12]) P2
  have p1 : f1.pc = g.pl.base + BitVec.ofNat 64 ret := by rw [R1.pc]; simp [mkS, l1]
  have p2 : f2.pc = g.pl.base + BitVec.ofNat 64 ret := by rw [R2.pc]; simp [mkS, l2]
  have t1 : f1.sp = g.T := R1.sp
  have t2 : f2.sp = g.T := R2.sp
  have K := cont f1 f2 y1 y2 ly1 ly2 R1.run R2.run R1.code R2.code B1 B2
    (fun j a b => R1.kept j a b) (fun j a b => R2.kept j a b)
  exact oe_congr (by rw [← p1, ← t1]; exact (mkS_self f1).symm)
    (by rw [← p2, ← t2]; exact (mkS_self f2).symm) K

theorem frame80 (sp : BitVec 64) :
    stackFrameAt sp 80 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64,
      ∃∗ v3 : BitVec 64, ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64,
      ∃∗ v7 : BitVec 64, ∃∗ v8 : BitVec 64, ∃∗ v9 : BitVec 64,
      ((sp - 80#64) ↦₆₄ v0) ∗ ((sp - 72#64) ↦₆₄ v1) ∗ ((sp - 64#64) ↦₆₄ v2) ∗
      ((sp - 56#64) ↦₆₄ v3) ∗ ((sp - 48#64) ↦₆₄ v4) ∗ ((sp - 40#64) ↦₆₄ v5) ∗
      ((sp - 32#64) ↦₆₄ v6) ∗ ((sp - 24#64) ↦₆₄ v7) ∗ ((sp - 16#64) ↦₆₄ v8) ∗
      ((sp - 8#64) ↦₆₄ v9) := rfl

theorem sub_add_off (x a b c : BitVec 64) (h : c + b = a) : x - a + b = x - c := by
  subst h; bv_omega

/-- A change of the block `Yi` and the tag mask `EK0` keeps the invariants. -/
theorem Wv.set {q : Q} {w : CV} (W : Wv q w) (Y E X : List (BitVec 8)) (hY : Y.length = 16)
    (hE : E.length = 16) (hX : X.length = 16) :
    Wv q { w with Y := Y, EK0 := E, X := X } :=
  ⟨⟨hY, W.wf.EKi, hE, hX, W.wf.H, W.wf.HT, W.wf.HR, W.wf.gi, W.wf.mres, W.wf.ares, W.wf.Xn⟩,
    W.H, W.HT, W.gh, W.gm, W.blk, W.key⟩

theorem Wv.setX {q : Q} {w : CV} (W : Wv q w) (X : List (BitVec 8)) (hX : X.length = 16) :
    Wv q { w with X := X } := W.set w.Y w.EK0 X W.wf.Y W.wf.EK0 hX

theorem Wv.setY {q : Q} {w : CV} (W : Wv q w) (Y : List (BitVec 8)) (hY : Y.length = 16) :
    Wv q { w with Y := Y } := W.set Y w.EK0 w.X hY W.wf.EK0 W.wf.X

theorem Z.set {w : CV} (h : Z w) (Y E X : List (BitVec 8)) :
    Z { w with Y := Y, EK0 := E, X := X } := ⟨h.L, h.M, h.mres, h.ares⟩

/-- Offset `0xe80c`: clear `Xi`, encrypt `Yi` into `EK0`, store the counter and return. -/
theorem fin (H : Hyp g q1 q2) (w1 w2 : CV) (s1 s2 : Sv) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (Z1 : Z w1) (Z2 : Z w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1 s1) (M2 : Mem g q2 m2 w2 s2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (k1 : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → r1 j = q1.r0 j)
    (k2 : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → r2 j = q2.r0 j) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe80c) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe80c) r2 g.T ps2 m2 v2) := by
  have c40 : (0x40#64 : BitVec 64) = 64#64 := rfl
  have e48 : g.c + 64#64 + 8#64 = g.c + 72#64 := by rw [BitVec.add_assoc]; rfl
  -- stp xzr, xzr, [x26, #0x40]
  have zx : ∀ (q : Q) (m : Memory) (w : CV) (s : Sv), Wv q w → Mem g q m w s →
      m.canWrite (g.c + 64#64) 8 = true ∧ m.canWrite (g.c + 72#64) 8 = true ∧
      ∃ y : List (BitVec 8), y.length = 16 ∧
        Mem g q ((m.write64 (g.c + 64#64) 0#64).write64 (g.c + 72#64) 0#64) { w with X := y } s := by
    intro q m w s W M
    have a := split_X.mp M
    have z : g.c + 64#64 + BitVec.ofNat 64 0 = g.c + 64#64 := BitVec.add_zero _
    have e8 : g.c + 64#64 + BitVec.ofNat 64 8 = g.c + 72#64 := by rw [BitVec.add_assoc]; rfl
    have hx := W.wf.X
    have A := sat_write64' a 0 (by omega) 0#64
    have l : (splice w.X 0 (unpack64 0#64)).length = 16 :=
      (splice_length _ _ _ (by simp [hx])).trans hx
    have B := sat_write64' A.2 8 (by omega) 0#64
    have c := (sat_write64' a 8 (by omega) 0#64).1
    rw [z] at A B
    rw [e8] at B c
    refine ⟨A.1, c, _, (splice_length _ _ _ (by rw [unpack64_length]; omega)).trans l,
      split_X.mpr B.2⟩
  obtain ⟨c11, c12, y1, ly1, N1⟩ := zx q1 m1 w1 s1 W1 M1
  obtain ⟨c21, c22, y2, ly2, N2⟩ := zx q2 m2 w2 s2 W2 M2
  refine ga H 0xe80c run1 run2 C1 C2
    (ex_stp_xzr 26#5 (by decide) 0x40#64 (by rw [g1.r26, c40]; exact c11)
      (by rw [g1.r26, c40, e48]; exact c12))
    (ex_stp_xzr 26#5 (by decide) 0x40#64 (by rw [g2.r26, c40]; exact c21)
      (by rw [g2.r26, c40, e48]; exact c22))
    (by simp [leakedValues, evalAddrMode, g1.r26, g2.r26]) fun C1 C2 => ?_
  simp only [pc4, g1.r26, g2.r26, c40, e48, mkS_mem] at C1 C2 ⊢
  generalize (m1.write64 (g.c + 64#64) 0#64).write64 (g.c + 72#64) 0#64 = n1 at N1 C1 ⊢
  generalize (m2.write64 (g.c + 64#64) 0#64).write64 (g.c + 72#64) 0#64 = n2 at N2 C2 ⊢
  replace W1 := W1.setX y1 ly1
  replace W2 := W2.setX y2 ly2
  replace Z1 : Z { w1 with X := y1 } := Z1.set w1.Y w1.EK0 y1
  replace Z2 : Z { w2 with X := y2 } := Z2.set w2.Y w2.EK0 y2
  generalize { w1 with X := y1 } = u1 at N1 W1 Z1
  generalize { w2 with X := y2 } = u2 at N2 W2 Z2
  refine ga H 0xe810 run1 run2 C1 C2
    (ex_add_imm 1#5 26#5 (by decide) (by decide) 0x020#12)
    (ex_add_imm 1#5 26#5 (by decide) (by decide) 0x020#12) rfl fun C1 C2 => ?_
  simp only [pc4, g1.r26, g2.r26, show (0x020#12).zeroExtend 64 = 32#64 from rfl,
    mkS_mem] at C1 C2 ⊢
  have B1 := rd_blk N1
  have B2 := rd_blk N2
  have c180 : (0x180#64 : BitVec 64) = 384#64 := rfl
  have e180 : g.c + 384#64 + 8#64 = g.c + 392#64 := by rw [BitVec.add_assoc]; rfl
  refine ga H 0xe814 run1 run2 C1 C2
    (ex_ldp64_gpr 3#5 2#5 26#5 (by decide) (by decide) (by decide) 0x180#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g1.r26, c180]; exact B1.1.2)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g1.r26, c180, e180]; exact B1.2.2))
    (ex_ldp64_gpr 3#5 2#5 26#5 (by decide) (by decide) (by decide) 0x180#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g2.r26, c180]; exact B2.1.2)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g2.r26, c180, e180]; exact B2.2.2))
    (by simp [leakedValues, evalAddrMode, upd, g1.r26, g2.r26]) fun C1 C2 => ?_
  have k1' : u1.key = g.kp := W1.key.trans H.h1.ok.key
  have k2' : u2.key = g.kp := W2.key.trans H.h2.ok.key
  have b1' : u1.blk = lib.fnAddr g.pl "aes_v8_encrypt" := W1.blk.trans H.h1.ok.blk
  have b2' : u2.blk = lib.fnAddr g.pl "aes_v8_encrypt" := W2.blk.trans H.h2.ok.blk
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r26, g2.r26, c180, e180, B1.1.1,
    B1.2.1, B2.1.1, B2.2.1, k1', k2', b1', b2', mkS_mem] at C1 C2 ⊢
  refine ga H 0xe818 run1 run2 C1 C2 (ex_mov 0#5 26#5 (by decide) (by decide))
    (ex_mov 0#5 26#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r26, g2.r26, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe81c run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 3#5 (by decide))
    (ex_blr _ _ _ _ _ _ _ _ 3#5 (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  -- the call of `aes_v8_encrypt`
  have hf := ctPublicCallOk_aes_v8_encrypt.2.2 g.pl g.ex H.env
  have split : ∀ (q : Q) (m : Memory) (w : CV) (s : Sv) (x : List (BitVec 8)),
      Mem g q m { w with EK0 := x } s ↔ m ⊨ ((g.c ↦ₛ w.Y) ∗ ((g.c + 32#64) ↦ₛ x) ∗
        bytesIn g.roK g.kp q.ks) ∗ lib.dataInit g.pl ∗ (((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗
        ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
        ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q s ∗ bytesIn g.ro g.p q.a ∗ q.F) := by
    intro q m w s x
    have e : ({ w with EK0 := x }.mem g.c ∗ Rest g q s) = (((g.c ↦ₛ w.Y) ∗
        ((g.c + 32#64) ↦ₛ x) ∗
        bytesIn g.roK g.kp q.ks) ∗ lib.dataInit g.pl ∗ (((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗
        ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
        ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q s ∗ bytesIn g.ro g.p q.a ∗ q.F)) := by
      unfold CV.mem Rest; simp only [sepConj_assoc]; ac_rfl
    unfold Mem; rw [e]
  have pre : ∀ (q : Q) (y e : List (BitVec 8)) (c : State) (R : SepProp), KsOk q.ks →
      y.length = 16 → e.length = 16 → c.readReg64 .x0 = g.c →
      c.readReg64 .x1 = g.c + 32#64 → c.readReg64 .x2 = g.kp →
      (c.mem ⊨ ((g.c ↦ₛ y) ∗ ((g.c + 32#64) ↦ₛ e) ∗ bytesIn g.roK g.kp q.ks) ∗ R) →
      c.mem ⊨ encryptPre g.pl (some false, g.roK, q.ks, y, e) c ∗ R := by
    intro q y e c R hk hy he h0 h1 h2 h
    simp only [encryptPre, ioPre, h0, h1, h2, bytesIn_false, sepConj_assoc]
    rw [sat_pure_sep]
    exact ⟨⟨hk, hy, he⟩, Satisfies.of_eq h (by simp only [sepConj_assoc])⟩
  have t1 := (split q1 n1 u1 s1 u1.EK0).mp N1
  have t2 := (split q2 n2 u2 s2 u2.EK0).mp N2
  refine hf g.stop1 g.stop2 H.stop _ _ (some false, g.roK, q1.ks, u1.Y, u1.EK0)
    (some false, g.roK, q2.ks, u2.Y, u2.EK0) _ _
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, H.Tal, by simp [mkS, upd]⟩ ?_
    ⟨rfl, rfl, H.rounds⟩
    (pre q1 _ _ _ _ H.h1.ks W1.wf.Y W1.wf.EK0 (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) t1)
    (pre q2 _ _ _ _ H.h2.ks W2.wf.Y W2.wf.EK0 (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd]) t2) ?_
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
  obtain ⟨⟨e1, le1, P1⟩, ⟨e2, le2, P2⟩⟩ := hpost
  have back : ∀ (q : Q) (e : List (BitVec 8)) (w : CV) (s : Sv) (c f : State),
      c.readReg64 .x0 = g.c → c.readReg64 .x1 = g.c + 32#64 → c.readReg64 .x2 = g.kp →
      Returns g.pl (ioPost (some false) (c.readReg64 .x0) (c.readReg64 .x1) w.Y e ∗
        bytesIn g.roK (c.readReg64 .x2) q.ks) (((g.c + 16#64) ↦ₛ w.EKi) ∗
        ((g.c + 48#64) ↦₆₄ w.L) ∗ ((g.c + 56#64) ↦₆₄ w.M) ∗ ((g.c + 64#64) ↦ₛ w.X) ∗
        ((g.c + 80#64) ↦ₛ w.H) ∗ ((g.c + 96#64) ↦ₛ w.HT) ∗ ((g.c + 288#64) ↦ₛ w.HR) ∗
        ((g.c + 352#64) ↦ₛ w.gi) ∗ ((g.c + 360#64) ↦₆₄ w.gh) ∗ ((g.c + 368#64) ↦₆₄ w.gm) ∗
        ((g.c + 376#64) ↦ₛ w.mres) ∗ ((g.c + 380#64) ↦ₛ w.ares) ∗
        ((g.c + 384#64) ↦₆₄ w.blk) ∗ ((g.c + 392#64) ↦₆₄ w.key) ∗
        ((g.c + 400#64) ↦ₛ w.Xn) ∗ Slots g q s ∗ bytesIn g.ro g.p q.a ∗ q.F) f →
      Mem g q f.mem { w with EK0 := e } s := by
    intro q e w s c f h0 h1 h2 h
    rw [split]
    unfold Returns at h
    rw [h0, h1, h2] at h
    simp only [ioPost, bytesIn_false] at h
    exact Satisfies.of_eq h (by simp only [sepConj_assoc])
  have D1 := back q1 e1 u1 s1 _ f1 (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd])
    (by simp [mkS_readGpr, upd]) P1
  have D2 := back q2 e2 u2 s2 _ f2 (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd])
    (by simp [mkS_readGpr, upd]) P2
  have p1 : f1.pc = g.pl.base + BitVec.ofNat 64 0xe820 := by rw [R1.pc]; simp [mkS, upd]
  have p2 : f2.pc = g.pl.base + BitVec.ofNat 64 0xe820 := by rw [R2.pc]; simp [mkS, upd]
  have sp1 : f1.sp = g.T := R1.sp
  have sp2 : f2.sp = g.T := R2.sp
  have G1 : Regs g q1 f1.regs.regs := by
    refine Regs.kept ?_ (fun j a b => R1.kept j a b)
    repeat' first
      | exact g1
      | refine Regs.upd ?_ _ _ (by decide)
  have G2 : Regs g q2 f2.regs.regs := by
    refine Regs.kept ?_ (fun j a b => R2.kept j a b)
    repeat' first
      | exact g2
      | refine Regs.upd ?_ _ _ (by decide)
  have keep : ∀ (j : BitVec 5), 21 ≤ j.toNat → j.toNat < 25 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 30#5 := by
    intro j a b
    have ne : ∀ i : BitVec 5, i.toNat < 21 ∨ 25 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    exact ⟨ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide),
      ne _ (by decide)⟩
  have K1 : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → f1.regs.regs j = q1.r0 j := by
    intro j a b
    obtain ⟨n0, n1', n2', n3, n30⟩ := keep j a b
    rw [R1.kept j (by omega) (by omega), ← k1 j a b]
    simp [mkS, upd, n0, n1', n2', n3, n30]
  have K2 : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → f2.regs.regs j = q2.r0 j := by
    intro j a b
    obtain ⟨n0, n1', n2', n3, n30⟩ := keep j a b
    rw [R2.kept j (by omega) (by omega), ← k2 j a b]
    simp [mkS, upd, n0, n1', n2', n3, n30]
  have E1 := R1.run
  have E2 := R2.run
  have D1c := R1.code
  have D2c := R2.code
  refine oe_congr (t₁ := mkS f1 (g.pl.base + BitVec.ofNat 64 0xe820) f1.regs.regs g.T
      f1.pstate f1.mem f1.vregs.regs)
    (t₂ := mkS f2 (g.pl.base + BitVec.ofNat 64 0xe820) f2.regs.regs g.T f2.pstate f2.mem
      f2.vregs.regs) (by rw [← p1, ← sp1]; exact (mkS_self f1).symm)
    (by rw [← p2, ← sp2]; exact (mkS_self f2).symm) ?_
  generalize f1.regs.regs = t1r at G1 K1 ⊢
  generalize f2.regs.regs = t2r at G2 K2 ⊢
  generalize f1.mem = o1 at D1 D1c ⊢
  generalize f2.mem = o2 at D2 D2c ⊢
  generalize f1.pstate = qs1
  generalize f2.pstate = qs2
  generalize f1.vregs.regs = z1
  generalize f2.vregs.regs = z2
  replace W1 := W1.set u1.Y e1 u1.X W1.wf.Y le1 W1.wf.X
  replace W2 := W2.set u2.Y e2 u2.X W2.wf.Y le2 W2.wf.X
  replace Z1 : Z { u1 with EK0 := e1 } := Z1.set u1.Y e1 u1.X
  replace Z2 : Z { u2 with EK0 := e2 } := Z2.set u2.Y e2 u2.X
  change Wv q1 { u1 with EK0 := e1 } at W1
  change Wv q2 { u2 with EK0 := e2 } at W2
  generalize { u1 with EK0 := e1 } = x1 at D1 W1 Z1
  generalize { u2 with EK0 := e2 } = x2 at D2 W2 Z2
  refine ga H 0xe820 E1 E2 D1c D2c (ex_rev_w 0#5 19#5 (by decide) (by decide))
    (ex_rev_w 0#5 19#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  have cC : (0xc#64 : BitVec 64) = BitVec.ofNat 64 12 := rfl
  -- str w0, [x26, #0xc]
  have wy : ∀ (q : Q) (m : Memory) (w : CV) (s : Sv) (b : BitVec 32), Wv q w → Mem g q m w s →
      m.canWrite (g.c + BitVec.ofNat 64 12) 4 = true ∧ ∃ y : List (BitVec 8), y.length = 16 ∧
      Mem g q (m.write32 (g.c + BitVec.ofNat 64 12) b) { w with Y := y } s :=
    fun q m w s b W M => wr_Y4 M W.wf.Y 12 (by omega) b
  refine ga H 0xe824 E1 E2 C1 C2
    (ex_strw 0#5 26#5 (by decide) (by decide) 0xc#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, G1.r26, cC]
      exact (wy q1 o1 x1 s1 0 W1 D1).1))
    (ex_strw 0#5 26#5 (by decide) (by decide) 0xc#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, G2.r26, cC]
      exact (wy q2 o2 x2 s2 0 W2 D2).1))
    (by simp [leakedValues, evalAddrMode, upd, G1.r26, G2.r26]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, G1.r26, G2.r26, cC,
    mkS_mem] at C1 C2 ⊢
  generalize BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
    (rev32_64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (t1r 19#5)))))) = b1 at C1 ⊢
  generalize BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
    (rev32_64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (t2r 19#5)))))) = b2 at C2 ⊢
  obtain ⟨_, z1', lz1, O1⟩ := wy q1 o1 x1 s1 b1 W1 D1
  obtain ⟨_, z2', lz2, O2⟩ := wy q2 o2 x2 s2 b2 W2 D2
  generalize o1.write32 (g.c + BitVec.ofNat 64 12) b1 = h1 at O1 C1 ⊢
  generalize o2.write32 (g.c + BitVec.ofNat 64 12) b2 = h2 at O2 C2 ⊢
  replace W1 := W1.setY z1' lz1
  replace W2 := W2.setY z2' lz2
  replace Z1 : Z { x1 with Y := z1' } := Z1.set z1' x1.EK0 x1.X
  replace Z2 : Z { x2 with Y := z2' } := Z2.set z2' x2.EK0 x2.X
  generalize { x1 with Y := z1' } = y1' at O1 W1 Z1
  generalize { x2 with Y := z2' } = y2' at O2 W2 Z2
  have S1 := rd_slots O1
  have S2 := rd_slots O2
  have e8 : g.T + 16#64 + 8#64 = g.T + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e9 : g.T + 64#64 + 8#64 = g.T + 72#64 := by rw [BitVec.add_assoc]; rfl
  refine ga H 0xe828 E1 E2 C1 C2
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal S1.2.2.1.2
      (by rw [e8]; exact S1.2.2.2.1.2))
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal S2.2.2.1.2
      (by rw [e8]; exact S2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e8, S1.2.2.1.1, S1.2.2.2.1.1, S2.2.2.1.1, S2.2.2.2.1.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe82c E1 E2 C1 C2
    (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal S1.2.2.2.2.2.2.2.2.1.2
      (by rw [e9]; exact S1.2.2.2.2.2.2.2.2.2.2))
    (ex_ldp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal S2.2.2.2.2.2.2.2.2.1.2
      (by rw [e9]; exact S2.2.2.2.2.2.2.2.2.2.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e9, S1.2.2.2.2.2.2.2.2.1.1, S1.2.2.2.2.2.2.2.2.2.1,
    S2.2.2.2.2.2.2.2.2.1.1, S2.2.2.2.2.2.2.2.2.2.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe830 E1 E2 C1 C2
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x50#64 H.Tal S1.1.2 S1.2.1.2)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x50#64 H.Tal S2.1.2 S2.2.1.2)
    rfl fun C1 C2 => ?_
  simp only [pc4, S1.1.1, S1.2.1.1, S2.1.1, S2.2.1.1,
    show g.T + 0x50#64 = g.sp from BitVec.sub_add_cancel _ _, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe834 E1 E2 C1 C2 (ex_hint _) (ex_hint _) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe838 E1 E2 C1 C2 (ex_movz64 0#5 (by decide) 0#16)
    (ex_movz64 0#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe83c E1 E2 C1 C2 (ex_movz64 1#5 (by decide) 0#16)
    (ex_movz64 1#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe840 E1 E2 C1 C2 (ex_movz64 2#5 (by decide) 0#16)
    (ex_movz64 2#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe844 E1 E2 C1 C2 (ex_movz64 3#5 (by decide) 0#16)
    (ex_movz64 3#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe848 E1 E2 C1 C2 (ex_movz64 4#5 (by decide) 0#16)
    (ex_movz64 4#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe84c E1 E2 C1 C2 (ex_movz64 5#5 (by decide) 0#16)
    (ex_movz64 5#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe850 E1 E2 C1 C2 (ex_movz64 16#5 (by decide) 0#16)
    (ex_movz64 16#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe854 E1 E2 C1 C2 (ex_movz64 17#5 (by decide) 0#16)
    (ex_movz64 17#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe858 E1 E2 C1 C2 ex_ret ex_ret rfl fun C1 C2 => ?_
  -- the return
  have ok : ∀ (q : Q) (w : CV), HQ g q → Wv q w → Z w → w.Ok g.pl g.kp := by
    intro q w hq W Z
    exact ⟨W.wf, W.gh.trans hq.ok.gh, W.gm.trans hq.ok.gm, W.blk.trans hq.ok.blk,
      W.key.trans hq.ok.key, by rw [Z.mres]; decide, by rw [Z.ares]; decide⟩
  have K1' := ok q1 y1' H.h1 W1 Z1
  have K2' := ok q2 y2' H.h2 W2 Z2
  have back : ∀ (q : Q) (m : Memory) (w : CV) (s : Sv) (f : State), HQ g q → w.Ok g.pl g.kp →
      Mem g q m w s → f.mem = m →
      Returns g.pl (gcmCtx g.pl g.c (g.kp, w.list, g.roK, q.ks) ∗
        bytesIn g.ro g.p q.a ∗ stackFrame q.c0 80) q.F f := by
    intro q m w s f hq W M e
    unfold Returns gcmCtx
    rw [e]
    simp only [sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨W.ctx, hq.ks⟩, ?_⟩
    rw [CV.mem_eq W.wf, region_frame q.c0 80 rfl (by omega) (by omega), hq.sp,
      frame80]
    unfold Mem Rest Slots at M
    have : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
        ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
        ∃∗ v8 : BitVec 64, ∃∗ v9 : BitVec 64,
        ((g.sp - 80#64) ↦₆₄ v0) ∗ ((g.sp - 72#64) ↦₆₄ v1) ∗ ((g.sp - 64#64) ↦₆₄ v2) ∗
        ((g.sp - 56#64) ↦₆₄ v3) ∗ ((g.sp - 48#64) ↦₆₄ v4) ∗ ((g.sp - 40#64) ↦₆₄ v5) ∗
        ((g.sp - 32#64) ↦₆₄ v6) ∗ ((g.sp - 24#64) ↦₆₄ v7) ∗ ((g.sp - 16#64) ↦₆₄ v8) ∗
        ((g.sp - 8#64) ↦₆₄ v9)) ∗
        (w.mem g.c ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
          bytesIn g.roK g.kp q.ks ∗ q.F) := by
      simp only [sepExists_sepConj, sat_sepExists]
      refine ⟨q.r0 29#5, q.r0 30#5, q.r0 19#5, q.r0 20#5, s.s2, s.s3, s.s4, s.s5, q.r0 25#5,
        q.r0 26#5, Satisfies.of_eq M ?_⟩
      have t : ∀ (a b : BitVec 64), a + b = 80#64 → g.sp - a = g.T + b :=
        fun a b h => (sub_add_off g.sp 80#64 b a h).symm
      rw [show g.sp - 80#64 = g.T from rfl,
        t 72#64 8#64 (by decide), t 64#64 16#64 (by decide), t 56#64 24#64 (by decide),
        t 48#64 32#64 (by decide), t 40#64 40#64 (by decide), t 32#64 48#64 (by decide),
        t 24#64 56#64 (by decide), t 16#64 64#64 (by decide), t 8#64 72#64 (by decide)]
      ac_rfl
    exact Satisfies.of_eq this (by ac_rfl)
  have kept : ∀ (q : Q) (t f : BitVec 5 → BitVec 64), Regs g q t →
      (∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → t j = q.r0 j) →
      (∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 29 → j ≠ 25#5 → j ≠ 26#5 → f j = t j) →
      f 19#5 = q.r0 19#5 → f 20#5 = q.r0 20#5 → f 25#5 = q.r0 25#5 → f 26#5 = q.r0 26#5 →
      f 29#5 = q.r0 29#5 →
      ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f k = q.c0.regs.regs k := by
    intro q t f G K hf h19 h20 h25 h26 h29 k a b
    by_cases h : k = 19#5 ∨ k = 20#5 ∨ k = 25#5 ∨ k = 26#5 ∨ k = 29#5
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption
    simp only [not_or] at h
    obtain ⟨n19, n20, n25, n26, n29⟩ := h
    have ne : ∀ i : BitVec 5, k ≠ i → k.toNat ≠ i.toNat := fun i hi e =>
      hi (BitVec.eq_of_toNat_eq e)
    have a19 : k.toNat ≠ 19 := ne _ n19
    have a20 : k.toNat ≠ 20 := ne _ n20
    have a25 : k.toNat ≠ 25 := ne _ n25
    have a26 : k.toNat ≠ 26 := ne _ n26
    have a29 : k.toNat ≠ 29 := ne _ n29
    rw [hf k (by omega) (by omega) n25 n26]
    by_cases h2 : k.toNat < 25
    · exact K k (by omega) h2
    · exact G.hi k (by omega) (by omega)
  have lk : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 29 → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧
      j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 ∧ j ≠ 19#5 ∧ j ≠ 20#5 ∧
      j ≠ 29#5 ∧ j ≠ 30#5 := by
    intro j a b
    have ne : ∀ i : BitVec 5, i.toNat < 21 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    exact ⟨ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide),
      ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide),
      ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide)⟩
  refine H.fin _ _ _ _ ⟨?_, H.h1.sp.symm, E1, C1, ?_⟩ ⟨?_, H.h2.sp.symm, E2, C2, ?_⟩
    K1'.ctx K2'.ctx ?_ (back q1 h1 y1' s1 _ H.h1 K1' O1 rfl)
    (back q2 h2 y2' s2 _ H.h2 K2' O2 rfl)
  · simp [mkS, upd]
  · intro k a b
    refine kept q1 t1r _ G1 K1 (fun j c d e f => ?_) (by simp [mkS, upd]) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]) k a b
    obtain ⟨n0, n1', n2', n3, n4, n5, n16, n17, n19, n20, n29, n30⟩ := lk j c d
    simp [mkS, upd, n0, n1', n2', n3, n4, n5, n16, n17, n19, n20, n29, n30, e, f]
  · simp [mkS, upd]
  · intro k a b
    refine kept q2 t2r _ G2 K2 (fun j c d e f => ?_) (by simp [mkS, upd]) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]) k a b
    obtain ⟨n0, n1', n2', n3, n4, n5, n16, n17, n19, n20, n29, n30⟩ := lk j c d
    simp [mkS, upd, n0, n1', n2', n3, n4, n5, n16, n17, n19, n20, n29, n30, e, f]
  · refine CV.pub_of K1'.wf K2'.wf ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Z1.L, Z2.L]
    · rw [Z1.M, Z2.M]
    · rw [K1'.gh, K2'.gh]
    · rw [K1'.gm, K2'.gm]
    · rw [Z1.mres, Z2.mres]
    · rw [Z1.ares, Z2.ares]
    · rw [K1'.blk, K2'.blk]
    · rw [K1'.key, K2'.key]

end AesGcmCtGcm.Setiv
end

section
/-! # `CRYPTO_gcm128_setiv`: constant time

The only branches depend on the IV length, which is public. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Setiv

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable {g : G} {q1 q2 : Q}

theorem ofNat_ne0 (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n = 0#64) ↔ n = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro e; subst e; rfl

theorem ofNat_inj (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro e; rw [e]

theorem eq_cmp' (x y : BitVec 64) :
    (ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = true) ↔ x = y := by
  have := ne_cmp x y
  have e : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 =
      !ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 := by
    simp [ConditionHolds]
  rw [e, this]; simp

theorem ls_cmp (x : BitVec 64) :
    (ConditionHolds .LS (AddWithCarry64 x (~~~(15#64)) true).2 = true) ↔ x.toNat ≤ 15 := by
  have c : ConditionHolds .LS (AddWithCarry64 x (~~~(15#64)) true).2 =
      decide (x.toNat ≤ 15) := by
    simp only [ConditionHolds, c_eq, res_eq]
    have h15 : (15#64 : BitVec 64).toNat = 15 := rfl
    by_cases h : x = 15#64
    · subst h; decide
    · have : x.toNat ≠ 15 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e, h15]))
      by_cases h2 : x.toNat ≤ 15
      · simp [h, h15, h2, show ¬ 15 ≤ x.toNat by omega]
      · simp [h, h15, h2, show 15 ≤ x.toNat by omega]
  rw [c, decide_eq_true_eq]

theorem and_f0 (x : BitVec 64) :
    (x &&& 0xfffffffffffffff0#64).toNat = x.toNat / 16 * 16 := by
  have e : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have := x.isLt
  omega

theorem and_0f (n : Nat) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 0xf#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem padd (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The registers of the long path. -/
structure Long (g : G) (r : BitVec 5 → BitVec 64) : Prop where
  r19 : r 19#5 = g.c + 64#64
  r23 : r 23#5 = g.c + 96#64
  r21 : r 21#5 = BitVec.ofNat 64 g.n

theorem Long.upd {r : BitVec 5 → BitVec 64} (h : Long g r) (j : BitVec 5) (y : BitVec 64)
    (a : j ≠ 19#5) (b : j ≠ 23#5) (c : j ≠ 21#5) : Long g (AesGcmCtFw.upd r j y) :=
  ⟨by rw [upd_ne _ _ a.symm]; exact h.r19, by rw [upd_ne _ _ b.symm]; exact h.r23,
    by rw [upd_ne _ _ c.symm]; exact h.r21⟩

theorem Long.kept {r f : BitVec 5 → BitVec 64} (h : Long g r)
    (k : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f j = r j) : Long g f :=
  ⟨by rw [k _ (by decide) (by decide)]; exact h.r19,
    by rw [k _ (by decide) (by decide)]; exact h.r23,
    by rw [k _ (by decide) (by decide)]; exact h.r21⟩

/-- The saved values of `x21`–`x24`. -/
abbrev sv (q : Q) : Sv := ⟨q.r0 21#5, q.r0 22#5, q.r0 23#5, q.r0 24#5⟩

/-- Offset `0xe7cc`: absorb the length block, copy `Xi` to `Yi`, restore `x21`–`x24`. -/
theorem mid (H : Hyp g q1 q2) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2) (Z1 : Z w1) (Z2 : Z w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1 (sv q1))
    (M2 : Mem g q2 m2 w2 (sv q2)) (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (l1 : Long g r1) (l2 : Long g r2) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe7cc) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe7cc) r2 g.T ps2 m2 v2) := by
  have X1 := xi_hi M1 W1.wf.X
  have X2 := xi_hi M2 W2.wf.X
  have c48 : (0x48#64 : BitVec 64) = 72#64 := rfl
  have c170 : (0x170#64 : BitVec 64) = 368#64 := rfl
  refine ga H 0xe7cc run1 run2 C1 C2
    (ex_ldr64_gpr 1#5 26#5 (by decide) (by decide) 0x48#64 (by rw [g1.r26, c48]; exact X1.1))
    (ex_ldr64_gpr 1#5 26#5 (by decide) (by decide) 0x48#64 (by rw [g2.r26, c48]; exact X2.1))
    (by simp [leakedValues, evalAddrMode, g1.r26, g2.r26]) fun C1 C2 => ?_
  simp only [pc4, g1.r26, g2.r26, c48, mkS_mem] at C1 C2 ⊢
  generalize m1.read64 (g.c + 72#64) = a1
  generalize m2.read64 (g.c + 72#64) = a2
  refine ga H 0xe7d0 run1 run2 C1 C2 (ex_ubfm_lsl3 0#5 21#5 (by decide) (by decide))
    (ex_ubfm_lsl3 0#5 21#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, l1.r21, l2.r21, mkS_mem] at C1 C2 ⊢
  have F1 := rd_gm M1
  have F2 := rd_gm M2
  have gm1 : w1.gm = lib.fnAddr g.pl "gcm_gmult_v8" := W1.gm.trans H.h1.ok.gm
  have gm2 : w2.gm = lib.fnAddr g.pl "gcm_gmult_v8" := W2.gm.trans H.h2.ok.gm
  refine ga H 0xe7d4 run1 run2 C1 C2
    (ex_ldr64_gpr 2#5 26#5 (by decide) (by decide) 0x170#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r26, c170]; exact F1.2))
    (ex_ldr64_gpr 2#5 26#5 (by decide) (by decide) 0x170#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r26, c170]; exact F2.2))
    (by simp [leakedValues, evalAddrMode, upd, g1.r26, g2.r26]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r26, g2.r26, c170, F1.1, F2.1, gm1,
    gm2, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe7d8 run1 run2 C1 C2 (ex_rev 0#5 0#5 (by decide) (by decide))
    (ex_rev 0#5 0#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe7dc run1 run2 C1 C2 (ex_eor64 0#5 1#5 0#5 (by decide) (by decide) (by decide))
    (ex_eor64 0#5 1#5 0#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe7e0 run1 run2 C1 C2
    (ex_str64_gpr 0#5 26#5 (by decide) (by decide) 0x48#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r26, c48]; exact X1.2.1))
    (ex_str64_gpr 0#5 26#5 (by decide) (by decide) 0x48#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r26, c48]; exact X2.2.1))
    (by simp [leakedValues, evalAddrMode, upd, g1.r26, g2.r26]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, g1.r26, g2.r26, c48,
    mkS_mem] at C1 C2 ⊢
  generalize a1 ^^^ Arm64.rev64 (BitVec.ofNat 64 g.n <<< 3) = b1 at C1 ⊢
  generalize a2 ^^^ Arm64.rev64 (BitVec.ofNat 64 g.n <<< 3) = b2 at C2 ⊢
  obtain ⟨y1, ly1, N1⟩ := X1.2.2.2.2 b1
  obtain ⟨y2, ly2, N2⟩ := X2.2.2.2.2 b2
  generalize m1.write64 (g.c + 72#64) b1 = n1 at N1 C1 ⊢
  generalize m2.write64 (g.c + 72#64) b2 = n2 at N2 C2 ⊢
  refine ga H 0xe7e4 run1 run2 C1 C2 (ex_mov 1#5 23#5 (by decide) (by decide))
    (ex_mov 1#5 23#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, l1.r23, l2.r23, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe7e8 run1 run2 C1 C2 (ex_mov 0#5 19#5 (by decide) (by decide))
    (ex_mov 0#5 19#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, l1.r19, l2.r19, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe7ec run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide))
    (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  replace W1 := W1.setX y1 ly1
  replace W2 := W2.setX y2 ly2
  replace Z1 : Z { w1 with X := y1 } := Z1.set w1.Y w1.EK0 y1
  replace Z2 : Z { w2 with X := y2 } := Z2.set w2.Y w2.EK0 y2
  generalize { w1 with X := y1 } = u1 at N1 W1 Z1
  generalize { w2 with X := y2 } = u2 at N2 W2 Z2
  refine gmult_at H 0xe7f0 u1 u2 (sv q1) (sv q2) W1 W2 sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2
    C1 C2 N1 N2 (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd]) ?_
  intro f1 f2 z1 z2 lz1 lz2 h1 h2 D1 D2 O1 O2 K1 K2
  have G1 : Regs g q1 f1.regs.regs := Regs.kept (by
    repeat' first
      | exact g1
      | refine Regs.upd ?_ _ _ (by decide)) K1
  have G2 : Regs g q2 f2.regs.regs := Regs.kept (by
    repeat' first
      | exact g2
      | refine Regs.upd ?_ _ _ (by decide)) K2
  replace W1 := W1.setX z1 lz1
  replace W2 := W2.setX z2 lz2
  replace Z1 : Z { u1 with X := z1 } := Z1.set u1.Y u1.EK0 z1
  replace Z2 : Z { u2 with X := z2 } := Z2.set u2.Y u2.EK0 z2
  generalize { u1 with X := z1 } = x1 at O1 W1 Z1
  generalize { u2 with X := z2 } = x2 at O2 W2 Z2
  generalize f1.regs.regs = t1 at G1 ⊢
  generalize f2.regs.regs = t2 at G2 ⊢
  generalize f1.mem = o1 at O1 D1 ⊢
  generalize f2.mem = o2 at O2 D2 ⊢
  have Y1 := xi_hi O1 W1.wf.X
  have Y2 := xi_hi O2 W2.wf.X
  have c40 : (0x40#64 : BitVec 64) = 64#64 := rfl
  have c4c : (0x4c#64 : BitVec 64) = 76#64 := rfl
  -- ldr q31, [x26, #0x40]
  refine ga H 0xe7f0 h1 h2 D1 D2
    (ex_ldrq_off 31#5 26#5 (by decide) 0x40#64 (by rw [G1.r26, c40]; exact Y1.2.2.2.1))
    (ex_ldrq_off 31#5 26#5 (by decide) 0x40#64 (by rw [G2.r26, c40]; exact Y2.2.2.2.1))
    (by simp [leakedValues, evalAddrMode, G1.r26, G2.r26]) fun C1 C2 => ?_
  simp only [pc4, G1.r26, G2.r26, c40, mkS_mem] at C1 C2 ⊢
  generalize o1.read128 (g.c + 64#64) = e1
  generalize o2.read128 (g.c + 64#64) = e2
  refine ga H 0xe7f4 h1 h2 C1 C2
    (ex_ldrw 0#5 26#5 (by decide) (by decide) 0x4c#64 (by rw [G1.r26, c4c]; exact Y1.2.2.1))
    (ex_ldrw 0#5 26#5 (by decide) (by decide) 0x4c#64 (by rw [G2.r26, c4c]; exact Y2.2.2.1))
    (by simp [leakedValues, evalAddrMode, G1.r26, G2.r26]) fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe7f8 h1 h2 C1 C2 (ex_rev_w 0#5 0#5 (by decide) (by decide))
    (ex_rev_w 0#5 0#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  have Z0 : ∀ x : BitVec 64, x + 0#64 = x := BitVec.add_zero
  have a1w := wr_Yq O1 W1.wf.Y e1
  have a2w := wr_Yq O2 W2.wf.Y e2
  -- str q31, [x26]
  refine ga H 0xe7fc h1 h2 C1 C2
    (ex_strq_off 31#5 26#5 (by decide) 0#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, G1.r26, Z0]; exact a1w.1))
    (ex_strq_off 31#5 26#5 (by decide) 0#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, G2.r26, Z0]; exact a2w.1))
    (by simp [leakedValues, evalAddrMode, upd, G1.r26, G2.r26]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, G1.r26, G2.r26, Z0,
    mkS_mem] at C1 C2 ⊢
  have P1 := a1w.2
  have P2 := a2w.2
  generalize o1.write128 g.c e1 = h1m at P1 C1 ⊢
  generalize o2.write128 g.c e2 = h2m at P2 C2 ⊢
  replace W1 := W1.setY (leBytes 16 e1) (leBytes_length _ _)
  replace W2 := W2.setY (leBytes 16 e2) (leBytes_length _ _)
  replace Z1 : Z { x1 with Y := leBytes 16 e1 } := Z1.set (leBytes 16 e1) x1.EK0 x1.X
  replace Z2 : Z { x2 with Y := leBytes 16 e2 } := Z2.set (leBytes 16 e2) x2.EK0 x2.X
  generalize { x1 with Y := leBytes 16 e1 } = y1' at P1 W1 Z1
  generalize { x2 with Y := leBytes 16 e2 } = y2' at P2 W2 Z2
  refine ga H 0xe800 h1 h2 C1 C2 (ex_add_imm32 19#5 0#5 (by decide) (by decide) 0x001#12)
    (ex_add_imm32 19#5 0#5 (by decide) (by decide) 0x001#12) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  have S1 := rd_slots P1
  have S2 := rd_slots P2
  have e8 : g.T + 32#64 + 8#64 = g.T + 40#64 := by rw [BitVec.add_assoc]; rfl
  have e9 : g.T + 48#64 + 8#64 = g.T + 56#64 := by rw [BitVec.add_assoc]; rfl
  refine ga H 0xe804 h1 h2 C1 C2
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S1.2.2.2.2.1.2
      (by rw [e8]; exact S1.2.2.2.2.2.1.2))
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S2.2.2.2.2.1.2
      (by rw [e8]; exact S2.2.2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e8, S1.2.2.2.2.1.1, S1.2.2.2.2.2.1.1, S2.2.2.2.2.1.1, S2.2.2.2.2.2.1.1,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xe808 h1 h2 C1 C2
    (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal S1.2.2.2.2.2.2.1.2
      (by rw [e9]; exact S1.2.2.2.2.2.2.2.1.2))
    (ex_ldp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal S2.2.2.2.2.2.2.1.2
      (by rw [e9]; exact S2.2.2.2.2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  simp only [pc4, e9, S1.2.2.2.2.2.2.1.1, S1.2.2.2.2.2.2.2.1.1, S2.2.2.2.2.2.2.1.1,
    S2.2.2.2.2.2.2.2.1.1, mkS_mem] at C1 C2 ⊢
  have last : ∀ (j : BitVec 5), 21 ≤ j.toNat → j.toNat < 25 →
      j = 21#5 ∨ j = 22#5 ∨ j = 23#5 ∨ j = 24#5 := by
    intro j a b
    have : j.toNat = 21 ∨ j.toNat = 22 ∨ j.toNat = 23 ∨ j.toNat = 24 := by omega
    rcases this with h | h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
    · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
  exact fin H y1' y2' (sv q1) (sv q2) W1 W2 Z1 Z2 _ _ h1 h2 _ _ _ _ _ _ _ _ C1 C2 P1 P2
    (by
      repeat' first
        | exact G1
        | refine Regs.upd ?_ _ _ (by decide))
    (by
      repeat' first
        | exact G2
        | refine Regs.upd ?_ _ _ (by decide))
    (fun j a b => by rcases last j a b with rfl | rfl | rfl | rfl <;> simp [upd])
    (fun j a b => by rcases last j a b with rfl | rfl | rfl | rfl <;> simp [upd])

/-- Offset `0xe7a0`: the bytes of the last partial block, `d + 1` to go; then `gmult`. -/
theorem rem_loop (H : Hyp g q1 q2) (k rem : Nat) (hk : k + rem = g.n) (hrem : rem < 16) :
    ∀ (d i : Nat), i + d + 1 = rem → ∀ (w1 w2 : CV), Wv q1 w1 → Wv q2 w2 → Z w1 → Z w2 →
    ∀ (sb1 sb2 : State), sb1.status = .Running → sb2.status = .Running →
    ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
      (v1 v2 : BitVec 5 → BitVec 128), (P g.pl g.ex).CodeLoaded m1 →
      (P g.pl g.ex).CodeLoaded m2 → Mem g q1 m1 w1 (sv q1) → Mem g q2 m2 w2 (sv q2) →
      Regs g q1 r1 → Regs g q2 r2 → Long g r1 → Long g r2 →
      r1 0#5 = BitVec.ofNat 64 i → r2 0#5 = BitVec.ofNat 64 i →
      r1 3#5 = BitVec.ofNat 64 rem → r2 3#5 = BitVec.ofNat 64 rem →
      r1 20#5 = g.p + BitVec.ofNat 64 k → r2 20#5 = g.p + BitVec.ofNat 64 k →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe7a0) r1 g.T ps1 m1 v1)
        (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe7a0) r2 g.T ps2 m2 v2) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro i hi w1 w2 W1 W2 Z1 Z2 sb1 sb2 run1 run2 r1 r2 ps1 ps2 m1 m2 v1 v2 C1 C2 M1 M2 g1 g2
      l1 l2 e01 e02 e31 e32 e201 e202
    have nl := H.nlt
    have B1 := xi_byte M1 i (by rw [W1.wf.X]; omega)
    have B2 := xi_byte M2 i (by rw [W2.wf.X]; omega)
    have I1 := in_rd M1 (k + i) 1 (by rw [H.h1.len]; omega)
    have I2 := in_rd M2 (k + i) 1 (by rw [H.h2.len]; omega)
    refine ga H 0xe7a0 run1 run2 C1 C2
      (ex_ldrb_reg 1#5 19#5 0#5 (by decide) (by decide) (by decide)
        (by rw [l1.r19, e01]; exact B1.1))
      (ex_ldrb_reg 1#5 19#5 0#5 (by decide) (by decide) (by decide)
        (by rw [l2.r19, e02]; exact B2.1))
      (by simp [leakedValues, evalAddrMode, l1.r19, l2.r19, e01, e02]) fun C1 C2 => ?_
    simp only [pc4, l1.r19, l2.r19, e01, e02, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe7a4 run1 run2 C1 C2
      (ex_ldrb_reg 2#5 20#5 0#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, e201, e01, padd]; exact I1))
      (ex_ldrb_reg 2#5 20#5 0#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, e202, e02, padd]; exact I2))
      (by simp [leakedValues, evalAddrMode, upd, e201, e202, e01, e02]) fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e201, e202, e01, e02,
      mkS_mem] at C1 C2 ⊢
    refine ga H 0xe7a8 run1 run2 C1 C2
      (ex_eor32 1#5 1#5 2#5 (by decide) (by decide) (by decide))
      (ex_eor32 1#5 1#5 2#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe7ac run1 run2 C1 C2
      (ex_strb_reg 1#5 19#5 0#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, l1.r19, e01]; exact B1.2.1))
      (ex_strb_reg 1#5 19#5 0#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, l2.r19, e02]; exact B2.2.1))
      (by simp [leakedValues, evalAddrMode, upd, l1.r19, l2.r19, e01, e02]) fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, l1.r19, l2.r19, e01, e02,
      mkS_mem] at C1 C2 ⊢
    generalize BitVec.truncate 8 (BitVec.zeroExtend 64 (_ ^^^ _ : BitVec 32)) = b1 at C1 ⊢
    generalize BitVec.truncate 8 (BitVec.zeroExtend 64 (_ ^^^ _ : BitVec 32)) = b2 at C2 ⊢
    replace M1 := B1.2.2 b1
    replace M2 := B2.2.2 b2
    refine ga H 0xe7b0 run1 run2 C1 C2
      (ex_add_imm 0#5 0#5 (by decide) (by decide) 0x001#12)
      (ex_add_imm 0#5 0#5 (by decide) (by decide) 0x001#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e01, e02,
      show (0x001#12).zeroExtend 64 = 1#64 from rfl,
      show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add i 1).symm,
      mkS_mem] at C1 C2 ⊢
    refine ga H 0xe7b4 run1 run2 C1 C2
      (ex_cmp_reg 0#5 3#5 (by decide) (by decide))
      (ex_cmp_reg 0#5 3#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e31, e32,
      mkS_mem] at C1 C2 ⊢
    refine ga H 0xe7b8 run1 run2 C1 C2
      (ex_bcond .NE 0xffffffffffffffe8#64) (ex_bcond .NE 0xffffffffffffffe8#64) rfl
      fun C1 C2 => ?_
    simp only [ne_cmp, ne_eq, ofNat_inj (i + 1) rem (by omega) (by omega), decide_eq_true_eq,
      mkS_mem] at C1 C2 ⊢
    by_cases hcase : ¬ i + 1 = rem
    rotate_left
    · rw [if_neg hcase, pc4]
      have F1 := rd_gm M1
      have F2 := rd_gm M2
      generalize m1.write8 (g.c + 64#64 + BitVec.ofNat 64 i) b1 = n1 at F1 M1 C1 ⊢
      generalize m2.write8 (g.c + 64#64 + BitVec.ofNat 64 i) b2 = n2 at F2 M2 C2 ⊢
      replace W1 := W1.setX (w1.X.set i b1) (by rw [List.length_set]; exact W1.wf.X)
      replace W2 := W2.setX (w2.X.set i b2) (by rw [List.length_set]; exact W2.wf.X)
      replace Z1 : Z { w1 with X := w1.X.set i b1 } := Z1.set w1.Y w1.EK0 (w1.X.set i b1)
      replace Z2 : Z { w2 with X := w2.X.set i b2 } := Z2.set w2.Y w2.EK0 (w2.X.set i b2)
      have gm1 := W1.gm.trans H.h1.ok.gm
      have gm2 := W2.gm.trans H.h2.ok.gm
      generalize ({ w1 with X := w1.X.set i b1 } : CV) = u1 at M1 F1 W1 Z1 gm1
      generalize ({ w2 with X := w2.X.set i b2 } : CV) = u2 at M2 F2 W2 Z2 gm2
      have c170 : (0x170#64 : BitVec 64) = 368#64 := rfl
      refine ga H 0xe7bc run1 run2 C1 C2
        (ex_ldr64_gpr 2#5 26#5 (by decide) (by decide) 0x170#64 (by
          simp only [upd_apply, BitVec.reduceEq, if_false, g1.r26, c170]; exact F1.2))
        (ex_ldr64_gpr 2#5 26#5 (by decide) (by decide) 0x170#64 (by
          simp only [upd_apply, BitVec.reduceEq, if_false, g2.r26, c170]; exact F2.2))
        (by simp [leakedValues, evalAddrMode, upd, g1.r26, g2.r26]) fun C1 C2 => ?_
      simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r26, g2.r26, c170, F1.1, F2.1,
        gm1, gm2, mkS_mem] at C1 C2 ⊢
      refine ga H 0xe7c0 run1 run2 C1 C2 (ex_mov 1#5 23#5 (by decide) (by decide))
        (ex_mov 1#5 23#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
      simp only [pc4, upd_apply, BitVec.reduceEq, if_false, l1.r23, l2.r23, mkS_mem] at C1 C2 ⊢
      refine ga H 0xe7c4 run1 run2 C1 C2 (ex_mov 0#5 19#5 (by decide) (by decide))
        (ex_mov 0#5 19#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
      simp only [pc4, upd_apply, BitVec.reduceEq, if_false, l1.r19, l2.r19, mkS_mem] at C1 C2 ⊢
      refine ga H 0xe7c8 run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide))
        (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide)) rfl fun C1 C2 => ?_
      simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
      refine gmult_at H 0xe7cc u1 u2 (sv q1) (sv q2) W1 W2 sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2
        C1 C2 M1 M2 (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
        (by simp [upd]) (by simp [upd]) ?_
      intro f1 f2 z1 z2 lz1 lz2 h1 h2 D1 D2 O1 O2 K1 K2
      exact mid H _ _ (W1.setX z1 lz1) (W2.setX z2 lz2) (Z1.set u1.Y u1.EK0 z1)
        (Z2.set u2.Y u2.EK0 z2) f1 f2 h1 h2 _ _ _ _ _ _ _ _ D1 D2 O1 O2
        (Regs.kept (by
          repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide)) K1)
        (Regs.kept (by
          repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide)) K2)
        (Long.kept (by
          repeat' first
            | exact l1
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide)) K1)
        (Long.kept (by
          repeat' first
            | exact l2
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide)) K2)
    rw [if_pos hcase, br_to _ 0xffffffffffffffe8#64 0xe7b8 0xe7a0 (by decide)]
  · exfalso; omega
  · exact ih (i + 1) (by omega) _ _
      (W1.setX (w1.X.set i b1) (by rw [List.length_set]; exact W1.wf.X))
      (W2.setX (w2.X.set i b2) (by rw [List.length_set]; exact W2.wf.X))
      (Z1.set w1.Y w1.EK0 (w1.X.set i b1)) (Z2.set w2.Y w2.EK0 (w2.X.set i b2)) sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2
      M1 M2
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact l1
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
      (by repeat' first
            | exact l2
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
      (by simp [upd]) (by simp [upd]) (by simp [upd, e31]) (by simp [upd, e32])
      (by simp [upd, e201]) (by simp [upd, e202])

end AesGcmCtGcm.Setiv
end

section
/-! # `CRYPTO_gcm128_setiv`: the block loop, the entry and the theorem -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Setiv

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable {g : G} {q1 q2 : Q}

/-- Offset `0xe788`: the blocks are done; `k = 16 · (n / 16)` bytes absorbed. -/
theorem tail (H : Hyp g q1 q2) (hn : 16 ≤ g.n) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (Z1 : Z w1) (Z2 : Z w2)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1 (sv q1))
    (M2 : Mem g q2 m2 w2 (sv q2)) (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (l1 : Long g r1) (l2 : Long g r2)
    (e201 : r1 20#5 = g.p) (e202 : r2 20#5 = g.p)
    (e241 : r1 24#5 = BitVec.ofNat 64 (g.n - 16)) (e242 : r2 24#5 = BitVec.ofNat 64 (g.n - 16)) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe788) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe788) r2 g.T ps2 m2 v2) := by
  have nl := H.nlt
  have em : BitVec.ofNat 64 (g.n - 16) &&& 0xfffffffffffffff0#64 =
      BitVec.ofNat 64 ((g.n - 16) / 16 * 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [and_f0, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have ek : BitVec.ofNat 64 ((g.n - 16) / 16 * 16) + (g.p + 16#64) =
      g.p + BitVec.ofNat 64 (g.n / 16 * 16) := by
    rw [BitVec.add_comm, BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 + (g.n - 16) / 16 * 16 = g.n / 16 * 16 by omega]
  refine ga H 0xe788 run1 run2 C1 C2
    (ex_and_imm 24#5 24#5 (by decide) (by decide) 0xfffffffffffffff0#64)
    (ex_and_imm 24#5 24#5 (by decide) (by decide) 0xfffffffffffffff0#64) rfl fun C1 C2 => ?_
  simp only [pc4, e241, e242, em, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe78c run1 run2 C1 C2
    (ex_add_imm 20#5 20#5 (by decide) (by decide) 0x010#12)
    (ex_add_imm 20#5 20#5 (by decide) (by decide) 0x010#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e201, e202,
    show (0x010#12).zeroExtend 64 = 16#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe790 run1 run2 C1 C2
    (ex_add_shift0 20#5 24#5 20#5 (by decide) (by decide) (by decide))
    (ex_add_shift0 20#5 24#5 20#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, ek, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe794 run1 run2 C1 C2 (ex_and_imm 3#5 21#5 (by decide) (by decide) 0xf#64)
    (ex_and_imm 3#5 21#5 (by decide) (by decide) 0xf#64) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, l1.r21, l2.r21, and_0f g.n nl,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xe798 run1 run2 C1 C2 (ex_cbz 3#5 (by decide) 0x34#64)
    (ex_cbz 3#5 (by decide) 0x34#64) rfl fun C1 C2 => ?_
  simp only [upd_apply, if_true, ofNat_ne0 (g.n % 16) (by omega), mkS_mem] at C1 C2 ⊢
  by_cases h0 : g.n % 16 = 0
  · rw [if_pos h0, br_to _ 0x34#64 0xe798 0xe7cc (by decide)]
    exact mid H w1 w2 W1 W2 Z1 Z2 sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 M1 M2
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact l1
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
      (by repeat' first
            | exact l2
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
  rw [if_neg h0, pc4]
  refine ga H 0xe79c run1 run2 C1 C2 (ex_movz64 0#5 (by decide) 0#16)
    (ex_movz64 0#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  exact rem_loop H (g.n / 16 * 16) (g.n % 16) (by omega) (Nat.mod_lt _ (by omega))
    (g.n % 16 - 1) 0 (by omega) w1 w2 W1 W2 Z1 Z2 sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2
    M1 M2
    (by repeat' first
          | exact g1
          | refine Regs.upd ?_ _ _ (by decide))
    (by repeat' first
          | exact g2
          | refine Regs.upd ?_ _ _ (by decide))
    (by repeat' first
          | exact l1
          | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
    (by repeat' first
          | exact l2
          | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
    (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd])

/-- The registers of the block loop, at block `j`. -/
structure Blk (g : G) (j : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  r20 : r 20#5 = g.p
  r22 : r 22#5 = g.p + BitVec.ofNat 64 (g.n / 16 * 16)
  r24 : r 24#5 = BitVec.ofNat 64 (g.n - 16)
  r25 : r 25#5 = g.p + BitVec.ofNat 64 (16 * j)

theorem Blk.upd {j : Nat} {r : BitVec 5 → BitVec 64} (h : Blk g j r) (k : BitVec 5)
    (y : BitVec 64) (a : k ≠ 20#5) (b : k ≠ 22#5) (c : k ≠ 24#5) (d : k ≠ 25#5) :
    Blk g j (AesGcmCtFw.upd r k y) :=
  ⟨by rw [upd_ne _ _ a.symm]; exact h.r20, by rw [upd_ne _ _ b.symm]; exact h.r22,
    by rw [upd_ne _ _ c.symm]; exact h.r24, by rw [upd_ne _ _ d.symm]; exact h.r25⟩

/-- Offset `0xe750`: the 16 bytes of block `j`, `e + 1` to go. -/
theorem byte_loop (H : Hyp g q1 q2) (j : Nat) (hj : 16 * j + 16 ≤ g.n) :
    ∀ (e i : Nat), i + e + 1 = 16 → ∀ (w1 w2 : CV), Wv q1 w1 → Wv q2 w2 → Z w1 → Z w2 →
    ∀ (sb1 sb2 : State), sb1.status = .Running → sb2.status = .Running →
    ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
      (v1 v2 : BitVec 5 → BitVec 128), (P g.pl g.ex).CodeLoaded m1 →
      (P g.pl g.ex).CodeLoaded m2 → Mem g q1 m1 w1 (sv q1) → Mem g q2 m2 w2 (sv q2) →
      Regs g q1 r1 → Regs g q2 r2 → Long g r1 → Long g r2 → Blk g j r1 → Blk g j r2 →
      r1 3#5 = BitVec.ofNat 64 i → r2 3#5 = BitVec.ofNat 64 i →
      (∀ (sb1 sb2 : State), sb1.status = .Running → sb2.status = .Running →
        ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
          (v1 v2 : BitVec 5 → BitVec 128), (P g.pl g.ex).CodeLoaded m1 →
          (P g.pl g.ex).CodeLoaded m2 → ∀ (w1 w2 : CV), Wv q1 w1 → Wv q2 w2 → Z w1 → Z w2 →
          Mem g q1 m1 w1 (sv q1) → Mem g q2 m2 w2 (sv q2) →
          Regs g q1 r1 → Regs g q2 r2 → Long g r1 → Long g r2 → Blk g j r1 → Blk g j r2 →
          ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
            (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe76c) r1 g.T ps1 m1 v1)
            (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe76c) r2 g.T ps2 m2 v2)) →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe750) r1 g.T ps1 m1 v1)
        (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe750) r2 g.T ps2 m2 v2) := by
  intro e
  induction e with
  | zero => ?_
  | succ e ih => ?_
  all_goals
    intro i hi w1 w2 W1 W2 Z1 Z2 sb1 sb2 run1 run2 r1 r2 ps1 ps2 m1 m2 v1 v2 C1 C2 M1 M2 g1 g2
      l1 l2 b1' b2' e31 e32 cont
    have nl := H.nlt
    have B1 := xi_byte M1 i (by rw [W1.wf.X]; omega)
    have B2 := xi_byte M2 i (by rw [W2.wf.X]; omega)
    have I1 := in_rd M1 (16 * j + i) 1 (by rw [H.h1.len]; omega)
    have I2 := in_rd M2 (16 * j + i) 1 (by rw [H.h2.len]; omega)
    refine ga H 0xe750 run1 run2 C1 C2
      (ex_ldrb_reg 4#5 19#5 3#5 (by decide) (by decide) (by decide)
        (by rw [l1.r19, e31]; exact B1.1))
      (ex_ldrb_reg 4#5 19#5 3#5 (by decide) (by decide) (by decide)
        (by rw [l2.r19, e32]; exact B2.1))
      (by simp [leakedValues, evalAddrMode, l1.r19, l2.r19, e31, e32]) fun C1 C2 => ?_
    simp only [pc4, l1.r19, l2.r19, e31, e32, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe754 run1 run2 C1 C2
      (ex_ldrb_reg 5#5 25#5 3#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, b1'.r25, e31, padd]; exact I1))
      (ex_ldrb_reg 5#5 25#5 3#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, b2'.r25, e32, padd]; exact I2))
      (by simp [leakedValues, evalAddrMode, upd, b1'.r25, b2'.r25, e31, e32])
      fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, b1'.r25, b2'.r25, e31, e32,
      mkS_mem] at C1 C2 ⊢
    refine ga H 0xe758 run1 run2 C1 C2
      (ex_eor32 4#5 4#5 5#5 (by decide) (by decide) (by decide))
      (ex_eor32 4#5 4#5 5#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe75c run1 run2 C1 C2
      (ex_strb_reg 4#5 19#5 3#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, l1.r19, e31]; exact B1.2.1))
      (ex_strb_reg 4#5 19#5 3#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, l2.r19, e32]; exact B2.2.1))
      (by simp [leakedValues, evalAddrMode, upd, l1.r19, l2.r19, e31, e32]) fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, l1.r19, l2.r19, e31, e32,
      mkS_mem] at C1 C2 ⊢
    generalize BitVec.truncate 8 (BitVec.zeroExtend 64 (_ ^^^ _ : BitVec 32)) = y1 at C1 ⊢
    generalize BitVec.truncate 8 (BitVec.zeroExtend 64 (_ ^^^ _ : BitVec 32)) = y2 at C2 ⊢
    replace M1 := B1.2.2 y1
    replace M2 := B2.2.2 y2
    generalize m1.write8 (g.c + 64#64 + BitVec.ofNat 64 i) y1 = n1 at M1 C1 ⊢
    generalize m2.write8 (g.c + 64#64 + BitVec.ofNat 64 i) y2 = n2 at M2 C2 ⊢
    replace W1 := W1.setX (w1.X.set i y1) (by rw [List.length_set]; exact W1.wf.X)
    replace W2 := W2.setX (w2.X.set i y2) (by rw [List.length_set]; exact W2.wf.X)
    replace Z1 : Z { w1 with X := w1.X.set i y1 } := Z1.set w1.Y w1.EK0 (w1.X.set i y1)
    replace Z2 : Z { w2 with X := w2.X.set i y2 } := Z2.set w2.Y w2.EK0 (w2.X.set i y2)
    generalize ({ w1 with X := w1.X.set i y1 } : CV) = u1 at M1 W1 Z1
    generalize ({ w2 with X := w2.X.set i y2 } : CV) = u2 at M2 W2 Z2
    refine ga H 0xe760 run1 run2 C1 C2
      (ex_add_imm 3#5 3#5 (by decide) (by decide) 0x001#12)
      (ex_add_imm 3#5 3#5 (by decide) (by decide) 0x001#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e31, e32,
      show (0x001#12).zeroExtend 64 = 1#64 from rfl,
      show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add i 1).symm,
      mkS_mem] at C1 C2 ⊢
    refine ga H 0xe764 run1 run2 C1 C2 (ex_cmp_imm 3#5 (by decide) 0x010#12)
      (ex_cmp_imm 3#5 (by decide) 0x010#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_true,
      show (0x010#12).zeroExtend 64 = BitVec.ofNat 64 16 from rfl, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe768 run1 run2 C1 C2
      (ex_bcond .NE 0xffffffffffffffe8#64) (ex_bcond .NE 0xffffffffffffffe8#64) rfl
      fun C1 C2 => ?_
    simp only [ne_cmp, ne_eq, ofNat_inj (i + 1) 16 (by omega) (by omega), decide_eq_true_eq,
      mkS_mem] at C1 C2 ⊢
    by_cases hcase : ¬ i + 1 = 16
    rotate_left
    · rw [if_neg hcase, pc4]
      exact cont sb1 sb2 run1 run2 _ _ _ _ n1 n2 v1 v2 C1 C2 u1 u2 W1 W2 Z1 Z2 M1 M2
        (by repeat' first
              | exact g1
              | refine Regs.upd ?_ _ _ (by decide))
        (by repeat' first
              | exact g2
              | refine Regs.upd ?_ _ _ (by decide))
        (by repeat' first
              | exact l1
              | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
        (by repeat' first
              | exact l2
              | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
        (by repeat' first
              | exact b1'
              | refine Blk.upd ?_ _ _ (by decide) (by decide) (by decide) (by decide))
        (by repeat' first
              | exact b2'
              | refine Blk.upd ?_ _ _ (by decide) (by decide) (by decide) (by decide))
    rw [if_pos hcase, br_to _ 0xffffffffffffffe8#64 0xe768 0xe750 (by decide)]
  · exfalso; omega
  · exact ih (i + 1) (by omega) u1 u2 W1 W2 Z1 Z2 sb1 sb2 run1 run2 _ _ _ _ n1 n2 v1 v2 C1 C2
      M1 M2
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact l1
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
      (by repeat' first
            | exact l2
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
      (by repeat' first
            | exact b1'
            | refine Blk.upd ?_ _ _ (by decide) (by decide) (by decide) (by decide))
      (by repeat' first
            | exact b2'
            | refine Blk.upd ?_ _ _ (by decide) (by decide) (by decide) (by decide))
      (by simp [upd]) (by simp [upd]) cont

/-- Offset `0xe74c`: the whole blocks, `d + 1` to go. -/
theorem blk_loop (H : Hyp g q1 q2) (hn : 16 ≤ g.n) :
    ∀ (d j : Nat), j + d + 1 = g.n / 16 → ∀ (w1 w2 : CV), Wv q1 w1 → Wv q2 w2 → Z w1 → Z w2 →
    ∀ (sb1 sb2 : State), sb1.status = .Running → sb2.status = .Running →
    ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
      (v1 v2 : BitVec 5 → BitVec 128), (P g.pl g.ex).CodeLoaded m1 →
      (P g.pl g.ex).CodeLoaded m2 → Mem g q1 m1 w1 (sv q1) → Mem g q2 m2 w2 (sv q2) →
      Regs g q1 r1 → Regs g q2 r2 → Long g r1 → Long g r2 → Blk g j r1 → Blk g j r2 →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe74c) r1 g.T ps1 m1 v1)
        (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe74c) r2 g.T ps2 m2 v2) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j hj w1 w2 W1 W2 Z1 Z2 sb1 sb2 run1 run2 r1 r2 ps1 ps2 m1 m2 v1 v2 C1 C2 M1 M2 g1 g2
      l1 l2 b1 b2
    have nl := H.nlt
    refine ga H 0xe74c run1 run2 C1 C2 (ex_movz64 3#5 (by decide) 0#16)
      (ex_movz64 3#5 (by decide) 0#16) rfl fun C1 C2 => ?_
    simp only [pc4, mkS_mem] at C1 C2 ⊢
    refine byte_loop H j (by omega) 15 0 (by omega) w1 w2 W1 W2 Z1 Z2 sb1 sb2 run1 run2 _ _ _ _
      m1 m2 v1 v2 C1 C2 M1 M2
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact l1
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
      (by repeat' first
            | exact l2
            | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide))
      (by repeat' first
            | exact b1
            | refine Blk.upd ?_ _ _ (by decide) (by decide) (by decide) (by decide))
      (by repeat' first
            | exact b2
            | refine Blk.upd ?_ _ _ (by decide) (by decide) (by decide) (by decide))
      (by simp [upd]) (by simp [upd]) ?_
    intro sb1 sb2 run1 run2 r1 r2 ps1 ps2 m1 m2 v1 v2 C1 C2 w1 w2 W1 W2 Z1 Z2 M1 M2 g1 g2 l1
      l2 b1 b2
    have c170 : (0x170#64 : BitVec 64) = 368#64 := rfl
    have F1 := rd_gm M1
    have F2 := rd_gm M2
    have gm1 := W1.gm.trans H.h1.ok.gm
    have gm2 := W2.gm.trans H.h2.ok.gm
    refine ga H 0xe76c run1 run2 C1 C2
      (ex_ldr64_gpr 2#5 26#5 (by decide) (by decide) 0x170#64 (by
        rw [g1.r26, c170]; exact F1.2))
      (ex_ldr64_gpr 2#5 26#5 (by decide) (by decide) 0x170#64 (by
        rw [g2.r26, c170]; exact F2.2))
      (by simp [leakedValues, evalAddrMode, g1.r26, g2.r26]) fun C1 C2 => ?_
    simp only [pc4, g1.r26, g2.r26, c170, F1.1, F2.1, gm1, gm2, mkS_mem] at C1 C2 ⊢
    have enext : g.p + BitVec.ofNat 64 (16 * j) + 16#64 =
        g.p + BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, padd,
        show 16 * j + 16 = 16 * (j + 1) by omega]
    refine ga H 0xe770 run1 run2 C1 C2
      (ex_add_imm 25#5 25#5 (by decide) (by decide) 0x010#12)
      (ex_add_imm 25#5 25#5 (by decide) (by decide) 0x010#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, b1.r25, b2.r25,
      show (0x010#12).zeroExtend 64 = 16#64 from rfl, enext, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe774 run1 run2 C1 C2 (ex_mov 1#5 23#5 (by decide) (by decide))
      (ex_mov 1#5 23#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, l1.r23, l2.r23, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe778 run1 run2 C1 C2 (ex_mov 0#5 19#5 (by decide) (by decide))
      (ex_mov 0#5 19#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, l1.r19, l2.r19, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe77c run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide))
      (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
    refine gmult_at H 0xe780 w1 w2 (sv q1) (sv q2) W1 W2 sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2
      C1 C2 M1 M2 (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
      (by simp [upd]) (by simp [upd]) ?_
    intro f1 f2 z1 z2 lz1 lz2 h1 h2 D1 D2 O1 O2 K1 K2
    have G1 : Regs g q1 f1.regs.regs := Regs.kept (by
      repeat' first
        | exact g1
        | refine Regs.upd ?_ _ _ (by decide)) K1
    have G2 : Regs g q2 f2.regs.regs := Regs.kept (by
      repeat' first
        | exact g2
        | refine Regs.upd ?_ _ _ (by decide)) K2
    have L1 : Long g f1.regs.regs := Long.kept (by
      repeat' first
        | exact l1
        | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide)) K1
    have L2 : Long g f2.regs.regs := Long.kept (by
      repeat' first
        | exact l2
        | refine Long.upd ?_ _ _ (by decide) (by decide) (by decide)) K2
    have B1 : Blk g (j + 1) f1.regs.regs :=
      ⟨by rw [K1 _ (by decide) (by decide)]; simp [upd, b1.r20],
        by rw [K1 _ (by decide) (by decide)]; simp [upd, b1.r22],
        by rw [K1 _ (by decide) (by decide)]; simp [upd, b1.r24],
        by rw [K1 _ (by decide) (by decide)]; simp [upd]⟩
    have B2 : Blk g (j + 1) f2.regs.regs :=
      ⟨by rw [K2 _ (by decide) (by decide)]; simp [upd, b2.r20],
        by rw [K2 _ (by decide) (by decide)]; simp [upd, b2.r22],
        by rw [K2 _ (by decide) (by decide)]; simp [upd, b2.r24],
        by rw [K2 _ (by decide) (by decide)]; simp [upd]⟩
    replace W1 := W1.setX z1 lz1
    replace W2 := W2.setX z2 lz2
    replace Z1 : Z { w1 with X := z1 } := Z1.set w1.Y w1.EK0 z1
    replace Z2 : Z { w2 with X := z2 } := Z2.set w2.Y w2.EK0 z2
    generalize ({ w1 with X := z1 } : CV) = u1 at O1 W1 Z1
    generalize ({ w2 with X := z2 } : CV) = u2 at O2 W2 Z2
    generalize f1.regs.regs = t1 at G1 L1 B1 ⊢
    generalize f2.regs.regs = t2 at G2 L2 B2 ⊢
    generalize f1.mem = o1 at O1 D1 ⊢
    generalize f2.mem = o2 at O2 D2 ⊢
    refine ga H 0xe780 h1 h2 D1 D2 (ex_cmp_reg 22#5 25#5 (by decide) (by decide))
      (ex_cmp_reg 22#5 25#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, B1.r22, B2.r22, B1.r25, B2.r25, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe784 h1 h2 C1 C2
      (ex_bcond .NE 0xffffffffffffffc8#64) (ex_bcond .NE 0xffffffffffffffc8#64) rfl
      fun C1 C2 => ?_
    have hne : (g.p + BitVec.ofNat 64 (g.n / 16 * 16) =
        g.p + BitVec.ofNat 64 (16 * (j + 1))) ↔ j + 1 = g.n / 16 := by
      constructor
      · intro e
        have := (ofNat_inj _ _ (by omega) (by omega)).mp ((BitVec.add_right_inj g.p).mp e)
        omega
      · intro e; rw [show g.n / 16 * 16 = 16 * (j + 1) by omega]
    simp only [ne_cmp, ne_eq, hne, decide_eq_true_eq, mkS_mem] at C1 C2 ⊢
    by_cases hcase : ¬ j + 1 = g.n / 16
    rotate_left
    · rw [if_neg hcase, pc4]
      exact tail H hn u1 u2 W1 W2 Z1 Z2 f1 f2 h1 h2 t1 t2 _ _ o1 o2 _ _ C1 C2 O1 O2 G1 G2 L1 L2
        B1.r20 B2.r20 B1.r24 B2.r24
    rw [if_pos hcase, br_to _ 0xffffffffffffffc8#64 0xe784 0xe74c (by decide)]
  · exfalso; omega
  · exact ih (j + 1) (by omega) u1 u2 W1 W2 Z1 Z2 f1 f2 h1 h2 t1 t2 _ _ o1 o2 _ _ C1 C2 O1 O2
      G1 G2 L1 L2 B1 B2

/-- Offset `0xe718`: an IV that is not 12 bytes long. -/
theorem long_iv (H : Hyp g q1 q2) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (Z1 : Z w1) (Z2 : Z w2) (s1 s2 : Sv)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1 s1) (M2 : Mem g q2 m2 w2 s2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (k1 : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → r1 j = q1.r0 j)
    (k2 : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → r2 j = q2.r0 j)
    (e01 : r1 0#5 = g.c) (e02 : r2 0#5 = g.c) (e11 : r1 1#5 = g.p) (e12 : r2 1#5 = g.p)
    (e21 : r1 2#5 = BitVec.ofNat 64 g.n) (e22 : r2 2#5 = BitVec.ofNat 64 g.n)
    (e201 : r1 20#5 = g.p) (e202 : r2 20#5 = g.p)
    (hv1 : v1 31#5 = 0#128) (hv2 : v2 31#5 = 0#128) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe718) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe718) r2 g.T ps2 m2 v2) := by
  have nl := H.nlt
  -- the saves of `x21`–`x24`
  have sav : ∀ (q : Q) (m : Memory) (w : CV) (s : Sv), Mem g q m w s →
      m.canWrite (g.T + 32#64) 8 = true ∧ m.canWrite (g.T + 40#64) 8 = true ∧
      Mem g q ((m.write64 (g.T + 32#64) (q.r0 21#5)).write64 (g.T + 40#64) (q.r0 22#5)) w
        ⟨q.r0 21#5, q.r0 22#5, s.s4, s.s5⟩ ∧
      ∀ m' : Memory, Mem g q m' w ⟨q.r0 21#5, q.r0 22#5, s.s4, s.s5⟩ →
        m'.canWrite (g.T + 48#64) 8 = true ∧ m'.canWrite (g.T + 56#64) 8 = true ∧
        Mem g q ((m'.write64 (g.T + 48#64) (q.r0 23#5)).write64 (g.T + 56#64) (q.r0 24#5)) w
          (sv q) := by
    intro q m w s M
    have two : ∀ (m : Memory) (a b x y x' y' : BitVec 64) (R : SepProp),
        (m ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ R) → m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
        ((m.write64 a x').write64 b y' ⊨ (a ↦₆₄ x') ∗ (b ↦₆₄ y') ∗ R) :=
      fun m a b x y x' y' R h => two_write h x' y'
    unfold Mem Rest Slots at M
    have T1 := two m (g.T + 32#64) (g.T + 40#64) s.s2 s.s3 (q.r0 21#5) (q.r0 22#5)
      (w.mem g.c ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
        ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
        ((g.T + 48#64) ↦₆₄ s.s4) ∗ ((g.T + 56#64) ↦₆₄ s.s5) ∗
        ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗ ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗ lib.dataInit g.pl ∗
        bytesIn g.ro g.p q.a ∗ bytesIn g.roK g.kp q.ks ∗ q.F)
      (Satisfies.of_eq M (by simp only [sepConj_assoc]; ac_rfl))
    refine ⟨T1.1, T1.2.1, ?_, fun m' M' => ?_⟩
    · unfold Mem Rest Slots
      exact Satisfies.of_eq T1.2.2 (by simp only [sepConj_assoc]; ac_rfl)
    · unfold Mem Rest Slots at M'
      have T2 := two m' (g.T + 48#64) (g.T + 56#64) s.s4 s.s5 (q.r0 23#5) (q.r0 24#5)
        (w.mem g.c ∗ (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
          ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
          ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗
          ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗ ((g.T + 72#64) ↦₆₄ q.r0 26#5) ∗
          lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗ bytesIn g.roK g.kp q.ks ∗ q.F)
        (Satisfies.of_eq M' (by simp only [sepConj_assoc]; ac_rfl))
      refine ⟨T2.1, T2.2.1, ?_⟩
      unfold Mem Rest Slots
      exact Satisfies.of_eq T2.2.2 (by simp only [sepConj_assoc]; ac_rfl)
  have e8 : g.T + 32#64 + 8#64 = g.T + 40#64 := by rw [BitVec.add_assoc]; rfl
  have e9 : g.T + 48#64 + 8#64 = g.T + 56#64 := by rw [BitVec.add_assoc]; rfl
  have S1 := sav q1 m1 w1 s1 M1
  have S2 := sav q2 m2 w2 s2 M2
  refine ga H 0xe718 run1 run2 C1 C2
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S1.1 (by rw [e8]; exact S1.2.1))
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal S2.1 (by rw [e8]; exact S2.2.1))
    rfl fun C1 C2 => ?_
  simp only [pc4, e8, k1 21#5 (by decide) (by decide), k1 22#5 (by decide) (by decide),
    k2 21#5 (by decide) (by decide), k2 22#5 (by decide) (by decide), mkS_mem] at C1 C2 ⊢
  have T1 := S1.2.2.1
  have U1 := S1.2.2.2
  have T2 := S2.2.2.1
  have U2 := S2.2.2.2
  generalize (m1.write64 (g.T + 32#64) (q1.r0 21#5)).write64 (g.T + 40#64) (q1.r0 22#5) = n1
    at T1 C1 ⊢
  generalize (m2.write64 (g.T + 32#64) (q2.r0 21#5)).write64 (g.T + 40#64) (q2.r0 22#5) = n2
    at T2 C2 ⊢
  refine ga H 0xe71c run1 run2 C1 C2
    (ex_add_imm 19#5 0#5 (by decide) (by decide) 0x040#12)
    (ex_add_imm 19#5 0#5 (by decide) (by decide) 0x040#12) rfl fun C1 C2 => ?_
  simp only [pc4, e01, e02, show (0x040#12).zeroExtend 64 = 64#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe720 run1 run2 C1 C2 (ex_mov 21#5 2#5 (by decide) (by decide))
    (ex_mov 21#5 2#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e21, e22, mkS_mem] at C1 C2 ⊢
  have V1 := U1 n1 T1
  have V2 := U2 n2 T2
  refine ga H 0xe724 run1 run2 C1 C2
    (ex_stp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal V1.1 (by rw [e9]; exact V1.2.1))
    (ex_stp64_sp 23#5 24#5 (by decide) (by decide) 0x30#64 H.Tal V2.1 (by rw [e9]; exact V2.2.1))
    rfl fun C1 C2 => ?_
  simp only [pc4, e9, upd_apply, BitVec.reduceEq, if_false,
    k1 23#5 (by decide) (by decide), k1 24#5 (by decide) (by decide),
    k2 23#5 (by decide) (by decide), k2 24#5 (by decide) (by decide), mkS_mem] at C1 C2 ⊢
  have X1 := V1.2.2
  have X2 := V2.2.2
  generalize (n1.write64 (g.T + 48#64) (q1.r0 23#5)).write64 (g.T + 56#64) (q1.r0 24#5) = o1
    at X1 C1 ⊢
  generalize (n2.write64 (g.T + 48#64) (q2.r0 23#5)).write64 (g.T + 56#64) (q2.r0 24#5) = o2
    at X2 C2 ⊢
  have c40 : (0x40#64 : BitVec 64) = 64#64 := rfl
  have a1 := wr_Xq X1 W1.wf.X (v1 31#5)
  have a2 := wr_Xq X2 W2.wf.X (v2 31#5)
  refine ga H 0xe728 run1 run2 C1 C2
    (ex_strq_off 31#5 0#5 (by decide) 0x40#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, e01, c40]; exact a1.1))
    (ex_strq_off 31#5 0#5 (by decide) 0x40#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, e02, c40]; exact a2.1))
    (by simp [leakedValues, evalAddrMode, upd, e01, e02]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e01, e02, c40, mkS_mem] at C1 C2 ⊢
  have Y1 := a1.2
  have Y2 := a2.2
  generalize o1.write128 (g.c + 64#64) (v1 31#5) = h1 at Y1 C1 ⊢
  generalize o2.write128 (g.c + 64#64) (v2 31#5) = h2 at Y2 C2 ⊢
  replace W1 := W1.setX (leBytes 16 (v1 31#5)) (leBytes_length _ _)
  replace W2 := W2.setX (leBytes 16 (v2 31#5)) (leBytes_length _ _)
  replace Z1 : Z { w1 with X := leBytes 16 (v1 31#5) } := Z1.set w1.Y w1.EK0 _
  replace Z2 : Z { w2 with X := leBytes 16 (v2 31#5) } := Z2.set w2.Y w2.EK0 _
  generalize ({ w1 with X := leBytes 16 (v1 31#5) } : CV) = u1 at Y1 W1 Z1
  generalize ({ w2 with X := leBytes 16 (v2 31#5) } : CV) = u2 at Y2 W2 Z2
  refine ga H 0xe72c run1 run2 C1 C2 (ex_cmp_imm 2#5 (by decide) 0x00f#12)
    (ex_cmp_imm 2#5 (by decide) 0x00f#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e21, e22,
    show (0x00f#12).zeroExtend 64 = 15#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe730 run1 run2 C1 C2 (ex_bcond .LS 0x148#64) (ex_bcond .LS 0x148#64) rfl
    fun C1 C2 => ?_
  have hn : (BitVec.ofNat 64 g.n).toNat = g.n := by rw [BitVec.toNat_ofNat]; omega
  simp only [ls_cmp, hn, mkS_mem] at C1 C2 ⊢
  by_cases hs : g.n ≤ 15
  · rw [if_pos hs, br_to _ 0x148#64 0xe730 0xe878 (by decide)]
    refine ga H 0xe878 run1 run2 C1 C2 (ex_mov 3#5 2#5 (by decide) (by decide))
      (ex_mov 3#5 2#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e21, e22, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe87c run1 run2 C1 C2
      (ex_add_imm 23#5 0#5 (by decide) (by decide) 0x060#12)
      (ex_add_imm 23#5 0#5 (by decide) (by decide) 0x060#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e01, e02,
      show (0x060#12).zeroExtend 64 = 96#64 from rfl, mkS_mem] at C1 C2 ⊢
    refine ga H 0xe880 run1 run2 C1 C2 (ex_cbz 3#5 (by decide) 0xffffffffffffff4c#64)
      (ex_cbz 3#5 (by decide) 0xffffffffffffff4c#64) rfl fun C1 C2 => ?_
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ofNat_ne0 g.n nl,
      mkS_mem] at C1 C2 ⊢
    by_cases h0 : g.n = 0
    · rw [if_pos h0, br_to _ 0xffffffffffffff4c#64 0xe880 0xe7cc (by decide)]
      exact mid H u1 u2 W1 W2 Z1 Z2 sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 Y1 Y2
        (by repeat' first
              | exact g1
              | refine Regs.upd ?_ _ _ (by decide))
        (by repeat' first
              | exact g2
              | refine Regs.upd ?_ _ _ (by decide))
        ⟨by simp [upd], by simp [upd], by simp [upd]⟩
        ⟨by simp [upd], by simp [upd], by simp [upd]⟩
    rw [if_neg h0, pc4]
    refine ga H 0xe884 run1 run2 C1 C2 (ex_b 0xffffffffffffff18#64)
      (ex_b 0xffffffffffffff18#64) rfl fun C1 C2 => ?_
    rw [br_to _ 0xffffffffffffff18#64 0xe884 0xe79c (by decide)]
    refine ga H 0xe79c run1 run2 C1 C2 (ex_movz64 0#5 (by decide) 0#16)
      (ex_movz64 0#5 (by decide) 0#16) rfl fun C1 C2 => ?_
    simp only [pc4, mkS_mem] at C1 C2 ⊢
    exact rem_loop H 0 g.n (by omega) (by omega) (g.n - 1) 0 (by omega) u1 u2 W1 W2 Z1 Z2
      sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 Y1 Y2
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      ⟨by simp [upd], by simp [upd], by simp [upd]⟩
      ⟨by simp [upd], by simp [upd], by simp [upd]⟩
      (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd, e201])
      (by simp [upd, e202])
  rw [if_neg hs, pc4]
  have hn16 : 16 ≤ g.n := by omega
  have esub : BitVec.ofNat 64 g.n - 16#64 = BitVec.ofNat 64 (g.n - 16) := by
    rw [show BitVec.ofNat 64 g.n = BitVec.ofNat 64 (g.n - 16) + 16#64 by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      congr 1; omega]
    exact BitVec.add_sub_cancel _ _
  have em : BitVec.ofNat 64 (g.n - 16) &&& 0xfffffffffffffff0#64 =
      BitVec.ofNat 64 ((g.n - 16) / 16 * 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [and_f0, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e22' : g.p + (BitVec.ofNat 64 ((g.n - 16) / 16 * 16) + 16#64) =
      g.p + BitVec.ofNat 64 (g.n / 16 * 16) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
      show (g.n - 16) / 16 * 16 + 16 = g.n / 16 * 16 by omega]
  refine ga H 0xe734 run1 run2 C1 C2
    (ex_sub_imm 24#5 2#5 (by decide) (by decide) 0x010#12)
    (ex_sub_imm 24#5 2#5 (by decide) (by decide) 0x010#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e21, e22,
    show (0x010#12).zeroExtend 64 = 16#64 from rfl, esub, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe738 run1 run2 C1 C2 (ex_mov 25#5 1#5 (by decide) (by decide))
    (ex_mov 25#5 1#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e11, e12, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe73c run1 run2 C1 C2
    (ex_and_imm 22#5 24#5 (by decide) (by decide) 0xfffffffffffffff0#64)
    (ex_and_imm 22#5 24#5 (by decide) (by decide) 0xfffffffffffffff0#64) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, em, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe740 run1 run2 C1 C2
    (ex_add_imm 23#5 0#5 (by decide) (by decide) 0x060#12)
    (ex_add_imm 23#5 0#5 (by decide) (by decide) 0x060#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e01, e02,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe744 run1 run2 C1 C2
    (ex_add_imm 22#5 22#5 (by decide) (by decide) 0x010#12)
    (ex_add_imm 22#5 22#5 (by decide) (by decide) 0x010#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true,
    show (0x010#12).zeroExtend 64 = 16#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe748 run1 run2 C1 C2
    (ex_add_shift0 22#5 1#5 22#5 (by decide) (by decide) (by decide))
    (ex_add_shift0 22#5 1#5 22#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e11, e12, e22',
    mkS_mem] at C1 C2 ⊢
  exact blk_loop H hn16 (g.n / 16 - 1) 0 (by omega) u1 u2 W1 W2 Z1 Z2
    sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 Y1 Y2
    (by repeat' first
          | exact g1
          | refine Regs.upd ?_ _ _ (by decide))
    (by repeat' first
          | exact g2
          | refine Regs.upd ?_ _ _ (by decide))
    ⟨by simp [upd], by simp [upd], by simp [upd]⟩
    ⟨by simp [upd], by simp [upd], by simp [upd]⟩
    ⟨by simp [upd, e201], by simp [upd], by simp [upd], by simp [upd]⟩
    ⟨by simp [upd, e202], by simp [upd], by simp [upd], by simp [upd]⟩

/-- Offset `0xe85c`: a 12-byte IV. -/
theorem iv12 (H : Hyp g q1 q2) (h12 : g.n = 12) (w1 w2 : CV) (W1 : Wv q1 w1) (W2 : Wv q2 w2)
    (Z1 : Z w1) (Z2 : Z w2) (s1 s2 : Sv)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (M1 : Mem g q1 m1 w1 s1) (M2 : Mem g q2 m2 w2 s2)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (k1 : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → r1 j = q1.r0 j)
    (k2 : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → r2 j = q2.r0 j)
    (e201 : r1 20#5 = g.p) (e202 : r2 20#5 = g.p) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe85c) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe85c) r2 g.T ps2 m2 v2) := by
  have z : g.p + BitVec.ofNat 64 0 = g.p := BitVec.add_zero _
  have Z0 : ∀ x : BitVec 64, x + 0#64 = x := BitVec.add_zero
  have I10 : m1.canRead g.p 8 = true := by
    have := in_rd M1 0 8 (by rw [H.h1.len]; omega); rwa [z] at this
  have I20 : m2.canRead g.p 8 = true := by
    have := in_rd M2 0 8 (by rw [H.h2.len]; omega); rwa [z] at this
  have I18 : m1.canRead (g.p + 8#64) 4 = true := in_rd M1 8 4 (by rw [H.h1.len]; omega)
  have I28 : m2.canRead (g.p + 8#64) 4 = true := in_rd M2 8 4 (by rw [H.h2.len]; omega)
  refine ga H 0xe85c run1 run2 C1 C2
    (ex_ldr64_gpr 2#5 20#5 (by decide) (by decide) 0#64 (by rw [e201, Z0]; exact I10))
    (ex_ldr64_gpr 2#5 20#5 (by decide) (by decide) 0#64 (by rw [e202, Z0]; exact I20))
    (by simp [leakedValues, evalAddrMode, e201, e202]) fun C1 C2 => ?_
  simp only [pc4, e201, e202, Z0, mkS_mem] at C1 C2 ⊢
  generalize m1.read64 g.p = a1
  generalize m2.read64 g.p = a2
  refine ga H 0xe860 run1 run2 C1 C2 (ex_movz32_hw 1#5 (by decide) 0x0100#16 16)
    (ex_movz32_hw 1#5 (by decide) 0x0100#16 16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe864 run1 run2 C1 C2
    (ex_ldrw 0#5 20#5 (by decide) (by decide) 0x8#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, e201]; exact I18))
    (ex_ldrw 0#5 20#5 (by decide) (by decide) 0x8#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, e202]; exact I28))
    (by simp [leakedValues, evalAddrMode, upd, e201, e202]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e201, e202, mkS_mem] at C1 C2 ⊢
  generalize BitVec.zeroExtend 64 (m1.read32 (g.p + 8#64)) = b1
  generalize BitVec.zeroExtend 64 (m2.read32 (g.p + 8#64)) = b2
  refine ga H 0xe868 run1 run2 C1 C2 (ex_movz32' 19#5 (by decide) 0x0002#16)
    (ex_movz32' 19#5 (by decide) 0x0002#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  have A1 := wr_Y8 M1 W1.wf.Y a1
  have A2 := wr_Y8 M2 W2.wf.Y a2
  -- str x2, [x26]
  refine ga H 0xe86c run1 run2 C1 C2
    (ex_str64_gpr 2#5 26#5 (by decide) (by decide) 0#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r26, Z0]; exact A1.1))
    (ex_str64_gpr 2#5 26#5 (by decide) (by decide) 0#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r26, Z0]; exact A2.1))
    (by simp [leakedValues, evalAddrMode, upd, g1.r26, g2.r26]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, g1.r26, g2.r26, Z0,
    mkS_mem] at C1 C2 ⊢
  obtain ⟨_, y1, ly1, N1⟩ := A1
  obtain ⟨_, y2, ly2, N2⟩ := A2
  generalize m1.write64 g.c a1 = n1 at N1 C1 ⊢
  generalize m2.write64 g.c a2 = n2 at N2 C2 ⊢
  replace W1 := W1.setY y1 ly1
  replace W2 := W2.setY y2 ly2
  replace Z1 : Z { w1 with Y := y1 } := Z1.set y1 w1.EK0 w1.X
  replace Z2 : Z { w2 with Y := y2 } := Z2.set y2 w2.EK0 w2.X
  generalize ({ w1 with Y := y1 } : CV) = u1 at N1 W1 Z1
  generalize ({ w2 with Y := y2 } : CV) = u2 at N2 W2 Z2
  have c8 : (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have c12 : g.c + BitVec.ofNat 64 8 + 4#64 = g.c + BitVec.ofNat 64 12 := by
    rw [BitVec.add_assoc]; rfl
  have two : ∀ (q : Q) (m : Memory) (w : CV) (s : Sv) (x y : BitVec 32), Wv q w →
      Mem g q m w s → m.canWrite (g.c + BitVec.ofNat 64 8) 4 = true ∧
      (m.write32 (g.c + BitVec.ofNat 64 8) x).canWrite (g.c + BitVec.ofNat 64 12) 4 = true ∧
      ∃ z : List (BitVec 8), z.length = 16 ∧
        Mem g q ((m.write32 (g.c + BitVec.ofNat 64 8) x).write32 (g.c + BitVec.ofNat 64 12) y)
          { w with Y := z } s := by
    intro q m w s x y W M
    obtain ⟨c1, z1, lz1, M1⟩ := wr_Y4 M W.wf.Y 8 (by omega) x
    obtain ⟨c2, z2, lz2, M2⟩ := wr_Y4 M1 lz1 12 (by omega) y
    exact ⟨c1, c2, z2, lz2, M2⟩
  have c2w : ∀ (m : Memory) (x : BitVec 32),
      m.canWrite (g.c + BitVec.ofNat 64 12) 4 = m.canWrite (g.c + BitVec.ofNat 64 12) 4 :=
    fun _ _ => rfl
  have B1 := two q1 n1 u1 s1 ((b1).truncate 32) ((BitVec.zeroExtend 64
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (0x0100#16) <<< 16))).truncate 32) W1 N1
  have B2 := two q2 n2 u2 s2 ((b2).truncate 32) ((BitVec.zeroExtend 64
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (0x0100#16) <<< 16))).truncate 32) W2 N2
  have cw1 : n1.canWrite (g.c + BitVec.ofNat 64 12) 4 = true :=
    (wr_Y4 N1 W1.wf.Y 12 (by omega) 0#32).1
  have cw2 : n2.canWrite (g.c + BitVec.ofNat 64 12) 4 = true :=
    (wr_Y4 N2 W2.wf.Y 12 (by omega) 0#32).1
  -- stp w0, w1, [x26, #8]
  refine ga H 0xe870 run1 run2 C1 C2
    (ex_stpw 0#5 1#5 26#5 (by decide) (by decide) (by decide) 0x8#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g1.r26, c8]; exact B1.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g1.r26, c8, c12]; exact cw1))
    (ex_stpw 0#5 1#5 26#5 (by decide) (by decide) (by decide) 0x8#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g2.r26, c8]; exact B2.1)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, g2.r26, c8, c12]; exact cw2))
    (by simp [leakedValues, evalAddrMode, upd, g1.r26, g2.r26]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, g1.r26, g2.r26, c8, c12,
    mkS_mem] at C1 C2 ⊢
  obtain ⟨_, _, z1, lz1, O1⟩ := B1
  obtain ⟨_, _, z2, lz2, O2⟩ := B2
  generalize (n1.write32 (g.c + BitVec.ofNat 64 8) _).write32 (g.c + BitVec.ofNat 64 12) _ = o1
    at O1 C1 ⊢
  generalize (n2.write32 (g.c + BitVec.ofNat 64 8) _).write32 (g.c + BitVec.ofNat 64 12) _ = o2
    at O2 C2 ⊢
  refine ga H 0xe874 run1 run2 C1 C2 (ex_b 0xffffffffffffff98#64)
    (ex_b 0xffffffffffffff98#64) rfl fun C1 C2 => ?_
  rw [br_to _ 0xffffffffffffff98#64 0xe874 0xe80c (by decide)]
  have keep : ∀ (j : BitVec 5), 21 ≤ j.toNat → j.toNat < 25 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 19#5 := by
    intro j a b
    have ne : ∀ i : BitVec 5, i.toNat < 21 ∨ 25 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    exact ⟨ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide)⟩
  exact fin H _ _ s1 s2 (W1.setY z1 lz1) (W2.setY z2 lz2) (Z1.set z1 u1.EK0 u1.X)
    (Z2.set z2 u2.EK0 u2.X) sb1 sb2 run1 run2 _ _ _ _ o1 o2 v1 v2 C1 C2 O1 O2
    (by repeat' first
          | exact g1
          | refine Regs.upd ?_ _ _ (by decide))
    (by repeat' first
          | exact g2
          | refine Regs.upd ?_ _ _ (by decide))
    (fun j a b => by
      obtain ⟨n0, n1', n2', n19⟩ := keep j a b
      simp only [upd_apply, n0, n1', n2', n19, if_false]
      exact k1 j a b)
    (fun j a b => by
      obtain ⟨n0, n1', n2', n19⟩ := keep j a b
      simp only [upd_apply, n0, n1', n2', n19, if_false]
      exact k2 j a b)

/-- The context after the two stores of the entry. -/
def zeroed (v : CV) : CV :=
  { v with L := (0#128).extractLsb' 0 64
           M := (0#128).extractLsb' 64 64
           mres := [0, 0, 0, 0]
           ares := [0, 0, 0, 0] }

theorem zeroed_ok {q : Q} {v : CV} (h : v.WF) (e : q.v = v) :
    Wv q (zeroed v) ∧ Z (zeroed v) := by
  subst e
  exact ⟨⟨⟨h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR, h.gi, rfl, rfl, h.Xn⟩, rfl, rfl, rfl, rfl,
    rfl, rfl⟩, ⟨show (0#128).extractLsb' 0 64 = 0#64 by decide,
    show (0#128).extractLsb' 64 64 = 0#64 by decide, rfl, rfl⟩⟩

/-- One run at the entry. -/
theorem side {pl : Placement} {c : State} {kp : BitVec 64} {cb ks a : List (BitVec 8)}
    {roK ro : Bool} {F : SepProp}
    (hm : c.mem ⊨ gcmBytesPre 80 pl ((kp, cb, roK, ks), ro, a) c ∗ lib.dataInit pl ∗ F) :
    (c.readReg64 .x2).toNat = a.length ∧ KsOk ks ∧
    ∃ (v : CV) (o : Nat → BitVec 64), v.Ok pl kp ∧ cb = v.list ∧
      (c.mem ⊨ v.mem (c.readReg64 .x0) ∗
        (((c.sp - 80#64) ↦₆₄ o 0) ∗ ((c.sp - 72#64) ↦₆₄ o 1) ∗ ((c.sp - 64#64) ↦₆₄ o 2) ∗
        ((c.sp - 56#64) ↦₆₄ o 3) ∗ ((c.sp - 48#64) ↦₆₄ o 4) ∗ ((c.sp - 40#64) ↦₆₄ o 5) ∗
        ((c.sp - 32#64) ↦₆₄ o 6) ∗ ((c.sp - 24#64) ↦₆₄ o 7) ∗ ((c.sp - 16#64) ↦₆₄ o 8) ∗
        ((c.sp - 8#64) ↦₆₄ o 9)) ∗ lib.dataInit pl ∗
        bytesIn ro (c.readReg64 .x1) a ∗ bytesIn roK kp ks ∗ F) := by
  unfold gcmBytesPre gcmCtx at hm
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨hlen, hm⟩ := hm
  rw [sat_pure_sep] at hm
  obtain ⟨⟨hC, hK⟩, hm⟩ := hm
  obtain ⟨v, hv, rfl⟩ := CV.of_ctx hC
  rw [CV.mem_eq hv.wf, region_frame c 80 rfl (by omega) (by omega), frame80] at hm
  have hm2 : c.mem ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ∃∗ v8 : BitVec 64, ∃∗ v9 : BitVec 64,
      ((c.sp - 80#64) ↦₆₄ v0) ∗ ((c.sp - 72#64) ↦₆₄ v1) ∗ ((c.sp - 64#64) ↦₆₄ v2) ∗
      ((c.sp - 56#64) ↦₆₄ v3) ∗ ((c.sp - 48#64) ↦₆₄ v4) ∗ ((c.sp - 40#64) ↦₆₄ v5) ∗
      ((c.sp - 32#64) ↦₆₄ v6) ∗ ((c.sp - 24#64) ↦₆₄ v7) ∗ ((c.sp - 16#64) ↦₆₄ v8) ∗
      ((c.sp - 8#64) ↦₆₄ v9)) ∗
      (v.mem (c.readReg64 .x0) ∗ lib.dataInit pl ∗ bytesIn ro (c.readReg64 .x1) a ∗
        bytesIn roK kp ks ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, hm2⟩ := hm2
  refine ⟨hlen, hK, v, fun i => [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9].getD i 0#64, hv, rfl,
    Satisfies.of_eq hm2 ?_⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ac_rfl

theorem setiv_call {pl : Placement} {ex : String → Option (State → State)} (hEnv : EnvOk pl ex) :
    CallCT pl ex (pl.base + BitVec.ofNat 64 0xe6e8) 3 (gcmBytesPre 80) gcmBytesPub
      (gcmBytesPost 80 pl) := by
  intro stop1 stop2 hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨⟨kp, cb1, roK, ks1⟩, ro, a1⟩ := x1
  obtain ⟨⟨kp2, cb2, roK2, ks2⟩, ro2, a2⟩ := x2
  obtain ⟨⟨hkp, hcpub, hroK, hrounds⟩, hro⟩ := hpub
  subst hkp hroK hro
  have hP := placeable hEnv
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  have S1 := side hm1
  have S2 := side hm2
  obtain ⟨hl1, hK1, V1, o1, hv1, rfl, W1⟩ := S1
  obtain ⟨hl2, hK2, V2, o2, hv2, rfl, W2⟩ := S2
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a11 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have a22 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  have e10 : c1.readReg64 .x0 = c1.regs.regs 0#5 := rfl
  have e20 : c2.readReg64 .x0 = c1.regs.regs 0#5 := a0
  have e11 : c1.readReg64 .x1 = c1.regs.regs 1#5 := rfl
  have e21 : c2.readReg64 .x1 = c1.regs.regs 1#5 := a11
  have e12 : c1.readReg64 .x2 = c1.regs.regs 2#5 := rfl
  have e22 : c2.readReg64 .x2 = c1.regs.regs 2#5 := a22
  have hn : a2.length = a1.length := by rw [← hl2, ← hl1, e12, e22]
  have hx2 : c1.regs.regs 2#5 = BitVec.ofNat 64 a1.length := by
    rw [← hl1, e12, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨_, _, _, _, _, _, _, _⟩ := CV.pub_inj hv1.wf hv2.wf hcpub
  let g : G := ⟨pl, ex, stop1, stop2, c1.regs.regs 0#5, c1.regs.regs 1#5, c1.sp, a1.length, kp,
    roK, ro⟩
  let q1 : Q := ⟨c1, V1, a1, ks1, F1⟩
  let q2 : Q := ⟨c2, V2, a2, ks2, F2⟩
  have H : Hyp g q1 q2 := by
    refine ⟨hEnv, hc, ⟨hv1, rfl, hK1, rfl, rfl, rfl, hx2⟩,
      ⟨hv2, hn, hK2, hsp.symm, a0, a11, a22.trans hx2⟩,
      (show a1.length < 2 ^ 64 by rw [← hl1]; exact (c1.readReg64 .x2).isLt), hal, hrounds, ?_⟩
    intro f1 f2 cb1 cb2 R1 R2 k1 k2 kp' P1 P2
    refine hk f1 f2 R1 R2 ⟨cb1, cb2, k1, k2, kp', ?_, ?_⟩
    · show Returns pl (gcmCtx pl (c1.readReg64 .x0) (kp, cb1, roK, ks1) ∗
        bytesIn ro (c1.readReg64 .x1) a1 ∗ stackFrame c1 80) F1 f1
      exact P1
    · show Returns pl (gcmCtx pl (c2.readReg64 .x0) (kp, cb2, roK, ks2) ∗
        bytesIn ro (c2.readReg64 .x1) a2 ∗ stackFrame c2 80) F2 f2
      rw [e20, e21]; exact P2
  rw [← mkS_self c1, ← mkS_self c2, hpc1, hpc2, ← hsp]
  have eneg : c1.sp + 0xffffffffffffffb0#64 = g.T :=
    (show c1.sp - 80#64 = c1.sp + 0xffffffffffffffb0#64 by
      rw [BitVec.sub_eq_add_neg]; rfl).symm
  have t : ∀ (a b : BitVec 64), b + a = 80#64 → g.T + a = c1.sp - b :=
    fun a b h => sub_add_off c1.sp 80#64 a b h
  have t8 : g.T + 8#64 = c1.sp - 72#64 := t 8#64 72#64 (by decide)
  have t16 : g.T + 16#64 = c1.sp - 64#64 := t 16#64 64#64 (by decide)
  have t24 : g.T + 24#64 = c1.sp - 56#64 := t 24#64 56#64 (by decide)
  have t32 : g.T + 32#64 = c1.sp - 48#64 := t 32#64 48#64 (by decide)
  have t40 : g.T + 40#64 = c1.sp - 40#64 := t 40#64 40#64 (by decide)
  have t48 : g.T + 48#64 = c1.sp - 32#64 := t 48#64 32#64 (by decide)
  have t56 : g.T + 56#64 = c1.sp - 24#64 := t 56#64 24#64 (by decide)
  have t64 : g.T + 64#64 = c1.sp - 16#64 := t 64#64 16#64 (by decide)
  have t72 : g.T + 72#64 = c1.sp - 8#64 := t 72#64 8#64 (by decide)
  rw [← hsp] at W2
  rw [e20, e21] at W2
  rw [e10, e11] at W1
  -- the six saves
  have saves : ∀ (q : Q) (m : Memory) (o : Nat → BitVec 64),
      (m ⊨ q.v.mem g.c ∗
        (((c1.sp - 80#64) ↦₆₄ o 0) ∗ ((c1.sp - 72#64) ↦₆₄ o 1) ∗ ((c1.sp - 64#64) ↦₆₄ o 2) ∗
        ((c1.sp - 56#64) ↦₆₄ o 3) ∗ ((c1.sp - 48#64) ↦₆₄ o 4) ∗ ((c1.sp - 40#64) ↦₆₄ o 5) ∗
        ((c1.sp - 32#64) ↦₆₄ o 6) ∗ ((c1.sp - 24#64) ↦₆₄ o 7) ∗ ((c1.sp - 16#64) ↦₆₄ o 8) ∗
        ((c1.sp - 8#64) ↦₆₄ o 9)) ∗ lib.dataInit g.pl ∗
        bytesIn g.ro g.p q.a ∗ bytesIn g.roK g.kp q.ks ∗ q.F) →
      m.canWrite g.T 8 = true ∧ m.canWrite (g.T + 8#64) 8 = true ∧
      m.canWrite (g.T + 16#64) 8 = true ∧ m.canWrite (g.T + 24#64) 8 = true ∧
      m.canWrite (g.T + 64#64) 8 = true ∧ m.canWrite (g.T + 72#64) 8 = true ∧
      Mem g q ((((((m.write64 g.T (q.r0 29#5)).write64 (g.T + 8#64) (q.r0 30#5)).write64
        (g.T + 16#64) (q.r0 19#5)).write64 (g.T + 24#64) (q.r0 20#5)).write64 (g.T + 64#64)
        (q.r0 25#5)).write64 (g.T + 72#64) (q.r0 26#5)) q.v ⟨o 4, o 5, o 6, o 7⟩ := by
    intro q m o M
    have M0 : m ⊨ (g.T ↦₆₄ o 0) ∗ ((g.T + 8#64) ↦₆₄ o 1) ∗ ((g.T + 16#64) ↦₆₄ o 2) ∗
        ((g.T + 24#64) ↦₆₄ o 3) ∗ ((g.T + 64#64) ↦₆₄ o 8) ∗ ((g.T + 72#64) ↦₆₄ o 9) ∗
        (q.v.mem g.c ∗ ((g.T + 32#64) ↦₆₄ o 4) ∗ ((g.T + 40#64) ↦₆₄ o 5) ∗
        ((g.T + 48#64) ↦₆₄ o 6) ∗ ((g.T + 56#64) ↦₆₄ o 7) ∗ lib.dataInit g.pl ∗
        bytesIn g.ro g.p q.a ∗ bytesIn g.roK g.kp q.ks ∗ q.F) := by
      rw [t8, t16, t24, t32, t40, t48, t56, t64, t72, show g.T = c1.sp - 80#64 from rfl]
      exact Satisfies.of_eq M (by simp only [sepConj_assoc]; ac_rfl)
    obtain ⟨R, hR⟩ : ∃ R : SepProp, R = (q.v.mem g.c ∗ ((g.T + 32#64) ↦₆₄ o 4) ∗
        ((g.T + 40#64) ↦₆₄ o 5) ∗ ((g.T + 48#64) ↦₆₄ o 6) ∗ ((g.T + 56#64) ↦₆₄ o 7) ∗
        lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗ bytesIn g.roK g.kp q.ks ∗ q.F) := ⟨_, rfl⟩
    rw [← hR] at M0
    have cw : ∀ (x w : BitVec 64) (R : SepProp), (m ⊨ (x ↦₆₄ w) ∗ R) → m.canWrite x 8 = true :=
      fun x w R h => (sat64_read h).2.2
    have c0 := cw _ _ _ M0
    have c8 := cw (g.T + 8#64) (o 1) ((g.T ↦₆₄ o 0) ∗ ((g.T + 16#64) ↦₆₄ o 2) ∗
      ((g.T + 24#64) ↦₆₄ o 3) ∗ ((g.T + 64#64) ↦₆₄ o 8) ∗ ((g.T + 72#64) ↦₆₄ o 9) ∗ R)
      (Satisfies.of_eq M0 (by ac_rfl))
    have c16 := cw (g.T + 16#64) (o 2) ((g.T ↦₆₄ o 0) ∗ ((g.T + 8#64) ↦₆₄ o 1) ∗
      ((g.T + 24#64) ↦₆₄ o 3) ∗ ((g.T + 64#64) ↦₆₄ o 8) ∗ ((g.T + 72#64) ↦₆₄ o 9) ∗ R)
      (Satisfies.of_eq M0 (by ac_rfl))
    have c24 := cw (g.T + 24#64) (o 3) ((g.T ↦₆₄ o 0) ∗ ((g.T + 8#64) ↦₆₄ o 1) ∗
      ((g.T + 16#64) ↦₆₄ o 2) ∗ ((g.T + 64#64) ↦₆₄ o 8) ∗ ((g.T + 72#64) ↦₆₄ o 9) ∗ R)
      (Satisfies.of_eq M0 (by ac_rfl))
    have c64 := cw (g.T + 64#64) (o 8) ((g.T ↦₆₄ o 0) ∗ ((g.T + 8#64) ↦₆₄ o 1) ∗
      ((g.T + 16#64) ↦₆₄ o 2) ∗ ((g.T + 24#64) ↦₆₄ o 3) ∗ ((g.T + 72#64) ↦₆₄ o 9) ∗ R)
      (Satisfies.of_eq M0 (by ac_rfl))
    have c72 := cw (g.T + 72#64) (o 9) ((g.T ↦₆₄ o 0) ∗ ((g.T + 8#64) ↦₆₄ o 1) ∗
      ((g.T + 16#64) ↦₆₄ o 2) ∗ ((g.T + 24#64) ↦₆₄ o 3) ∗ ((g.T + 64#64) ↦₆₄ o 8) ∗ R)
      (Satisfies.of_eq M0 (by ac_rfl))
    refine ⟨c0, c8, c16, c24, c64, c72, ?_⟩
    have n0 := sat64_write M0 (q.r0 29#5)
    have n1 := sat64_write (a := g.T + 8#64) (v := o 1) (F := (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 16#64) ↦₆₄ o 2) ∗ ((g.T + 24#64) ↦₆₄ o 3) ∗ ((g.T + 64#64) ↦₆₄ o 8) ∗
      ((g.T + 72#64) ↦₆₄ o 9) ∗ R) (Satisfies.of_eq n0 (by ac_rfl)) (q.r0 30#5)
    have n2 := sat64_write (a := g.T + 16#64) (v := o 2) (F := (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 24#64) ↦₆₄ o 3) ∗ ((g.T + 64#64) ↦₆₄ o 8) ∗
      ((g.T + 72#64) ↦₆₄ o 9) ∗ R) (Satisfies.of_eq n1 (by ac_rfl)) (q.r0 19#5)
    have n3 := sat64_write (a := g.T + 24#64) (v := o 3) (F := (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 64#64) ↦₆₄ o 8) ∗ ((g.T + 72#64) ↦₆₄ o 9) ∗ R)
      (Satisfies.of_eq n2 (by ac_rfl)) (q.r0 20#5)
    have n4 := sat64_write (a := g.T + 64#64) (v := o 8) (F := (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 72#64) ↦₆₄ o 9) ∗ R)
      (Satisfies.of_eq n3 (by ac_rfl)) (q.r0 25#5)
    have n5 := sat64_write (a := g.T + 72#64) (v := o 9) (F := (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 64#64) ↦₆₄ q.r0 25#5) ∗ R)
      (Satisfies.of_eq n4 (by ac_rfl)) (q.r0 26#5)
    unfold Mem Rest Slots
    refine Satisfies.of_eq n5 ?_
    rw [hR]
    simp only [sepConj_assoc]; ac_rfl
  have P1 := saves q1 c1.mem o1 W1
  have P2 := saves q2 c2.mem o2 W2
  clear W1 W2 saves
  have e20r : q2.r0 = c2.regs.regs := rfl
  have e10r : q1.r0 = c1.regs.regs := rfl
  rw [e10r] at P1
  rw [e20r] at P2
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
  refine ga H 0xe6e8 hrun1 hrun2 hCL1 hCL2 (ex_hint _) (ex_hint _) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe6ec hrun1 hrun2 C1 C2 ex_movi0 ex_movi0 rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe6f0 hrun1 hrun2 C1 C2
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffb0#64 hal
      (by rw [eneg]; exact P1.1) (by rw [eneg]; exact P1.2.1))
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffb0#64 hal
      (by rw [eneg]; exact P2.1) (by rw [eneg]; exact P2.2.1)) rfl fun C1 C2 => ?_
  simp only [pc4, eneg, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe6f4 hrun1 hrun2 C1 C2 (ex_add_gpr_sp 29#5 (by decide) 0#12)
    (ex_add_gpr_sp 29#5 (by decide) 0#12) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  have e18 : g.T + 16#64 + 8#64 = g.T + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e48 : g.T + 64#64 + 8#64 = g.T + 72#64 := by rw [BitVec.add_assoc]; rfl
  refine ga H 0xe6f8 hrun1 hrun2 C1 C2
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ P1.2.2.1)) (by rw [e18]; exact cw _ _ _ _ (cw _ _ _ _ P1.2.2.2.1)))
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ P2.2.2.1)) (by rw [e18]; exact cw _ _ _ _ (cw _ _ _ _ P2.2.2.2.1)))
    rfl fun C1 C2 => ?_
  simp only [pc4, e18, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe6fc hrun1 hrun2 C1 C2 (ex_mov 20#5 1#5 (by decide) (by decide))
    (ex_mov 20#5 1#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a11, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe700 hrun1 hrun2 C1 C2
    (ex_stp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ P1.2.2.2.2.1))))
      (by rw [e48]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ P1.2.2.2.2.2.1)))))
    (ex_stp64_sp 25#5 26#5 (by decide) (by decide) 0x40#64 H.Tal
      (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ P2.2.2.2.2.1))))
      (by rw [e48]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ P2.2.2.2.2.2.1)))))
    rfl fun C1 C2 => ?_
  simp only [pc4, e48, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  have N1 := P1.2.2.2.2.2.2
  have N2 := P2.2.2.2.2.2.2
  generalize ((((((m1.write64 g.T (r1 29#5)).write64 (g.T + 8#64) (r1 30#5)).write64
    (g.T + 16#64) (r1 19#5)).write64 (g.T + 24#64) (r1 20#5)).write64 (g.T + 64#64)
    (r1 25#5)).write64 (g.T + 72#64) (r1 26#5)) = n1 at N1 C1 ⊢
  generalize ((((((m2.write64 g.T (r2 29#5)).write64 (g.T + 8#64) (r2 30#5)).write64
    (g.T + 16#64) (r2 19#5)).write64 (g.T + 24#64) (r2 20#5)).write64 (g.T + 64#64)
    (r2 25#5)).write64 (g.T + 72#64) (r2 26#5)) = n2 at N2 C2 ⊢
  refine ga H 0xe704 hrun1 hrun2 C1 C2 (ex_mov 26#5 0#5 (by decide) (by decide))
    (ex_mov 26#5 0#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a0, mkS_mem] at C1 C2 ⊢
  have c30 : (0x30#64 : BitVec 64) = 48#64 := rfl
  have B1 := wr_len N1 (0#128)
  have B2 := wr_len N2 (0#128)
  have ec : g.c = r1 0#5 := by show c1.regs.regs 0#5 = _; rw [hr1]
  have ep : g.p = r1 1#5 := by show c1.regs.regs 1#5 = _; rw [hr1]
  refine ga H 0xe708 hrun1 hrun2 C1 C2
    (ex_strq_off 31#5 0#5 (by decide) 0x30#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, ← ec, c30]; exact B1.1))
    (ex_strq_off 31#5 0#5 (by decide) 0x30#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, a0, ← ec, c30]; exact B2.1))
    (by simp [leakedValues, evalAddrMode, upd, a0]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, a0, ← ec, c30,
    mkS_mem] at C1 C2 ⊢
  have D1 := B1.2
  have D2 := B2.2
  generalize n1.write128 (g.c + 48#64) 0#128 = h1 at D1 C1 ⊢
  generalize n2.write128 (g.c + 48#64) 0#128 = h2 at D2 C2 ⊢
  have E1 := wr_res D1 hv1.wf.mres hv1.wf.ares
  have E2 := wr_res D2 hv2.wf.mres hv2.wf.ares
  have c178 : (0x178#64 : BitVec 64) = 376#64 := rfl
  refine ga H 0xe70c hrun1 hrun2 C1 C2
    (ex_str64_xzr 0#5 (by decide) 0x178#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, ← ec, c178]; exact E1.1))
    (ex_str64_xzr 0#5 (by decide) 0x178#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, a0, ← ec, c178]; exact E2.1))
    (by simp [leakedValues, evalAddrMode, upd, a0]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, a0, ← ec, c178,
    mkS_mem] at C1 C2 ⊢
  have G1 := E1.2
  have G2 := E2.2
  generalize h1.write64 (g.c + 376#64) 0#64 = i1 at G1 C1 ⊢
  generalize h2.write64 (g.c + 376#64) 0#64 = i2 at G2 C2 ⊢
  have K1 : Wv q1 (zeroed V1) ∧ Z (zeroed V1) := zeroed_ok hv1.wf rfl
  have K2 : Wv q2 (zeroed V2) ∧ Z (zeroed V2) := zeroed_ok hv2.wf rfl
  change Mem g q1 i1 (zeroed V1) _ at G1
  change Mem g q2 i2 (zeroed V2) _ at G2
  generalize zeroed V1 = u1 at G1 K1
  generalize zeroed V2 = u2 at G2 K2
  have h2eq : r1 2#5 = BitVec.ofNat 64 g.n := hx2
  refine ga H 0xe710 hrun1 hrun2 C1 C2 (ex_cmp_imm 2#5 (by decide) 0x00c#12)
    (ex_cmp_imm 2#5 (by decide) 0x00c#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a22, h2eq,
    show (0x00c#12).zeroExtend 64 = BitVec.ofNat 64 12 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe714 hrun1 hrun2 C1 C2 (ex_bcond .EQ 0x148#64) (ex_bcond .EQ 0x148#64) rfl
    fun C1 C2 => ?_
  simp only [eq_cmp', ofNat_inj g.n 12 H.nlt (by omega), mkS_mem] at C1 C2 ⊢
  have R : ∀ (q : Q) (r s : BitVec 5 → BitVec 64), q.c0.regs.regs = r →
      (∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 29 → j ≠ 26#5 → s j = r j) → s 26#5 = g.c →
      Regs g q s ∧ (∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 25 → s j = q.r0 j) := by
    intro q r s e h h26
    subst e
    refine ⟨⟨h26, fun j a b => h j (by omega) b (fun x => by subst x; simp at a)⟩,
      fun j a b => h j a (by omega) (fun x => by subst x; simp at b)⟩
  have lk : ∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 29 → j ≠ 20#5 ∧ j ≠ 29#5 := by
    intro j a b
    have ne : ∀ i : BitVec 5, i.toNat < 21 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    exact ⟨ne _ (by decide), ne _ (by decide)⟩
  have R1 := R q1 r1 (upd (upd (upd r1 29#5 (g.T + (0#12).zeroExtend 64)) 20#5 (r1 1#5)) 26#5
      g.c) hr1
    (fun j a b c => by
      rw [upd_ne _ _ c, upd_ne _ _ (lk j a b).1, upd_ne _ _ (lk j a b).2])
    (by simp [upd, ec])
  have R2 := R q2 r2 (upd (upd (upd r2 29#5 (g.T + (0#12).zeroExtend 64)) 20#5 (r1 1#5)) 26#5
      g.c) hr2
    (fun j a b c => by
      rw [upd_ne _ _ c, upd_ne _ _ (lk j a b).1, upd_ne _ _ (lk j a b).2])
    (by simp [upd, ec])
  by_cases h12 : g.n = 12
  · rw [if_pos h12, br_to _ 0x148#64 0xe714 0xe85c (by decide)]
    exact iv12 H h12 u1 u2 K1.1 K2.1 K1.2 K2.2 _ _ c1 c2 hrun1 hrun2 _ _ _ _ i1 i2 _ _ C1 C2
      G1 G2 R1.1 R2.1 R1.2 R2.2 (by simp [upd, ep]) (by simp [upd, ep])
  rw [if_neg h12, pc4]
  exact long_iv H u1 u2 K1.1 K2.1 K1.2 K2.2 _ _ c1 c2 hrun1 hrun2 _ _ _ _ i1 i2 _ _ C1 C2
    G1 G2 R1.1 R2.1 R1.2 R2.2 (by simp [upd, ec]) (by simp [upd, ec, a0])
    (by simp [upd, ep]) (by simp [upd, ep, a11]) (by simp [upd, h2eq])
    (by simp [upd, a22, h2eq]) (by simp [upd, ep]) (by simp [upd, ep]) (by simp [upd])
    (by simp [upd])

end AesGcmCtGcm.Setiv

open AesGcmDebianCt in
theorem AesGcmCtGcm.Setiv.setiv_proof :
    ctPublicCallOk "CRYPTO_gcm128_setiv" 3 (gcmBytesPre 80) gcmBytesPub (gcmBytesPost 80) :=
  AesGcmCtFw.publicCallOk_intro 0xe6e8
    (by unfold lib opensslDebianAesGcmCtLib; decide +kernel) (by decide +kernel)
    fun _ _ hE => AesGcmCtGcm.Setiv.setiv_call hE
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "CRYPTO_gcm128_setiv" 3 (gcmBytesPre 80) gcmBytesPub
      (gcmBytesPost 80) :=
  AesGcmCtGcm.Setiv.setiv_proof
