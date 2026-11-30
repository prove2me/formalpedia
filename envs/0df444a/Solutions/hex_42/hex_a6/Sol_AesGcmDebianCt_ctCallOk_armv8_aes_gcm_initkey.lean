-- Prove2me | solution 1 for AesGcmDebianCt.ctCallOk_armv8_aes_gcm_initkey
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T09:11:33.482702+00:00
-- url     : https://prove2.me/submissions/d6ff5542-9dd7-4dd2-8380-8ca63e80ad89

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_14.hex_ce.Def_Arm64_Leakage
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Theorems.hex_4e.hex_cb.Thm_AesGcmDebianCt_ctPublicCallOk_aes_v8_set_encrypt_key
import Theorems.hex_bf.hex_3d.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_api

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
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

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

end AesGcmFw
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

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

end AesGcmFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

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

end AesGcmFw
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

namespace AesGcmFw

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

end AesGcmFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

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

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + off) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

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

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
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

end AesGcmFw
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

namespace AesGcmFw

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

end AesGcmFw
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

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmFw
end

section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmFw
end

section
/-! # Shared lemmas of the provider-function proofs

Stack frames as byte slices, reads of words inside owned bytes, the provider table in the data
object, and the instruction shapes the C code of the provider uses that `AesGcmDebianFw` lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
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

theorem frame32 (sp : BitVec 64) :
    stackFrameAt sp 32 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗ ((sp - 8#64) ↦₆₄ v3) :=
  rfl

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

theorem ex_ldrb (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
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

end AesCtGoal

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_tbz' (t : BitVec 5) (ht : t ≠ 31#5) (b : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) b off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD b = false then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD b <;> simp [execInstWithSvc, ht, h]

theorem ex_orr32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .ORR (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ||| mask.truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg,
    State.readReg32, hd, hn]

theorem ex_lsl32_3 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 29 28) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 <<< 3).zeroExtend 64)) sp ps m v := by
  have e : ∀ x y : BitVec 64, evalBitfield .W32 .UBFM x y 29 28 =
      ((y.truncate 32) <<< 3).zeroExtend 64 := by
    intro x y
    have h : evalBitfield .W32 .UBFM x y 29 28 =
        ((((y.truncate 32).zeroExtend 64) <<< 3).truncate 32).zeroExtend 64 := rfl
    rw [h]; congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_shiftLeft, hi, show i < 64 by omega, show i - 3 < 64 by omega]
  simp [execInstWithSvc, execBitfield, State.readReg, State.writeReg, State.readReg32, hd, hn, e]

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

/-! ## The engine of the provider context -/

theorem add_ofNat_eq (ctx : BitVec 64) (a b c : Nat) (h : a + b = c) :
    ctx + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ctx + BitVec.ofNat 64 c := by
  rw [add_add_ofNat, h]

theorem eng_split (ctx : BitVec 64) (eb : List (BitVec 8)) (h : eb.length = 712) :
    ((ctx + 248#64) ↦ₛ eb) =
      ((ctx + 248#64) ↦ₛ eb.take 448) ∗ ((ctx + 696#64) ↦ₛ (eb.drop 448).take 8) ∗
        ((ctx + 704#64) ↦ₛ (eb.drop 456).take 244) ∗ ((ctx + 948#64) ↦ₛ eb.drop 700) := by
  have e1 : ctx + 248#64 + BitVec.ofNat 64 448 = ctx + 696#64 :=
    add_ofNat_eq ctx 248 448 696 rfl
  have e2 : ctx + 696#64 + BitVec.ofNat 64 8 = ctx + 704#64 := add_ofNat_eq ctx 696 8 704 rfl
  have e3 : ctx + 704#64 + BitVec.ofNat 64 244 = ctx + 948#64 := add_ofNat_eq ctx 704 244 948 rfl
  rw [pointsToBytes_split _ eb 448 (by omega), e1,
    pointsToBytes_split _ (eb.drop 448) 8 (by simp; omega), e2, List.drop_drop,
    pointsToBytes_split _ (eb.drop (448 + 8)) 244 (by simp; omega), e3, List.drop_drop]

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

end AesCtGoal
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

namespace AesCtGoal

open Arm64 Leakage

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

/-- `stop₁` and `stop₂` agree on states with equal `pc`, `sp` and status. -/
def StopCompat (stop₁ stop₂ : State → Prop) : Prop :=
  ∀ s₁ s₂ : State, s₁.pc = s₂.pc → s₁.sp = s₂.sp → s₁.status = s₂.status → (stop₁ s₁ ↔ stop₂ s₂)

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

end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesCtGoal
end

section
/-! # Relational contracts: what a caller needs from a callee

`Leakage.ct_subroutine_ok` (the mission's `ctInternalOk` / `ctPublicOk`) cannot be used at a call:
it asks for two entry states that differ only in memory, and it says nothing about the states the
runs return in. The contracts here can be composed. Each is a continuation-passing statement about
two runs (`AesCtGoal.RelOk`): from two call states that agree on `pc`, `sp`, `x30` and the argument
registers, each satisfying the mission's precondition with related public data, the runs are
observationally equivalent provided they are so from any two return states meeting the post.

`Ret c f`: `f` is a return of the call entered at `c` (`pc = c.x30`, `sp` restored, running, code
loaded, `x19`–`x29` as at entry). The post gives each run's memory back with the caller's frame,
and says which public data of the results agree in the two runs. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- Both runs are at the entry of the function at text offset `off`, called alike. -/
structure Entry2 (pl : Placement) (ex : String → Option (State → State)) (off : Nat)
    (c1 c2 : State) : Prop where
  pc1 : c1.pc = pl.base + BitVec.ofNat 64 off
  pc2 : c2.pc = pl.base + BitVec.ofNat 64 off
  run1 : c1.status = .Running
  run2 : c2.status = .Running
  code1 : (P pl ex).CodeLoaded c1.mem
  code2 : (P pl ex).CodeLoaded c2.mem
  sp : c1.sp = c2.sp
  al : (c1.sp &&& 0b1111#64) = 0#64
  lr : c1.regs.regs 30#5 = c2.regs.regs 30#5

/-- The argument registers `x0 … x(n-1)` agree. -/
def ArgsEq (n : Nat) (c1 c2 : State) : Prop :=
  ∀ k : BitVec 5, k.toNat < n → c1.regs.regs k = c2.regs.regs k

/-- `f` is a return of the call entered at `c`. -/
structure Ret (pl : Placement) (ex : String → Option (State → State)) (c f : State) : Prop where
  pc : f.pc = c.regs.regs 30#5
  sp : f.sp = c.sp
  run : f.status = .Running
  code : (P pl ex).CodeLoaded f.mem
  kept : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f.regs.regs k = c.regs.regs k

/-- The relational contract of the function at text offset `off`: `pre` and `Pub` are the mission
statement's, `n` the number of argument registers, `Post x1 x2 c1 c2 F1 F2 f1 f2` what the return
states give, with the caller's frames `F1`, `F2`. -/
def CallCT {α : Type} (pl : Placement) (ex : String → Option (State → State)) (off n : Nat)
    (pre : Placement → α → State → SepProp) (Pub : α → α → Prop)
    (Post : α → α → State → State → SepProp → SepProp → State → State → Prop) : Prop :=
  ∀ stop1 stop2 : State → Prop, StopCompat stop1 stop2 →
  ∀ (c1 c2 : State) (x1 x2 : α) (F1 F2 : SepProp), Entry2 pl ex off c1 c2 → ArgsEq n c1 c2 →
    Pub x1 x2 →
    (c1.mem ⊨ pre pl x1 c1 ∗ lib.dataInit pl ∗ F1) →
    (c2.mem ⊨ pre pl x2 c2 ∗ lib.dataInit pl ∗ F2) →
    (∀ f1 f2, Ret pl ex c1 f1 → Ret pl ex c2 f2 → Post x1 x2 c1 c2 F1 F2 f1 f2 →
      ObsEquiv (P pl ex) arity stop1 stop2 f1 f2) →
    ObsEquiv (P pl ex) arity stop1 stop2 c1 c2

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop1 stop2 : State → Prop}

/-- Both runs execute instruction `i` at the same `pc`, revealing the same values. -/
theorem rstep (hc : StopCompat stop1 stop2) {s1 s2 : State} {pc sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hf1 : (P pl ex).fetchMem m1 pc = some i) (hf2 : (P pl ex).fetchMem m2 pc = some i)
    (hl : leakedValues i (mkS s1 pc r1 sp ps1 m1 v1) = leakedValues i (mkS s2 pc r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop1 stop2
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s1 pc r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s2 pc r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop1 stop2 (mkS s1 pc r1 sp ps1 m1 v1) (mkS s2 pc r2 sp ps2 m2 v2) :=
  oe_exec (i := i) hc rfl rfl h1 h2 hf1 hf2 hl h

/-- `rstep` for an unrelocated instruction of a code slice. -/
theorem rstepS (hc : StopCompat stop1 stop2) {s1 s2 : State} {sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL1 : (P pl ex).CodeLoaded m1)
    (hCL2 : (P pl ex).CodeLoaded m2)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[k]? = some w) (hoff : off = F + 4 * k ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop1 stop2
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) :=
  rstep hc h1 h2 (fetch_slice hP hCL1 S k off hw hoff hr hd)
    (fetch_slice hP hCL2 S k off hw hoff hr hd) hl h

/-- `rstepS` for a store: the continuation also gets the code still loaded in both memories. -/
theorem rstepC (hc : StopCompat stop1 stop2) {s1 s2 : State} {sp : BitVec 64}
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
      ObsEquiv (P pl ex) arity stop1 stop2
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  have f1 := fetch_slice hP hCL1 S k off hw hoff hr hd
  have f2 := fetch_slice hP hCL2 S k off hw hoff hr hd
  refine rstep hc h1 h2 f1 f2 hl (h ?_ ?_)
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s1 _ r1 sp ps1 m1 v1) h1 f1)
      (Steps.refl _)) hCL1
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s2 _ r2 sp ps2 m2 v2) h2 f2)
      (Steps.refl _)) hCL2

end step

end AesCtGoal
end

section
/-! # The relational contracts the provider functions need from their callees

Preconditions and `Pub` relations are those of the mission's statements (bundle
`AesGcmDebianCt_Spec`), unchanged. Each post gives back, per run, what the caller goes on to use,
and states the equalities between the two runs that a later call or branch needs.

The offsets are those of the functions in the library's text block. -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable (pl : Placement) (ex : String → Option (State → State))

/-! ## `aes_v8_set_encrypt_key` (called by `initkey`, with valid arguments) -/

/-- Valid arguments: the key bytes come back, 244 schedule bytes are written, and the two runs'
schedules have the same round count, 10, 12 or 14. -/
def SetKeyPost (x1 x2 : Bool × List (BitVec 8) × List (BitVec 8)) (c1 c2 : State)
    (F1 F2 : SepProp) (f1 f2 : State) : Prop :=
  SetKeyArgsOk c1 → SetKeyArgsOk c2 →
    ∃ ks1 ks2 : List (BitVec 8), KsOk ks1 ∧ KsOk ks2 ∧ roundsOf ks1 = roundsOf ks2 ∧
      (f1.mem ⊨ (bytesIn x1.1 (c1.readReg64 .x0) x1.2.1 ∗ (c1.readReg64 .x2 ↦ₛ ks1) ∗
        stackFrame c1 16) ∗ lib.dataInit pl ∗ F1) ∧
      (f2.mem ⊨ (bytesIn x2.1 (c2.readReg64 .x0) x2.2.1 ∗ (c2.readReg64 .x2 ↦ₛ ks2) ∗
        stackFrame c2 16) ∗ lib.dataInit pl ∗ F2)

def SetKeyCall : Prop := CallCT pl ex 0x0 3 setKeyPre setKeyPub (SetKeyPost pl)

/-! ## `CRYPTO_gcm128_init` -/

/-- The context comes back initialized for the ARMv8 code, with equal public bytes. -/
def InitPost (x1 x2 : Bool × List (BitVec 8) × List (BitVec 8) × BitVec 64 × BitVec 32)
    (c1 c2 : State) (F1 F2 : SepProp) (f1 f2 : State) : Prop :=
  ∃ cb1 cb2 : List (BitVec 8),
    CtxOk pl (c1.readReg64 .x1) cb1 ∧ CtxOk pl (c2.readReg64 .x1) cb2 ∧
    ctxPubBytes cb1 = ctxPubBytes cb2 ∧
    (f1.mem ⊨ ((c1.readReg64 .x0 ↦ₛ cb1) ∗ bytesIn x1.1 (c1.readReg64 .x1) x1.2.2.1 ∗
      armcapRes pl x1.2.2.2.1 x1.2.2.2.2 ∗ stackFrame c1 4144) ∗ lib.dataInit pl ∗ F1) ∧
    (f2.mem ⊨ ((c2.readReg64 .x0 ↦ₛ cb2) ∗ bytesIn x2.1 (c2.readReg64 .x1) x2.2.2.1 ∗
      armcapRes pl x2.2.2.2.1 x2.2.2.2.2 ∗ stackFrame c2 4144) ∗ lib.dataInit pl ∗ F2)

def InitCall (off : Nat) : Prop := CallCT pl ex off 3 gcmInitPre gcmInitPub (InitPost pl)

/-! ## `CRYPTO_gcm128_setiv` and `_aad` -/

/-! ## `CRYPTO_gcm128_tag` and `_finish` -/

/-! ## `generic_aes_gcm_cipher_update` -/

/-! ## The provider functions proved here and called by `ossl_gcm_one_shot` -/

end AesCtGoal
end

section
/-! # The engine bytes of a provider context: public data in and out of a `gcm128` call -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## The statements' preconditions, unfolded -/

end AesCtGoal
end

section
/-! # The callee and wrapper contracts with the posts of bundle `AesGcmDebianCt_Calls`

The goal's six table entries are `ctCallOk` / `ctPublicCallOk` with the bundle's posts (decision
GOALC). The contracts here are `AesCtGoal.CallCT` (by text offset) with those posts, and
`ctCallOk_of_call` turns one into the bundle's judgment. -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable (pl : Placement) (ex : String → Option (State → State))

/-- `armv8_aes_gcm_initkey` with the goal's post. -/
def ProvInitkeyCall2 (off : Nat) : Prop :=
  CallCT pl ex off 3 provInitkeyPre provInitkeyPub (provInitkeyPost pl)

variable {pl ex}

/-- A contract at a text offset is the bundle's `CallCT` at the function's address. -/
theorem bundleCallCT_of {α : Type} {name : String} {off n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : CallPost α}
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : AesCtGoal.CallCT pl ex off n pre Pub Post) :
    AesGcmDebianCt.CallCT pl ex (lib.fnAddr pl name) n pre Pub Post := by
  intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hp h₁ h₂ hk
  have hfa : lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := fnAddr_of hsym
  refine h stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂
    ⟨by rw [he.pc₁, hfa], by rw [he.pc₂, hfa], he.run₁, he.run₂, he.code₁, he.code₂, he.sp, he.al,
      he.lr⟩ ha hp h₁ h₂ ?_
  intro f₁ f₂ r₁ r₂ hq
  exact hk f₁ f₂ ⟨r₁.pc, r₁.sp, r₁.run, r₁.code, r₁.kept⟩ ⟨r₂.pc, r₂.sp, r₂.run, r₂.code, r₂.kept⟩ hq

/-- The bundle's `ctCallOk` from contracts at the function's text offset. -/
theorem ctCallOk_of_call {α : Type} {name : String} (off n : Nat)
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : Placement → CallPost α}
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst)
    (h : ∀ pl ex, EnvOk pl ex → AesCtGoal.CallCT pl ex off n pre Pub (Post pl)) :
    ctCallOk name n pre Pub Post :=
  ⟨hmem, fun pl ex hE => bundleCallCT_of hsym (h pl ex hE)⟩

/-- The converse: a bundle `CallCT` at the function's address is the contract at its offset. -/
theorem callCT_of_bundle {α : Type} {name : String} {off n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : CallPost α}
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : AesGcmDebianCt.CallCT pl ex (lib.fnAddr pl name) n pre Pub Post) :
    AesCtGoal.CallCT pl ex off n pre Pub Post := by
  intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hp h₁ h₂ hk
  have hfa : lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := fnAddr_of hsym
  refine h stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂
    ⟨by rw [he.pc1, hfa], by rw [he.pc2, hfa], he.run1, he.run2, he.code1, he.code2, he.sp, he.al,
      he.lr⟩ ha hp h₁ h₂ ?_
  intro f₁ f₂ r₁ r₂ hq
  exact hk f₁ f₂ ⟨r₁.pc, r₁.sp, r₁.run, r₁.code, r₁.kept⟩ ⟨r₂.pc, r₂.sp, r₂.run, r₂.code, r₂.kept⟩ hq

end AesCtGoal
end

section
/-! # `armv8_aes_gcm_initkey`: constant time, from the relational contracts of
`aes_v8_set_encrypt_key` and `CRYPTO_gcm128_init` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem sl_ik : Slice 0xf9a0 [0xd503233f#32, 0xa9be7bfd#32, 0x90000003#32, 0xf9400063#32,
    0x910003fd#32, 0xa90153f3#32, 0xaa0003f3#32, 0x910b0274#32, 0xb9400063#32, 0xaa0103e0#32,
    0x531d7041#32, 0xaa1403e2#32, 0x368002e3#32, 0x94000000#32, 0x90000002#32, 0xf9400042#32,
    0xaa1403e1#32, 0x9103e260#32, 0x94000000#32, 0x90000002#32, 0xf9400042#32, 0xf9015e62#32,
    0x39415261#32, 0x52800020#32, 0x321e0021#32, 0x39015261#32, 0xa94153f3#32, 0xa8c27bfd#32,
    0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800010#32, 0xd2800011#32,
    0xd65f03c0#32] := by
  unfold Slice; decide +kernel

/-- The eight words of either branch, from the `bl aes_v8_set_encrypt_key`. -/
def ikPathWords : List (BitVec 32) :=
  [0x94000000#32, 0x90000002#32, 0xf9400042#32, 0xaa1403e1#32, 0x9103e260#32, 0x94000000#32,
    0x90000002#32, 0xf9400042#32]

theorem sl_ik1 : Slice 0xf9d4 ikPathWords := by
  unfold Slice ikPathWords; decide +kernel

theorem sl_ik2 : Slice 0xfa2c (ikPathWords ++ [0x17ffffea#32]) := by
  unfold Slice ikPathWords; decide +kernel

theorem sl_ik2' : Slice 0xfa2c ikPathWords := by
  unfold Slice ikPathWords; decide +kernel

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

/-! ## The two calls of either branch -/

/-- From the `bl aes_v8_set_encrypt_key` of either branch to the instruction after the GOT load of
the `ctr` routine: `x2` holds its address and `G` is untouched. -/
theorem ik_path {pl : Placement} {ex : String → Option (State → State)} (hEnv : EnvOk pl ex)
    (hsk : SetKeyCall pl ex) (hinit : InitCall pl ex 0xe620)
    {stop1 stop2 : State → Prop} (hc : StopCompat stop1 stop2)
    (F : Nat) (S : Slice F ikPathWords) (hF : F % 4 = 0) (hFb : F + 32 ≤ 67272)
    (esk ee1 ee2 ei ec1 ec2 : RelocEntry)
    (r0 : T.relocAt? F = some esk) (k0 : esk.kind = .call26) (b0 : T.b2bNext? esk = none)
    (t0 : T.target pl esk = pl.base + BitVec.ofNat 64 0)
    (r1' : T.relocAt? (F + 4) = some ee1) (r2' : T.relocAt? (F + 4 + 4) = some ee2)
    (g1 : T.gotPairAt (F + 4) = true) (d1 : gotDirect pl (F + 4) = true)
    (t1' : T.target pl ee1 = lib.fnAddr pl "aes_v8_encrypt")
    (n3 : T.relocAt? (F + 12) = none) (n4 : T.relocAt? (F + 16) = none)
    (r5 : T.relocAt? (F + 20) = some ei) (k5 : ei.kind = .call26) (b5 : T.b2bNext? ei = none)
    (t5 : T.target pl ei = pl.base + BitVec.ofNat 64 0xe620)
    (r6 : T.relocAt? (F + 24) = some ec1) (r7 : T.relocAt? (F + 24 + 4) = some ec2)
    (g6 : T.gotPairAt (F + 24) = true) (d6 : gotDirect pl (F + 24) = true)
    (s1 s2 : State) (sp : BitVec 64) (q1 q2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState)
    (m1 m2 : Memory) (v1 v2 : BitVec 5 → BitVec 128)
    (run1 : s1.status = .Running) (run2 : s2.status = .Running)
    (hCL1 : (P pl ex).CodeLoaded m1) (hCL2 : (P pl ex).CodeLoaded m2)
    (hal : (sp - 32#64) &&& 0b1111#64 = 0#64)
    (ctx kp : BitVec 64) (ro : Bool) (cb1 cb2 ks1 ks2 uk1 uk2 : List (BitVec 8))
    (ca : BitVec 64) (cap : BitVec 32) (G1 G2 : SepProp)
    (hcap : CapOk cap) (lcb1 : cb1.length = 448) (lcb2 : cb2.length = 448)
    (lks1 : ks1.length = 244) (lks2 : ks2.length = 244)
    (kl : AesGcmDebian.Fips197.KeyLenOk uk1.length) (luk : uk2.length = uk1.length)
    (hkp : kp ≠ 0) (hks : ctx + 704#64 ≠ 0)
    (a0 : q1 0#5 = kp) (b0' : q2 0#5 = kp)
    (a1 : ((q1 1#5).truncate 32).toNat = 8 * uk1.length) (b1 : q2 1#5 = q1 1#5)
    (a2 : q1 2#5 = ctx + 704#64) (b2 : q2 2#5 = ctx + 704#64)
    (a19 : q1 19#5 = ctx) (b19 : q2 19#5 = ctx)
    (a20 : q1 20#5 = ctx + 704#64) (b20 : q2 20#5 = ctx + 704#64)
    (M1 : m1 ⊨ ((ctx + 248#64) ↦ₛ cb1) ∗ ((ctx + 704#64) ↦ₛ ks1) ∗ bytesIn ro kp uk1 ∗
      armcapRes pl ca cap ∗ stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl ∗ G1)
    (M2 : m2 ⊨ ((ctx + 248#64) ↦ₛ cb2) ∗ ((ctx + 704#64) ↦ₛ ks2) ∗ bytesIn ro kp uk2 ∗
      armcapRes pl ca cap ∗ stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl ∗ G2)
    (hk : ∀ (f1 f2 : State) (t1 t2 : BitVec 5 → BitVec 64) (n1 n2 : Memory),
      f1.status = .Running → f2.status = .Running →
      (P pl ex).CodeLoaded n1 → (P pl ex).CodeLoaded n2 →
      t1 2#5 = T.target pl ec1 → t2 2#5 = T.target pl ec1 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → t1 k = q1 k) →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → t2 k = q2 k) →
      ∀ (cc1 cc2 kk1 kk2 : List (BitVec 8)), CtxOk pl (ctx + 704#64) cc1 →
      CtxOk pl (ctx + 704#64) cc2 → ctxPubBytes cc1 = ctxPubBytes cc2 → KsOk kk1 → KsOk kk2 →
      roundsOf kk1 = roundsOf kk2 →
      (n1 ⊨ ((ctx + 248#64) ↦ₛ cc1) ∗ ((ctx + 704#64) ↦ₛ kk1) ∗ bytesIn ro kp uk1 ∗
        armcapRes pl ca cap ∗ stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl ∗ G1) →
      (n2 ⊨ ((ctx + 248#64) ↦ₛ cc2) ∗ ((ctx + 704#64) ↦ₛ kk2) ∗ bytesIn ro kp uk2 ∗
        armcapRes pl ca cap ∗ stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl ∗ G2) →
      ∀ (qs1 qs2 : PState) (w1 w2 : BitVec 5 → BitVec 128),
      ObsEquiv (P pl ex) arity stop1 stop2
        (mkS f1 (pl.base + BitVec.ofNat 64 (F + 32)) t1 (sp - 32#64) qs1 n1 w1)
        (mkS f2 (pl.base + BitVec.ofNat 64 (F + 32)) t2 (sp - 32#64) qs2 n2 w2)) :
    ObsEquiv (P pl ex) arity stop1 stop2
      (mkS s1 (pl.base + BitVec.ofNat 64 F) q1 (sp - 32#64) ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 F) q2 (sp - 32#64) ps2 m2 v2) := by
  have hP := placeable hEnv
  have w0 : T.wordAt F = 0x94000000#32 := by
    simpa [ikPathWords] using wordAt_of_slice S 0 (by decide)
  have w1 : T.wordAt (F + 4) = 0x90000002#32 := wordAt_of_slice S 1 (by decide)
  have w2 : T.wordAt (F + 4 + 4) = 0xf9400042#32 := wordAt_of_slice S 2 (by decide)
  have w5 : T.wordAt (F + 20) = 0x94000000#32 := wordAt_of_slice S 5 (by decide)
  have w6 : T.wordAt (F + 24) = 0x90000002#32 := wordAt_of_slice S 6 (by decide)
  have w7 : T.wordAt (F + 24 + 4) = 0xf9400042#32 := wordAt_of_slice S 7 (by decide)
  have b10 : q2 1#5 = q1 1#5 := b1
  rw [frame_split (sp - 32#64) 16 4128 4144 rfl rfl (by omega) rfl (by omega)] at M1 M2
  have hal2 : (sp - 32#64) &&& 0b1111#64 = 0#64 := hal
  -- bl aes_v8_set_encrypt_key
  refine rstep hc run1 run2 (fetch_bl hP hCL1 r0 k0 b0 w0) (fetch_bl hP hCL2 r0 k0 b0 w0) rfl ?_
  rw [ex_bl, ex_bl, t0, add_sub_self', pc4]
  have hbits : ∀ q : BitVec 32, q.toNat = 8 * uk1.length →
      q = 128#32 ∨ q = 192#32 ∨ q = 256#32 := by
    intro q hq
    have : uk1.length = 16 ∨ uk1.length = 24 ∨ uk1.length = 32 := kl
    rcases this with h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [hq, h]; rfl))
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [hq, h]; rfl)))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by rw [hq, h]; rfl)))
  have skpre : ∀ (s : State) (q : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (pc : BitVec 64) (cb ks uk : List (BitVec 8)) (G : SepProp),
      q 0#5 = kp → ((q 1#5).truncate 32).toNat = 8 * uk.length → q 2#5 = ctx + 704#64 →
      AesGcmDebian.Fips197.KeyLenOk uk.length → uk.length = uk1.length → ks.length = 244 →
      (m ⊨ ((ctx + 248#64) ↦ₛ cb) ∗ ((ctx + 704#64) ↦ₛ ks) ∗ bytesIn ro kp uk ∗
        armcapRes pl ca cap ∗
        (stackFrameAt (sp - 32#64 - BitVec.ofNat 64 16) 4128 ∗ stackFrameAt (sp - 32#64) 16) ∗
        lib.dataInit pl ∗ G) →
      SetKeyArgsOk (mkS s pc q (sp - 32#64) ps m v) ∧
      (m ⊨ setKeyPre pl (ro, uk, ks) (mkS s pc q (sp - 32#64) ps m v) ∗ lib.dataInit pl ∗
        (((ctx + 248#64) ↦ₛ cb) ∗ armcapRes pl ca cap ∗
          stackFrameAt (sp - 32#64 - BitVec.ofNat 64 16) 4128 ∗ G)) := by
    intro s q ps m v pc cb ks uk G h0 h1 h2 hkl hlen hlks M
    have x0 : (mkS s pc q (sp - 32#64) ps m v).readReg64 .x0 = kp := by
      rw [show (mkS s pc q (sp - 32#64) ps m v).readReg64 .x0 = q 0#5 from rfl, h0]
    have x2 : (mkS s pc q (sp - 32#64) ps m v).readReg64 .x2 = ctx + 704#64 := by
      rw [show (mkS s pc q (sp - 32#64) ps m v).readReg64 .x2 = q 2#5 from rfl, h2]
    have x1 : (mkS s pc q (sp - 32#64) ps m v).readReg32 .x1 = (q 1#5).truncate 32 := rfl
    have ok : SetKeyArgsOk (mkS s pc q (sp - 32#64) ps m v) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [x0]; exact hkp
      · rw [x2]; exact hks
      · rw [x1]; exact hbits _ (by rw [h1, hlen])
    refine ⟨ok, ?_⟩
    unfold setKeyPre
    dsimp only
    rw [if_pos ok, region_frame _ 16 rfl (by omega) (by omega), mkS_sp]
    simp only [sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨by rw [x1, h1], hlks⟩, ?_⟩
    rw [x0, x2]
    exact Satisfies.of_eq M (by ac_rfl)
  have S1 := skpre s1 (upd q1 30#5 (pl.base + BitVec.ofNat 64 (F + 4))) ps1 m1 v1
    (pl.base + BitVec.ofNat 64 0) cb1 ks1 uk1 G1
    (by simp [upd, a0]) (by simpa [upd] using a1) (by simp [upd, a2]) kl rfl lks1 M1
  have S2 := skpre s2 (upd q2 30#5 (pl.base + BitVec.ofNat 64 (F + 4))) ps2 m2 v2
    (pl.base + BitVec.ofNat 64 0) cb2 ks2 uk2 G2
    (by simp [upd, b0']) (by simpa [upd, b10, luk] using a1) (by simp [upd, b2])
    (by rw [luk]; exact kl) luk lks2 M2
  refine hsk stop1 stop2 hc _ _ (ro, uk1, ks1) (ro, uk2, ks2) _ _
    ⟨rfl, rfl, run1, run2, hCL1, hCL2, rfl, hal2, rfl⟩ ?_ rfl S1.2 S2.2 ?_
  · intro k hk3
    have : k = 0#5 ∨ k = 1#5 ∨ k = 2#5 := by
      have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
    rcases this with rfl | rfl | rfl <;> simp [mkS, upd, a0, b0', b10, a2, b2]
  intro f1 f2 R1 R2 hpost
  obtain ⟨kk1, kk2, ok1, ok2, hr, P1, P2⟩ := hpost S1.1 S2.1
  have x0a : ∀ (s : State) (q : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (pc : BitVec 64),
      (mkS s pc q (sp - 32#64) ps m v).readReg64 .x0 = q 0#5 ∧
      (mkS s pc q (sp - 32#64) ps m v).readReg64 .x2 = q 2#5 := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  rw [(x0a _ _ _ _ _ _).1, (x0a _ _ _ _ _ _).2, region_frame _ 16 rfl (by omega) (by omega),
    mkS_sp] at P1
  rw [(x0a _ _ _ _ _ _).1, (x0a _ _ _ _ _ _).2, region_frame _ 16 rfl (by omega) (by omega),
    mkS_sp] at P2
  simp only [upd_apply, BitVec.reduceEq, if_false, a0, a2] at P1
  simp only [upd_apply, BitVec.reduceEq, if_false, b0', b2] at P2
  have g1' := R1.run
  have g2' := R2.run
  have C1 := R1.code
  have C2 := R2.code
  have p1 : f1.pc = pl.base + BitVec.ofNat 64 (F + 4) := by rw [R1.pc]; simp [mkS, upd]
  have p2 : f2.pc = pl.base + BitVec.ofNat 64 (F + 4) := by rw [R2.pc]; simp [mkS, upd]
  have sp1 : f1.sp = sp - 32#64 := R1.sp
  have sp2 : f2.sp = sp - 32#64 := R2.sp
  have K1 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f1.regs.regs k = q1 k := by
    intro k h1 h2
    have ne : k ≠ 30#5 := fun e => by subst e; simp at h2
    rw [R1.kept k h1 h2]; simp [mkS, upd, ne]
  have K2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f2.regs.regs k = q2 k := by
    intro k h1 h2
    have ne : k ≠ 30#5 := fun e => by subst e; simp at h2
    rw [R2.kept k h1 h2]; simp [mkS, upd, ne]
  rw [← mkS_self f1, ← mkS_self f2, p1, p2, sp1, sp2]
  generalize f1.regs.regs = t1 at K1 ⊢
  generalize f2.regs.regs = t2 at K2 ⊢
  generalize f1.mem = n1 at P1 C1 ⊢
  generalize f2.mem = n2 at P2 C2 ⊢
  generalize f1.pstate = qs1
  generalize f2.pstate = qs2
  generalize f1.vregs.regs = w1'
  generalize f2.vregs.regs = w2'
  -- adrp/ldr x2, aes_v8_encrypt
  refine got_direct2 hc hP r1' r2' g1 d1 (n := 2#5) w1 w2 (by decide) g1' g2' C1 C2 ?_
  rw [t1', show F + 4 + 8 = F + 12 by omega]
  refine rstepS hc g1' g2' hP C1 C2 S 3 (F + 12) 0xaa1403e1#32
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0) (by rfl) (by omega) n3
    (by decide +kernel) rfl ?_
  rw [ex_mov 1#5 20#5 (by decide) (by decide), ex_mov 1#5 20#5 (by decide) (by decide), pc4,
    show F + 12 + 4 = F + 16 by omega]
  refine rstepS hc g1' g2' hP C1 C2 S 4 (F + 16) 0x9103e260#32
    (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0xf8#12 false) (by rfl) (by omega) n4
    (by decide +kernel) rfl ?_
  rw [ex_add_imm 0#5 19#5 (by decide) (by decide), ex_add_imm 0#5 19#5 (by decide) (by decide),
    pc4, show F + 16 + 4 = F + 20 by omega]
  -- bl CRYPTO_gcm128_init
  refine rstep hc g1' g2' (fetch_bl hP C1 r5 k5 b5 w5) (fetch_bl hP C2 r5 k5 b5 w5) rfl ?_
  rw [ex_bl, ex_bl, t5, add_sub_self', pc4, show F + 20 + 4 = F + 24 by omega]
  have ipre : ∀ (s : State) (t : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (pc : BitVec 64) (cb ks uk : List (BitVec 8)) (G : SepProp),
      t 0#5 = ctx + 248#64 → t 1#5 = ctx + 704#64 → t 2#5 = lib.fnAddr pl "aes_v8_encrypt" →
      cb.length = 448 → KsOk ks →
      (m ⊨ (bytesIn ro kp uk ∗ ((ctx + 704#64) ↦ₛ ks) ∗ stackFrameAt (sp - 32#64) 16) ∗
        lib.dataInit pl ∗ (((ctx + 248#64) ↦ₛ cb) ∗ armcapRes pl ca cap ∗
          stackFrameAt (sp - 32#64 - BitVec.ofNat 64 16) 4128 ∗ G)) →
      (mkS s pc t (sp - 32#64) ps m v).readReg64 .x0 = ctx + 248#64 ∧
      (mkS s pc t (sp - 32#64) ps m v).readReg64 .x1 = ctx + 704#64 ∧
      m ⊨ gcmInitPre pl (false, cb, ks, ca, cap) (mkS s pc t (sp - 32#64) ps m v) ∗
          lib.dataInit pl ∗ (bytesIn ro kp uk ∗ G) := by
    intro s t ps m v pc cb ks uk G h0 h1 h2 hl hok M
    have x0 : (mkS s pc t (sp - 32#64) ps m v).readReg64 .x0 = ctx + 248#64 := by
      rw [show (mkS s pc t (sp - 32#64) ps m v).readReg64 .x0 = t 0#5 from rfl, h0]
    have x1 : (mkS s pc t (sp - 32#64) ps m v).readReg64 .x1 = ctx + 704#64 := by
      rw [show (mkS s pc t (sp - 32#64) ps m v).readReg64 .x1 = t 1#5 from rfl, h1]
    have x2 : (mkS s pc t (sp - 32#64) ps m v).readReg64 .x2 = lib.fnAddr pl "aes_v8_encrypt" := by
      rw [show (mkS s pc t (sp - 32#64) ps m v).readReg64 .x2 = t 2#5 from rfl, h2]
    refine ⟨x0, x1, ?_⟩
    unfold gcmInitPre
    dsimp only
    rw [region_frame _ 4144 rfl (by omega) (by omega), mkS_sp, x0, x1,
      frame_split (sp - 32#64) 16 4128 4144 rfl rfl (by omega) rfl (by omega)]
    simp only [sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨hl, hok, hcap, x2⟩, ?_⟩
    rw [bytesIn_false]
    exact Satisfies.of_eq M (by ac_rfl)
  have I1 := ipre f1 (upd (upd (upd (upd t1 2#5 (lib.fnAddr pl "aes_v8_encrypt")) 1#5
      (upd t1 2#5 (lib.fnAddr pl "aes_v8_encrypt") 20#5)) 0#5
      (upd (upd t1 2#5 (lib.fnAddr pl "aes_v8_encrypt")) 1#5
        (upd t1 2#5 (lib.fnAddr pl "aes_v8_encrypt") 20#5) 19#5 +
        BitVec.zeroExtend 64 248#12)) 30#5 (pl.base + BitVec.ofNat 64 (F + 24)))
    qs1 n1 w1' (pl.base + BitVec.ofNat 64 0xe620) cb1 kk1 uk1 G1
    (by simp [upd, K1 19#5 (by decide) (by decide), a19])
    (by simp [upd, K1 20#5 (by decide) (by decide), a20]) (by simp [upd]) lcb1 ok1 P1
  have I2 := ipre f2 (upd (upd (upd (upd t2 2#5 (lib.fnAddr pl "aes_v8_encrypt")) 1#5
      (upd t2 2#5 (lib.fnAddr pl "aes_v8_encrypt") 20#5)) 0#5
      (upd (upd t2 2#5 (lib.fnAddr pl "aes_v8_encrypt")) 1#5
        (upd t2 2#5 (lib.fnAddr pl "aes_v8_encrypt") 20#5) 19#5 +
        BitVec.zeroExtend 64 248#12)) 30#5 (pl.base + BitVec.ofNat 64 (F + 24)))
    qs2 n2 w2' (pl.base + BitVec.ofNat 64 0xe620) cb2 kk2 uk2 G2
    (by simp [upd, K2 19#5 (by decide) (by decide), b19])
    (by simp [upd, K2 20#5 (by decide) (by decide), b20]) (by simp [upd]) lcb2 ok2 P2
  refine hinit stop1 stop2 hc _ _ (false, cb1, kk1, ca, cap) (false, cb2, kk2, ca, cap) _ _
    ⟨rfl, rfl, g1', g2', C1, C2, rfl, hal2, rfl⟩ ?_ ⟨rfl, hr, rfl, rfl⟩ I1.2.2 I2.2.2 ?_
  · intro k hk3
    have : k = 0#5 ∨ k = 1#5 ∨ k = 2#5 := by
      have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
    rcases this with rfl | rfl | rfl <;>
      simp [mkS, upd, K1 19#5 (by decide) (by decide), a19, K2 19#5 (by decide) (by decide), b19,
        K1 20#5 (by decide) (by decide), a20, K2 20#5 (by decide) (by decide), b20]
  intro h1 h2 Q1 Q2 hpost
  obtain ⟨cc1, cc2, cok1, cok2, cpub, T1, T2⟩ := hpost
  rw [I1.2.1] at cok1
  rw [I2.2.1] at cok2
  rw [I1.1, I1.2.1, region_frame _ 4144 rfl (by omega) (by omega), mkS_sp, bytesIn_false] at T1
  rw [I2.1, I2.2.1, region_frame _ 4144 rfl (by omega) (by omega), mkS_sp, bytesIn_false] at T2
  have h1run := Q1.run
  have h2run := Q2.run
  have D1 := Q1.code
  have D2 := Q2.code
  have hp1 : h1.pc = pl.base + BitVec.ofNat 64 (F + 24) := by rw [Q1.pc]; simp [mkS, upd]
  have hp2 : h2.pc = pl.base + BitVec.ofNat 64 (F + 24) := by rw [Q2.pc]; simp [mkS, upd]
  have hs1 : h1.sp = sp - 32#64 := Q1.sp
  have hs2 : h2.sp = sp - 32#64 := Q2.sp
  have L1 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → h1.regs.regs k = q1 k := by
    intro k h19 h30
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [Q1.kept k h19 h30, ← K1 k h19 h30]
    simp only [mkS, upd, if_neg (ne 30#5 (by decide)), if_neg (ne 0#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide))]
  have L2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → h2.regs.regs k = q2 k := by
    intro k h19 h30
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by
      subst e; omega
    rw [Q2.kept k h19 h30, ← K2 k h19 h30]
    simp only [mkS, upd, if_neg (ne 30#5 (by decide)), if_neg (ne 0#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide))]
  have E1 : h1.mem ⊨ ((ctx + 248#64) ↦ₛ cc1) ∗ ((ctx + 704#64) ↦ₛ kk1) ∗ bytesIn ro kp uk1 ∗
      armcapRes pl ca cap ∗ stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl ∗ G1 :=
    Satisfies.of_eq T1 (by ac_rfl)
  have E2 : h2.mem ⊨ ((ctx + 248#64) ↦ₛ cc2) ∗ ((ctx + 704#64) ↦ₛ kk2) ∗ bytesIn ro kp uk2 ∗
      armcapRes pl ca cap ∗ stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl ∗ G2 :=
    Satisfies.of_eq T2 (by ac_rfl)
  rw [← mkS_self h1, ← mkS_self h2, hp1, hp2, hs1, hs2]
  generalize h1.regs.regs = u1 at L1 ⊢
  generalize h2.regs.regs = u2 at L2 ⊢
  generalize h1.mem = o1 at E1 D1 ⊢
  generalize h2.mem = o2 at E2 D2 ⊢
  generalize h1.pstate = hs1'
  generalize h2.pstate = hs2'
  generalize h1.vregs.regs = z1
  generalize h2.vregs.regs = z2
  -- adrp/ldr x2, the ctr routine
  refine got_direct2 hc hP r6 r7 g6 d6 (n := 2#5) w6 w7 (by decide) h1run h2run D1 D2 ?_
  rw [show F + 24 + 8 = F + 32 by omega]
  refine hk h1 h2 _ _ o1 o2 h1run h2run D1 D2 (upd_same _ _ _) (upd_same _ _ _) ?_ ?_ cc1 cc2 kk1 kk2
    cok1 cok2 cpub ok1 ok2 hr E1 E2 _ _ _ _
  · intro k h19 h30
    have ne : k ≠ 2#5 := fun e => by subst e; simp at h19
    rw [upd_apply, if_neg ne, L1 k h19 h30]
  · intro k h19 h30
    have ne : k ≠ 2#5 := fun e => by subst e; simp at h19
    rw [upd_apply, if_neg ne, L2 k h19 h30]

/-! ## The caller's footprint at the return -/

theorem uAt4_inj {l l' : List (BitVec 8)} (h : l.length = 4) (h' : l'.length = 4)
    (e : uAt 4 l 0 = uAt 4 l' 0) : l = l' := by
  match l, l', h, h' with
  | [a, b, c, d], [a', b', c', d'], _, _ =>
    simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
      Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ] at e
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
    have ha' := a'.isLt; have hb' := b'.isLt; have hc' := c'.isLt; have hd' := d'.isLt
    have e1 : a.toNat = a'.toNat := by omega
    have e2 : b.toNat = b'.toNat := by omega
    have e3 : c.toNat = c'.toNat := by omega
    have e4 : d.toNat = d'.toNat := by omega
    rw [BitVec.eq_of_toNat_eq e1, BitVec.eq_of_toNat_eq e2, BitVec.eq_of_toNat_eq e3,
      BitVec.eq_of_toNat_eq e4]

theorem rounds_bytes {k1 k2 : List (BitVec 8)} (h1 : k1.length = 244) (h2 : k2.length = 244)
    (e : roundsOf k1 = roundsOf k2) : (k1.drop 240).take 4 = (k2.drop 240).take 4 := by
  have r : ∀ k : List (BitVec 8), roundsOf k = uAt 4 ((k.drop 240).take 4) 0 := by
    intro k
    unfold roundsOf
    apply uAt_congr
    intro j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, Nat.zero_add,
      if_pos hj]
  exact uAt4_inj (by simp; omega) (by simp; omega) (by rw [← r, ← r, e])

/-- The engine bytes `initkey` leaves. -/
theorem ik_eb_parts {cc kk tl : List (BitVec 8)} (a : BitVec 64) (hc : cc.length = 448)
    (hk : kk.length = 244) (ht : tl.length = 12) :
    (cc ++ unpack64 a ++ kk ++ tl).length = 712 ∧
    (cc ++ unpack64 a ++ kk ++ tl).take 448 = cc ∧
    ((cc ++ unpack64 a ++ kk ++ tl).drop 448).take 8 = unpack64 a ∧
    ((cc ++ unpack64 a ++ kk ++ tl).drop 456).take 244 = kk ∧
    (cc ++ unpack64 a ++ kk ++ tl).drop 700 = tl ∧
    ((cc ++ unpack64 a ++ kk ++ tl).drop 696).take 4 = (kk.drop 240).take 4 := by
  simp only [List.append_assoc]
  have d448 : (cc ++ (unpack64 a ++ (kk ++ tl))).drop 448 = unpack64 a ++ (kk ++ tl) :=
    List.drop_left' hc
  have d456 : (cc ++ (unpack64 a ++ (kk ++ tl))).drop 456 = kk ++ tl := by
    rw [show (456 : Nat) = 448 + 8 from rfl, ← List.drop_drop, d448]
    exact List.drop_left' (by simp)
  refine ⟨by simp [hc, hk, ht], List.take_left' hc, ?_, ?_, ?_, ?_⟩
  · rw [d448]; exact List.take_left' (by simp)
  · rw [d456]; exact List.take_left' hk
  · rw [show (700 : Nat) = 456 + 244 from rfl, ← List.drop_drop, d456]
    exact List.drop_left' hk
  · rw [show (696 : Nat) = 456 + 240 from rfl, ← List.drop_drop, d456, List.drop_append,
      List.take_append_of_le_length (by simp; omega)]

theorem ik_engOk {pl : Placement} {ctx a : BitVec 64} {cc kk tl : List (BitVec 8)}
    (hc : CtxOk pl (ctx + 704#64) cc) (hk : KsOk kk) (ht : tl.length = 12)
    (ha : a = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks" ∨
      a = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3") :
    EngOk pl ctx (cc ++ unpack64 a ++ kk ++ tl) := by
  obtain ⟨l, t, _, d, _, _⟩ := ik_eb_parts a hc.1 hk.1 ht
  refine ⟨l, by rw [t]; exact hc, ?_, by rw [d]; exact hk⟩
  have : uAt 8 (cc ++ unpack64 a ++ kk ++ tl) 448 = a.toNat := by
    rw [← uAt_unpack a]
    apply uAt_congr
    intro k hk8
    simp only [List.getD_eq_getElem?_getD, List.append_assoc, Nat.zero_add]
    rw [List.getElem?_append_right (by rw [hc.1]; omega), hc.1, show 448 + k - 448 = k by omega,
      List.getElem?_append_left (by simp; omega)]
  rw [this]
  rcases ha with h | h <;> rw [h] <;> simp

theorem ik_engPub {cc kk tl : List (BitVec 8)} (a : BitVec 64) (hc : cc.length = 448)
    (hk : kk.length = 244) (ht : tl.length = 12) :
    engPubBytes (cc ++ unpack64 a ++ kk ++ tl) = ctxPubBytes cc ++ unpack64 a ++ (kk.drop 240).take 4 := by
  obtain ⟨_, t, m, _, _, r⟩ := ik_eb_parts a hc hk ht
  unfold engPubBytes
  rw [t, m, r]

theorem ik_pm (pm : List (BitVec 8)) (h : pm.length = 88) (b : BitVec 8)
    (hb : b.getLsbD 0 = (pm.getD 84 0).getLsbD 0) :
    (pm.set 84 b).length = 88 ∧ encBit (pm.set 84 b) = encBit pm ∧
      taglenOf (pm.set 84 b) = taglenOf pm := by
  refine ⟨by simp [h], ?_, ?_⟩
  · unfold encBit
    rw [← hb]
    simp [List.getD_eq_getElem?_getD, h]
  · unfold taglenOf
    apply uAt_congr
    intro k hk
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega)]

theorem ik_bit (o : BitVec 8) :
    (BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 o) |||
        BitVec.truncate 32 (17179869188#64 : BitVec 64)))).getLsbD 0 = o.getLsbD 0 := by
  simp

theorem ik_back {pl : Placement} {u : Memory} {ctx sp kp a v19 v20 v29 v30 : BitVec 64}
    {pm mid tl cc kk key : List (BitVec 8)} {ro : Bool} {ca : BitVec 64} {cap : BitVec 32}
    {b : BitVec 8} {F : SepProp} (hmid : mid.length = 8) (htl : tl.length = 12)
    (hcc : CtxOk pl (ctx + 704#64) cc) (hkk : KsOk kk)
    (ha : a = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks" ∨
      a = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3")
    (h : u ⊨ (ctx ↦ₛ pm.set 84 b) ∗ (((ctx + 696#64) ↦ₛ splice mid 0 (unpack64 a)) ∗
      (((ctx + 248#64) ↦ₛ cc) ∗ ((ctx + 704#64) ↦ₛ kk) ∗ bytesIn ro kp key ∗
        armcapRes pl ca cap ∗ stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl) ∗
      ((sp - 16#64) ↦₆₄ v19) ∗ ((sp - 8#64) ↦₆₄ v20) ∗ ((sp - 32#64) ↦₆₄ v29) ∗
      ((sp - 24#64) ↦₆₄ v30) ∗ ((ctx + 948#64) ↦ₛ tl) ∗ F)) :
    u ⊨ ((ctx ↦ₛ pm.set 84 b) ∗ provEng pl ctx (cc ++ unpack64 a ++ kk ++ tl) ∗
      bytesIn ro kp key ∗ armcapRes pl ca cap ∗ stackFrameAt sp 4176) ∗ lib.dataInit pl ∗ F := by
  have hs : splice mid 0 (unpack64 a) = unpack64 a := by simp [splice, hmid]
  rw [hs] at h
  obtain ⟨l, t, m, d, e, _⟩ := ik_eb_parts a hcc.1 hkk.1 htl
  have hE := ik_engOk (ctx := ctx) hcc hkk htl ha
  unfold provEng
  rw [frame_split sp 32 4144 4176 rfl rfl (by omega) rfl (by omega), frame32,
    show BitVec.ofNat 64 32 = 32#64 from rfl, eng_split ctx _ l, t, m, d, e]
  generalize cc ++ unpack64 a ++ kk ++ tl = eb at hE ⊢
  generalize bytesIn ro kp key = KEY at h ⊢
  generalize armcapRes pl ca cap = CAP at h ⊢
  generalize lib.dataInit pl = D at h ⊢
  generalize stackFrameAt (sp - 32#64) 4144 = FR at h ⊢
  have : u ⊨ ⌜EngOk pl ctx eb⌝ ∗ ((∃∗ w0 : BitVec 64, ∃∗ w1 : BitVec 64, ∃∗ w2 : BitVec 64,
      ∃∗ w3 : BitVec 64, ((sp - 32#64) ↦₆₄ w0) ∗ ((sp - 24#64) ↦₆₄ w1) ∗
        ((sp - 16#64) ↦₆₄ w2) ∗ ((sp - 8#64) ↦₆₄ w3)) ∗
      ((ctx ↦ₛ pm.set 84 b) ∗ ((ctx + 248#64) ↦ₛ cc) ∗ ((ctx + 696#64) ↦ₛ unpack64 a) ∗
        ((ctx + 704#64) ↦ₛ kk) ∗ ((ctx + 948#64) ↦ₛ tl) ∗ KEY ∗ CAP ∗ FR ∗ D ∗ F)) := by
    rw [sat_pure_sep]
    refine ⟨hE, ?_⟩
    simp only [sepExists_sepConj, sat_sepExists]
    exact ⟨v29, v30, v19, v20, Satisfies.of_eq h (by ac_rfl)⟩
  exact Satisfies.of_eq this (by ac_rfl)

/-! ## The whole function -/

/-- One run's memory work up to the branch. -/
theorem ik_side {pl : Placement} {m : Memory} {sp : BitVec 64} {r : BitVec 5 → BitVec 64}
    {pm eb key : List (BitVec 8)} {ro : Bool} {ca : BitVec 64} {cap : BitVec 32} {F : SepProp}
    (heb : eb.length = 712)
    (hm : m ⊨ (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 248#64) ↦ₛ eb) ∗ bytesIn ro (r 1#5) key ∗
      armcapRes pl ca cap ∗ stackFrameAt sp 4176 ∗ lib.dataInit pl ∗ F) :
    m.canWrite (sp - 32#64) 8 = true ∧ m.canWrite (sp - 24#64) 8 = true ∧
    ∃ A : SepProp,
      let m1 := (m.write64 (sp - 32#64) (r 29#5)).write64 (sp - 24#64) (r 30#5)
      (m1 ⊨ armcapRes pl ca cap ∗ A) ∧
      m1.canWrite (sp - 16#64) 8 = true ∧ m1.canWrite (sp - 8#64) 8 = true ∧
      (let m2 := (m1.write64 (sp - 16#64) (r 19#5)).write64 (sp - 8#64) (r 20#5)
       (m2 ⊨ ((r 0#5 + 248#64) ↦ₛ eb.take 448) ∗
          ((r 0#5 + 704#64) ↦ₛ (eb.drop 456).take 244) ∗ bytesIn ro (r 1#5) key ∗
          armcapRes pl ca cap ∗ stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl ∗
          (((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
            ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ (r 0#5 ↦ₛ pm) ∗
            ((r 0#5 + 696#64) ↦ₛ (eb.drop 448).take 8) ∗
            ((r 0#5 + 948#64) ↦ₛ eb.drop 700) ∗ F))) := by
  rw [frame_split sp 32 4144 4176 rfl rfl (by omega) rfl (by omega), frame32,
    show BitVec.ofNat 64 32 = 32#64 from rfl, eng_split (r 0#5) eb heb] at hm
  generalize eb.take 448 = cb at hm ⊢
  generalize (eb.drop 448).take 8 = mid at hm ⊢
  generalize (eb.drop 456).take 244 = ks at hm ⊢
  generalize eb.drop 700 = tl at hm ⊢
  generalize bytesIn ro (r 1#5) key = KEY at hm ⊢
  generalize armcapRes pl ca cap = CAP at hm ⊢
  generalize lib.dataInit pl = D at hm ⊢
  generalize stackFrameAt (sp - 32#64) 4144 = FR at hm ⊢
  have hm2 : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗
        ((sp - 8#64) ↦₆₄ v3)) ∗
      (FR ∗ (r 0#5 ↦ₛ pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
        ((r 0#5 + 704#64) ↦ₛ ks) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ CAP ∗ D ∗ F) :=
    Satisfies.of_eq hm (by ac_rfl)
  clear hm
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨o0, o1, o2, o3, hm2⟩ := hm2
  simp only [sepConj_assoc] at hm2
  obtain ⟨cw0, cw1, hm3⟩ := two_write (show m ⊨ ((sp - 32#64) ↦₆₄ o0) ∗
    ((sp - 24#64) ↦₆₄ o1) ∗ _ from hm2) (r 29#5) (r 30#5)
  refine ⟨cw0, cw1, (((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
      ((sp - 16#64) ↦₆₄ o2) ∗ ((sp - 8#64) ↦₆₄ o3) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
      ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
      ((r 0#5 + 704#64) ↦ₛ ks) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ D ∗ F), ?_⟩
  intro m1
  have hm4 : m1 ⊨ ((sp - 16#64) ↦₆₄ o2) ∗ ((sp - 8#64) ↦₆₄ o3) ∗
      (CAP ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ FR ∗ (r 0#5 ↦ₛ pm) ∗
      ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ mid) ∗
      ((r 0#5 + 704#64) ↦ₛ ks) ∗ ((r 0#5 + 948#64) ↦ₛ tl) ∗ KEY ∗ D ∗ F) :=
    Satisfies.of_eq hm3 (by ac_rfl)
  obtain ⟨cw2, cw3, hm5⟩ := two_write hm4 (r 19#5) (r 20#5)
  refine ⟨Satisfies.of_eq hm3 (by ac_rfl), cw2, cw3, ?_⟩
  exact Satisfies.of_eq hm5 (by ac_rfl)

/-- One run's memory work of the common end: store the `ctr` routine, set `key_set`, restore. -/
theorem ik_fin_side {m : Memory} {sp ctx : BitVec 64} {r : BitVec 5 → BitVec 64}
    {pm mid : List (BitVec 8)} {Q F : SepProp} (hpm : pm.length = 88) (hmid : mid.length = 8)
    (hm : m ⊨ Q ∗ (((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
      ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ (ctx ↦ₛ pm) ∗
      ((ctx + 696#64) ↦ₛ mid) ∗ F)) (a : BitVec 64) :
    m.canWrite (ctx + 0x2b8#64) 8 = true ∧
    (let m5 := m.write64 (ctx + 0x2b8#64) a
     m5.canRead (ctx + 0x54#64) 1 = true ∧ m5.canWrite (ctx + 0x54#64) 1 = true ∧
     m5.read8 (ctx + 0x54#64) = pm.getD 84 0 ∧
     ∀ b : BitVec 8,
       let m6 := m5.write8 (ctx + 0x54#64) b
       (m6 ⊨ (ctx ↦ₛ pm.set 84 b) ∗ (((ctx + 696#64) ↦ₛ splice mid 0 (unpack64 a)) ∗ Q ∗
          ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗
          ((sp - 24#64) ↦₆₄ r 30#5) ∗ F)) ∧
       m6.read64 (sp - 16#64) = r 19#5 ∧ m6.canRead (sp - 16#64) 8 = true ∧
       m6.read64 (sp - 8#64) = r 20#5 ∧ m6.canRead (sp - 8#64) 8 = true ∧
       m6.read64 (sp - 32#64) = r 29#5 ∧ m6.canRead (sp - 32#64) 8 = true ∧
       m6.read64 (sp - 24#64) = r 30#5 ∧ m6.canRead (sp - 24#64) 8 = true) := by
  have hmid' : m ⊨ ((ctx + 696#64) ↦ₛ mid) ∗ (Q ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
      ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
      (ctx ↦ₛ pm) ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  have hs := sat_write64' hmid' 0 (by omega) a
  rw [show ctx + 696#64 + BitVec.ofNat 64 0 = ctx + 0x2b8#64 by simp] at hs
  refine ⟨hs.1, ?_⟩
  intro m5
  have hpm5 : m5 ⊨ (ctx ↦ₛ pm) ∗ (((ctx + 696#64) ↦ₛ splice mid 0 (unpack64 a)) ∗ Q ∗
      ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗
      ((sp - 24#64) ↦₆₄ r 30#5) ∗ F) := Satisfies.of_eq hs.2 (by ac_rfl)
  have hR := readable_of_rw hpm5
  have c84 : m5.canRead (ctx + 0x54#64) 1 = true := by
    have := canRead_slice hR 84 1 (by omega)
    simpa using this
  have cw : m5.canWrite (ctx + 0x54#64) 1 = true := by
    refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hpm5 (84 + i) (by omega)
    rw [show ctx + 0x54#64 + BitVec.ofNat 64 i = ctx + BitVec.ofNat 64 (84 + i) by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
    exact this.2.1
  have rv : m5.read8 (ctx + 0x54#64) = pm.getD 84 0 := by
    have := (sat_bytes_read hpm5 84 (by omega)).1
    rw [show ctx + BitVec.ofNat 64 84 = ctx + 0x54#64 from rfl] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨c84, cw, rv, fun b => ?_⟩
  intro m6
  have hw := sat_bytes_write hpm5 84 (by omega) b
  rw [show ctx + BitVec.ofNat 64 84 = ctx + 0x54#64 from rfl] at hw
  have g : ∀ (a v : BitVec 64) (G : SepProp), (m6 ⊨ (a ↦₆₄ v) ∗ G) →
      m6.read64 a = v ∧ m6.canRead a 8 = true := fun a v G h =>
    ⟨(sat64_read h).1, (sat64_read h).2.1⟩
  have g0 := g (sp - 16#64) (r 19#5) (_ ∗ _) (Satisfies.of_eq hw (by
    ac_rfl : _ = ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((ctx ↦ₛ pm.set 84 b) ∗
      (((ctx + 696#64) ↦ₛ splice mid 0 (unpack64 a)) ∗ Q ∗ ((sp - 8#64) ↦₆₄ r 20#5) ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ F))))
  have g1 := g (sp - 8#64) (r 20#5) (_ ∗ _) (Satisfies.of_eq hw (by
    ac_rfl : _ = ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((ctx ↦ₛ pm.set 84 b) ∗
      (((ctx + 696#64) ↦ₛ splice mid 0 (unpack64 a)) ∗ Q ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ F))))
  have g2 := g (sp - 32#64) (r 29#5) (_ ∗ _) (Satisfies.of_eq hw (by
    ac_rfl : _ = ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((ctx ↦ₛ pm.set 84 b) ∗
      (((ctx + 696#64) ↦ₛ splice mid 0 (unpack64 a)) ∗ Q ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ F))))
  have g3 := g (sp - 24#64) (r 30#5) (_ ∗ _) (Satisfies.of_eq hw (by
    ac_rfl : _ = ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((ctx ↦ₛ pm.set 84 b) ∗
      (((ctx + 696#64) ↦ₛ splice mid 0 (unpack64 a)) ∗ Q ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ r 20#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗ F))))
  exact ⟨hw, g0.1, g0.2, g1.1, g1.2, g2.1, g2.2, g3.1, g3.2⟩

set_option maxHeartbeats 1000000 in
theorem initkey_call {pl : Placement} {ex : String → Option (State → State)} (hEnv : EnvOk pl ex)
    (hsk : SetKeyCall pl ex) (hinit : InitCall pl ex 0xe620) : ProvInitkeyCall2 pl ex 0xf9a0 := by
  intro stop1 stop2 hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨pm1, eb1, ro1, key1, ca1, cap1⟩ := x1
  obtain ⟨pm2, eb2, ro2, key2, ca2, cap2⟩ := x2
  obtain ⟨hro, hca, hcap⟩ := hpub
  subst hro hca hcap
  have hP := placeable hEnv
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  change c1.mem ⊨ (⌜pm1.length = 88 ∧ eb1.length = 712 ∧
        AesGcmDebian.Fips197.KeyLenOk key1.length ∧
        (c1.readReg64 .x2).toNat = key1.length ∧ c1.readReg64 .x1 ≠ 0 ∧
        c1.readReg64 .x0 + 704#64 ≠ 0 ∧ CapOk cap1⌝ ∗
      (c1.readReg64 .x0 ↦ₛ pm1) ∗ ((c1.readReg64 .x0 + 248#64) ↦ₛ eb1) ∗
      bytesIn ro1 (c1.readReg64 .x1) key1 ∗ armcapRes pl ca1 cap1 ∗ stackFrame c1 4176) ∗
    lib.dataInit pl ∗ F1 at hm1
  change c2.mem ⊨ (⌜pm2.length = 88 ∧ eb2.length = 712 ∧
        AesGcmDebian.Fips197.KeyLenOk key2.length ∧
        (c2.readReg64 .x2).toNat = key2.length ∧ c2.readReg64 .x1 ≠ 0 ∧
        c2.readReg64 .x0 + 704#64 ≠ 0 ∧ CapOk cap1⌝ ∗
      (c2.readReg64 .x0 ↦ₛ pm2) ∗ ((c2.readReg64 .x0 + 248#64) ↦ₛ eb2) ∗
      bytesIn ro1 (c2.readReg64 .x1) key2 ∗ armcapRes pl ca1 cap1 ∗ stackFrame c2 4176) ∗
    lib.dataInit pl ∗ F2 at hm2
  rw [region_frame c1 4176 rfl (by omega) (by omega)] at hm1
  rw [region_frame c2 4176 rfl (by omega) (by omega)] at hm2
  have e10 : c1.readReg64 .x0 = c1.regs.regs 0#5 := rfl
  have e20 : c2.readReg64 .x0 = c2.regs.regs 0#5 := rfl
  have e11 : c1.readReg64 .x1 = c1.regs.regs 1#5 := rfl
  have e21 : c2.readReg64 .x1 = c2.regs.regs 1#5 := rfl
  have e12 : c1.readReg64 .x2 = c1.regs.regs 2#5 := rfl
  have e22 : c2.readReg64 .x2 = c2.regs.regs 2#5 := rfl
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a1 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have a2 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  rw [← mkS_self c1, ← mkS_self c2, hpc1, hpc2, ← hsp]
  rw [sepConj_assoc, sat_pure_sep, e10, e11, e12] at hm1
  rw [sepConj_assoc, sat_pure_sep, e20, e21, e22, ← hsp, a0, a1, a2] at hm2
  obtain ⟨⟨hpm1, heb1, hkl1, hx1, hk0, hks0, hcapok⟩, hm1⟩ := hm1
  obtain ⟨⟨hpm2, heb2, hkl2, hx2, _, _, _⟩, hm2⟩ := hm2
  simp only [sepConj_assoc] at hm1 hm2
  generalize hr1 : c1.regs.regs = r1 at hm1 hm2 a0 a1 a2 hlr hx1 hx2 hk0 hks0
  generalize hr2 : c2.regs.regs = r2 at a0 a1 a2 hlr
  generalize hmm1 : c1.mem = m1 at hm1 hCL1 ⊢
  generalize hmm2 : c2.mem = m2 at hm2 hCL2 ⊢
  generalize hspp : c1.sp = sp at hm1 hm2 hal ⊢
  generalize c1.pstate = ps1
  generalize c2.pstate = ps2
  generalize c1.vregs.regs = v1
  generalize c2.vregs.regs = v2
  have S1 := ik_side (r := r1) heb1 hm1
  have S2 := ik_side (r := r2) (pm := pm2) (eb := eb2) (key := key2) (ro := ro1) (ca := ca1)
    (cap := cap1) (F := F2) (sp := sp) (pl := pl) (m := m2) heb2
    (by rw [a0, a1]; exact hm2)
  obtain ⟨c10, c11, A1, N1⟩ := S1
  obtain ⟨c20, c21, A2, N2⟩ := S2
  have aneg : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have a8 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have a16 : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
  have a24 : sp - 16#64 + 8#64 = sp - 8#64 := by bv_omega
  have hal' : (sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub sp 32 rfl (by decide) hal
  -- paciasp
  refine rstepS hc hrun1 hrun2 hP hCL1 hCL2 sl_ik 0 0xf9a0 0xd503233f#32 (.hint 0x19#7)
    (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_hint, ex_hint, pc4]
  -- stp x29, x30, [sp, #-32]!
  refine rstepC hc hrun1 hrun2 hP hCL1 hCL2 sl_ik 1 0xf9a4 0xa9be7bfd#32
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffe0#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact c10)
      (by rw [aneg, a8]; exact c11),
    ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact c20)
      (by rw [aneg, a8]; exact c21), pc4, aneg, a8]
  intro hC1 hC2
  rw [mkS_mem] at hC1 hC2
  generalize (m1.write64 (sp - 32#64) (r1 29#5)).write64 (sp - 24#64) (r1 30#5) = n1 at N1 hC1 ⊢
  generalize (m2.write64 (sp - 32#64) (r2 29#5)).write64 (sp - 24#64) (r2 30#5) = n2 at N2 hC2 ⊢
  obtain ⟨G1, c12, c13, M1⟩ := N1
  obtain ⟨G2, c22, c23, M2⟩ := N2
  -- adrp/ldr x3, OPENSSL_armcap_P
  have hrelA : T.relocAt? 0xf9a8 =
      some { off := 0xf9a8, kind := .adrGotPage, sym := "OPENSSL_armcap_P" } := by decide +kernel
  have hrelB : T.relocAt? (0xf9a8 + 4) =
        some ⟨0xf9ac, .ld64GotLo12Nc, "OPENSSL_armcap_P", 0, false⟩ := by
    decide +kernel
  refine got_armcap2 hc hEnv hrelA hrelB
    (gotPair_of hrelA hrelB (w1 := 0x90000003#32) (w2 := 0xf9400063#32)
      (wordAt_of_slice sl_ik 2 (by decide)) (wordAt_of_slice sl_ik 3 (by decide)) (by decide))
    (by decide +kernel) (target_extern rfl rfl (by decide +kernel))
    (n := 3#5) (w1 := 0x90000003#32) (w2 := 0xf9400063#32)
    (wordAt_of_slice sl_ik 2 (by decide)) (wordAt_of_slice sl_ik 3 (by decide)) (by decide)
    hrun1 hrun2 hC1 hC2 G1 G2 ?_
  rw [show 0xf9a8 + 8 = 0xf9b0 from rfl]
  -- mov x29, sp
  refine rstepS hc hrun1 hrun2 hP hC1 hC2 sl_ik 4 0xf9b0 0x910003fd#32
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) (by rfl) (by decide) (by decide +kernel)
    (by rfl) rfl ?_
  rw [ex_add_gpr_sp 29#5 (by decide), ex_add_gpr_sp 29#5 (by decide), pc4]
  simp only [show BitVec.zeroExtend 64 (0#12) = 0#64 from rfl, BitVec.add_zero]
  -- stp x19, x20, [sp, #16]
  refine rstepC hc hrun1 hrun2 hP hC1 hC2 sl_ik 5 0xf9b4 0xa90153f3#32
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact c12)
      (by rw [a16, a24]; exact c13),
    ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact c22)
      (by rw [a16, a24]; exact c23), pc4, a16, a24]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hD1 hD2
  rw [mkS_mem] at hD1 hD2
  generalize (n1.write64 (sp - 16#64) (r1 19#5)).write64 (sp - 8#64) (r1 20#5) = o1 at M1 hD1 ⊢
  generalize (n2.write64 (sp - 16#64) (r2 19#5)).write64 (sp - 8#64) (r2 20#5) = o2 at M2 hD2 ⊢
  rw [a0, a1] at M2
  have R1 := armcap_reads (pl := pl) (ca := ca1) (cap := cap1) (m := o1)
    (F := ((r1 0#5 + 248#64) ↦ₛ eb1.take 448) ∗
      ((r1 0#5 + 704#64) ↦ₛ (eb1.drop 456).take 244) ∗ bytesIn ro1 (r1 1#5) key1 ∗
      stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl ∗
      (((sp - 16#64) ↦₆₄ r1 19#5) ∗ ((sp - 8#64) ↦₆₄ r1 20#5) ∗
        ((sp - 32#64) ↦₆₄ r1 29#5) ∗ ((sp - 24#64) ↦₆₄ r1 30#5) ∗ (r1 0#5 ↦ₛ pm1) ∗
        ((r1 0#5 + 696#64) ↦ₛ (eb1.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb1.drop 700) ∗ F1)) (Satisfies.of_eq M1 (by ac_rfl))
  have R2 := armcap_reads (pl := pl) (ca := ca1) (cap := cap1) (m := o2)
    (F := ((r1 0#5 + 248#64) ↦ₛ eb2.take 448) ∗
      ((r1 0#5 + 704#64) ↦ₛ (eb2.drop 456).take 244) ∗ bytesIn ro1 (r1 1#5) key2 ∗
      stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl ∗
      (((sp - 16#64) ↦₆₄ r2 19#5) ∗ ((sp - 8#64) ↦₆₄ r2 20#5) ∗
        ((sp - 32#64) ↦₆₄ r2 29#5) ∗ ((sp - 24#64) ↦₆₄ r2 30#5) ∗ (r1 0#5 ↦ₛ pm2) ∗
        ((r1 0#5 + 696#64) ↦ₛ (eb2.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb2.drop 700) ∗ F2)) (Satisfies.of_eq M2 (by ac_rfl))
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_ik 6 0xf9b8 0xaa0003f3#32
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_mov 19#5 0#5 (by decide) (by decide), ex_mov 19#5 0#5 (by decide) (by decide), pc4]
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_ik 7 0xf9bc 0x910b0274#32
    (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 19#5) 0x2c0#12 false) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_add_imm 20#5 19#5 (by decide) (by decide), ex_add_imm 20#5 19#5 (by decide) (by decide),
    pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true,
    show BitVec.zeroExtend 64 (704#12) = 704#64 from rfl]
  -- ldr w3, [x3]
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_ik 8 0xf9c0 0xb9400063#32
    (.ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 3#5) 0#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) (by simp [leakedValues, evalAddrMode, upd]) ?_
  rw [ex_ldrw 3#5 3#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, BitVec.add_zero]; exact R1.1),
    ex_ldrw 3#5 3#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, BitVec.add_zero]; exact R2.1),
    pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, BitVec.add_zero, R1.2.1, R2.2.1]
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_ik 9 0xf9c4 0xaa0103e0#32
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 1#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_mov 0#5 1#5 (by decide) (by decide), ex_mov 0#5 1#5 (by decide) (by decide), pc4]
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_ik 10 0xf9c8 0x531d7041#32
    (.bitfield .W32 .UBFM (.gpr 1#5) (.gpr 2#5) 29 28) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_lsl32_3 1#5 2#5 (by decide) (by decide), ex_lsl32_3 1#5 2#5 (by decide) (by decide), pc4]
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_ik 11 0xf9cc 0xaa1403e2#32
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_mov 2#5 20#5 (by decide) (by decide), ex_mov 2#5 20#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  have hbits : (((((r1 2#5).truncate 32 <<< 3).zeroExtend 64).truncate 32 : BitVec 32)).toNat =
      8 * key1.length := by
    have e : ∀ y : BitVec 32, (y.zeroExtend 64).truncate 32 = y := by
      intro y
      apply BitVec.eq_of_toNat_eq
      have := y.isLt
      simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
      omega
    rw [e]
    have : key1.length ≤ 32 := by
      have h : key1.length = 16 ∨ key1.length = 24 ∨ key1.length = 32 := hkl1
      omega
    simp only [BitVec.toNat_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hx1,
      Nat.shiftLeft_eq]
    omega
  have hlen : key2.length = key1.length := by rw [← hx2, hx1]
  have lcb : ∀ eb : List (BitVec 8), eb.length = 712 → (eb.take 448).length = 448 := by
    intro eb h; simp; omega
  have lks : ∀ eb : List (BitVec 8), eb.length = 712 → ((eb.drop 456).take 244).length = 244 := by
    intro eb h; simp; omega
  have lmid : ∀ eb : List (BitVec 8), eb.length = 712 → ((eb.drop 448).take 8).length = 8 := by
    intro eb h; simp; omega
  -- the common end
  have fin : ∀ (f1 f2 : State) (t1 t2 : BitVec 5 → BitVec 64) (q1 q2 : Memory) (a : BitVec 64),
      f1.status = .Running → f2.status = .Running →
      (P pl ex).CodeLoaded q1 → (P pl ex).CodeLoaded q2 →
      t1 2#5 = a → t2 2#5 = a → t1 19#5 = r1 0#5 → t2 19#5 = r1 0#5 →
      (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → t1 k = r1 k) →
      (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → t2 k = r2 k) →
      (a = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks" ∨
        a = lib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3") →
      ∀ (cc1 cc2 kk1 kk2 : List (BitVec 8)), CtxOk pl (r1 0#5 + 704#64) cc1 →
      CtxOk pl (r1 0#5 + 704#64) cc2 → ctxPubBytes cc1 = ctxPubBytes cc2 → KsOk kk1 → KsOk kk2 →
      roundsOf kk1 = roundsOf kk2 →
      (q1 ⊨ ((r1 0#5 + 248#64) ↦ₛ cc1) ∗ ((r1 0#5 + 704#64) ↦ₛ kk1) ∗
        bytesIn ro1 (r1 1#5) key1 ∗ armcapRes pl ca1 cap1 ∗ stackFrameAt (sp - 32#64) 4144 ∗
        lib.dataInit pl ∗ (((sp - 16#64) ↦₆₄ r1 19#5) ∗ ((sp - 8#64) ↦₆₄ r1 20#5) ∗
        ((sp - 32#64) ↦₆₄ r1 29#5) ∗ ((sp - 24#64) ↦₆₄ r1 30#5) ∗ (r1 0#5 ↦ₛ pm1) ∗
        ((r1 0#5 + 696#64) ↦ₛ (eb1.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb1.drop 700) ∗ F1)) →
      (q2 ⊨ ((r1 0#5 + 248#64) ↦ₛ cc2) ∗ ((r1 0#5 + 704#64) ↦ₛ kk2) ∗
        bytesIn ro1 (r1 1#5) key2 ∗ armcapRes pl ca1 cap1 ∗ stackFrameAt (sp - 32#64) 4144 ∗
        lib.dataInit pl ∗ (((sp - 16#64) ↦₆₄ r2 19#5) ∗ ((sp - 8#64) ↦₆₄ r2 20#5) ∗
        ((sp - 32#64) ↦₆₄ r2 29#5) ∗ ((sp - 24#64) ↦₆₄ r2 30#5) ∗ (r1 0#5 ↦ₛ pm2) ∗
        ((r1 0#5 + 696#64) ↦ₛ (eb2.drop 448).take 8) ∗
        ((r1 0#5 + 948#64) ↦ₛ eb2.drop 700) ∗ F2)) →
      ∀ (qs1 qs2 : PState) (w1 w2 : BitVec 5 → BitVec 128),
      ObsEquiv (P pl ex) arity stop1 stop2
        (mkS f1 (pl.base + BitVec.ofNat 64 0xf9f4) t1 (sp - 32#64) qs1 q1 w1)
        (mkS f2 (pl.base + BitVec.ofNat 64 0xf9f4) t2 (sp - 32#64) qs2 q2 w2) := by
    intro f1 f2 t1 t2 q1 q2 a g1 g2 G1' G2' h12 h22 h119 h219 kept1 kept2 ha cc1 cc2 kk1 kk2
      co1 co2 cp ko1 ko2 kr Q1m Q2m qs1 qs2 w1 w2
    have Z1 := ik_fin_side (sp := sp) (ctx := r1 0#5) (r := r1) (pm := pm1)
      (mid := (eb1.drop 448).take 8) (Q := ((r1 0#5 + 248#64) ↦ₛ cc1) ∗
        ((r1 0#5 + 704#64) ↦ₛ kk1) ∗ bytesIn ro1 (r1 1#5) key1 ∗ armcapRes pl ca1 cap1 ∗
        stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl)
      (F := ((r1 0#5 + 948#64) ↦ₛ eb1.drop 700) ∗ F1) hpm1 (lmid _ heb1)
      (Satisfies.of_eq Q1m (by simp only [sepConj_assoc])) a
    have Z2 := ik_fin_side (sp := sp) (ctx := r1 0#5) (r := r2) (pm := pm2)
      (mid := (eb2.drop 448).take 8) (Q := ((r1 0#5 + 248#64) ↦ₛ cc2) ∗
        ((r1 0#5 + 704#64) ↦ₛ kk2) ∗ bytesIn ro1 (r1 1#5) key2 ∗ armcapRes pl ca1 cap1 ∗
        stackFrameAt (sp - 32#64) 4144 ∗ lib.dataInit pl)
      (F := ((r1 0#5 + 948#64) ↦ₛ eb2.drop 700) ∗ F2) hpm2 (lmid _ heb2)
      (Satisfies.of_eq Q2m (by simp only [sepConj_assoc])) a
    obtain ⟨z1, Z1⟩ := Z1
    obtain ⟨z2, Z2⟩ := Z2
    -- str x2, [x19, #696]
    refine rstepC hc g1 g2 hP G1' G2' sl_ik 21 0xf9f4 0xf9015e62#32
      (.str .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 0x2b8#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) (by simp [leakedValues, evalAddrMode, h119, h219]) ?_
    rw [ex_str64_gpr 2#5 19#5 (by decide) (by decide) _ (by rw [h119]; exact z1),
      ex_str64_gpr 2#5 19#5 (by decide) (by decide) _ (by rw [h219]; exact z2), pc4, h119, h219,
      h12, h22]
    intro E1 E2
    rw [mkS_mem] at E1 E2
    generalize q1.write64 (r1 0#5 + 0x2b8#64) a = p1 at Z1 E1 ⊢
    generalize q2.write64 (r1 0#5 + 0x2b8#64) a = p2 at Z2 E2 ⊢
    obtain ⟨y1, y1', yv1, Z1⟩ := Z1
    obtain ⟨y2, y2', yv2, Z2⟩ := Z2
    refine rstepS hc g1 g2 hP E1 E2 sl_ik 22 0xf9f8 0x39415261#32
      (.ldr .W32 .B8 false (.gpr 1#5) (.Offset (.gpr 19#5) 0x54#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) (by simp [leakedValues, evalAddrMode, h119, h219]) ?_
    rw [ex_ldrb 1#5 19#5 (by decide) (by decide) _ (by rw [h119]; exact y1),
      ex_ldrb 1#5 19#5 (by decide) (by decide) _ (by rw [h219]; exact y2), pc4, h119, h219]
    generalize p1.read8 (r1 0#5 + 0x54#64) = o84 at yv1 ⊢
    generalize p2.read8 (r1 0#5 + 0x54#64) = o84' at yv2 ⊢
    have hb1 := ik_bit o84
    have hb2 := ik_bit o84'
    refine rstepS hc g1 g2 hP E1 E2 sl_ik 23 0xf9fc 0x52800020#32
      (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl)
      rfl ?_
    rw [ex_movz32' 0#5 (by decide), ex_movz32' 0#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP E1 E2 sl_ik 24 0xfa00 0x321e0021#32
      (.logicalImm .W32 .ORR (.gpr 1#5) (.gpr 1#5) 0x400000004#64) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_orr32_imm 1#5 1#5 (by decide) (by decide),
      ex_orr32_imm 1#5 1#5 (by decide) (by decide), pc4]
    refine rstepC hc g1 g2 hP E1 E2 sl_ik 25 0xfa04 0x39015261#32
      (.str .B8 (.gpr 1#5) (.Offset (.gpr 19#5) 0x54#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) (by simp [leakedValues, evalAddrMode, upd, h119, h219]) ?_
    rw [ex_strb_off 1#5 19#5 (by decide) (by decide) _
        (by simp only [upd_apply, BitVec.reduceEq, if_false, h119]; exact y1'),
      ex_strb_off 1#5 19#5 (by decide) (by decide) _
        (by simp only [upd_apply, BitVec.reduceEq, if_false, h219]; exact y2'), pc4]
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h119, h219]
    intro H1 H2
    rw [mkS_mem] at H1 H2
    generalize (BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 o84) |||
        BitVec.truncate 32 (17179869188#64 : BitVec 64)))) = b1 at H1 hb1 ⊢
    generalize (BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 o84') |||
        BitVec.truncate 32 (17179869188#64 : BitVec 64)))) = b2 at H2 hb2 ⊢
    have Y1 := Z1 b1
    have Y2 := Z2 b2
    generalize p1.write8 (r1 0#5 + 0x54#64) b1 = u1 at Y1 H1 ⊢
    generalize p2.write8 (r1 0#5 + 0x54#64) b2 = u2 at Y2 H2 ⊢
    obtain ⟨W1, d0, d0', d1, d1', d2, d2', d3, d3'⟩ := Y1
    obtain ⟨W2, f0, f0', f1', f1'', f2', f2'', f3, f3'⟩ := Y2
    refine rstepS hc g1 g2 hP H1 H2 sl_ik 26 0xfa08 0xa94153f3#32
      (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact d0')
        (by rw [a16, a24]; exact d1'),
      ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [a16]; exact f0')
        (by rw [a16, a24]; exact f1''), pc4, a16, a24, d0, d1, f0, f1']
    refine rstepS hc g1 g2 hP H1 H2 sl_ik 27 0xfa0c 0xa8c27bfd#32
      (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)) (by rfl) (by decide)
      (by decide +kernel) (by rfl) rfl ?_
    rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' d2' (by rw [a8]; exact d3'),
      ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' f2'' (by rw [a8]; exact f3'),
      pc4, a8, d2, d3, f2', f3, show sp - 32#64 + 32#64 = sp by bv_omega]
    refine rstepS hc g1 g2 hP H1 H2 sl_ik 28 0xfa10 0xd50323bf#32 (.hint 0x1d#7) (by rfl)
      (by decide) (by decide +kernel) (by rfl) rfl ?_
    rw [ex_hint, ex_hint, pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_ik 29 0xfa14 0xd2800001#32
      (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl)
      rfl ?_
    rw [ex_movz64 1#5 (by decide), ex_movz64 1#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_ik 30 0xfa18 0xd2800002#32
      (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl)
      rfl ?_
    rw [ex_movz64 2#5 (by decide), ex_movz64 2#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_ik 31 0xfa1c 0xd2800003#32
      (.moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl)
      rfl ?_
    rw [ex_movz64 3#5 (by decide), ex_movz64 3#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_ik 32 0xfa20 0xd2800010#32
      (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl)
      rfl ?_
    rw [ex_movz64 16#5 (by decide), ex_movz64 16#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_ik 33 0xfa24 0xd2800011#32
      (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl)
      rfl ?_
    rw [ex_movz64 17#5 (by decide), ex_movz64 17#5 (by decide), pc4]
    refine rstepS hc g1 g2 hP H1 H2 sl_ik 34 0xfa28 0xd65f03c0#32 (.ret (.gpr 30#5)) (by rfl)
      (by decide) (by decide +kernel) (by rfl) rfl ?_
    rw [ex_ret, ex_ret]
    have kept : ∀ (c : State) (r t g : BitVec 5 → BitVec 64), c.regs.regs = r →
        (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → t k = r k) →
        (∀ j : BitVec 5, 21 ≤ j.toNat → j.toNat < 29 → g j = t j) →
        g 19#5 = r 19#5 → g 20#5 = r 20#5 → g 29#5 = r 29#5 →
        ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → g k = c.regs.regs k := by
      intro c r t g hcr ht hg h19 h20 h29 k k1 k2
      rw [hcr]
      by_cases c19 : k = 19#5
      · subst c19; exact h19
      by_cases c20 : k = 20#5
      · subst c20; exact h20
      by_cases c29 : k = 29#5
      · subst c29; exact h29
      have h21 : 21 ≤ k.toNat := by
        have x1 : k.toNat ≠ 19 := fun e => c19 (BitVec.eq_of_toNat_eq e)
        have x2 : k.toNat ≠ 20 := fun e => c20 (BitVec.eq_of_toNat_eq e)
        omega
      have h28 : k.toNat < 29 := by
        have : k.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq e)
        omega
      rw [hg k h21 h28, ht k h21 h28]
    have ltl : ∀ eb : List (BitVec 8), eb.length = 712 → (eb.drop 700).length = 12 := by
      intro eb h; simp; omega
    have B1 := ik_back (hmid := lmid _ heb1) (htl := ltl _ heb1) co1 ko1 ha W1
    have B2 := ik_back (hmid := lmid _ heb2) (htl := ltl _ heb2) co2 ko2 ha W2
    have P1 := ik_pm pm1 hpm1 b1 (by rw [hb1, yv1])
    have P2 := ik_pm pm2 hpm2 b2 (by rw [hb2, yv2])
    refine hk _ _ ⟨?_, hspp.symm, g1, H1, ?_⟩ ⟨?_, ?_, g2, H2, ?_⟩
      ⟨by simp [mkS, upd], pm1.set 84 b1, pm2.set 84 b2, cc1 ++ unpack64 a ++ kk1 ++ eb1.drop 700,
        cc2 ++ unpack64 a ++ kk2 ++ eb2.drop 700, P1.1, P2.1, P1.2.1, P2.2.1, P1.2.2, P2.2.2, ?_,
        ?_, ?_⟩
    rotate_left 5
    · rw [ik_engPub a co1.1 ko1.1 (ltl _ heb1), ik_engPub a co2.1 ko2.1 (ltl _ heb2), cp,
        rounds_bytes ko1.1 ko2.1 kr]
    · rw [region_frame c1 4176 rfl (by omega) (by omega), e10, e11, hr1, hspp]
      exact B1
    · rw [region_frame c2 4176 rfl (by omega) (by omega), e20, e21, hr2, ← hsp, hspp, a0, a1]
      exact B2
    · simp [mkS, upd, hr1]
    · intro k h1 h2
      refine kept c1 r1 t1 _ hr1 kept1 (fun j j1 j2 => ?_) (by simp [mkS, upd])
        (by simp [mkS, upd]) (by simp [mkS, upd]) k h1 h2
      have ne : ∀ i : BitVec 5, i.toNat < 21 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
        subst e; omega
      simp [mkS, upd, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
        ne 3#5 (by decide), ne 16#5 (by decide), ne 17#5 (by decide), ne 19#5 (by decide),
        ne 20#5 (by decide), ne 29#5 (by decide), ne 30#5 (by decide)]
    · simp [mkS, upd, hr2]
    · show sp = c2.sp
      rw [← hsp, hspp]
    · intro k h1 h2
      refine kept c2 r2 t2 _ hr2 kept2 (fun j j1 j2 => ?_) (by simp [mkS, upd])
        (by simp [mkS, upd]) (by simp [mkS, upd]) k h1 h2
      have ne : ∀ i : BitVec 5, i.toNat < 21 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
        subst e; omega
      simp [mkS, upd, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
        ne 3#5 (by decide), ne 16#5 (by decide), ne 17#5 (by decide), ne 19#5 (by decide),
        ne 20#5 (by decide), ne 29#5 (by decide), ne 30#5 (by decide)]
  have local_got : ∀ (off : Nat) (e : RelocEntry), T.relocAt? off = some e →
      e.kind = .adrGotPage → e.sym ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst →
      gotDirect pl off = true := by
    intro off e h hk hs
    have := hEnv.2.1 e (reloc_mem h) hk hs
    rwa [reloc_off h] at this
  have enc_t : ∀ off : Nat, T.target pl
      { off := off, kind := .adrGotPage, sym := "aes_v8_encrypt" } =
      lib.fnAddr pl "aes_v8_encrypt" := by
    intro off
    obtain ⟨o, ho⟩ : ∃ o, lookup "aes_v8_encrypt" opensslDebianAesGcmCtText.symbols = some o :=
      Option.isSome_iff_exists.mp (by decide +kernel)
    rw [target_symbol rfl rfl ho, fnAddr_of ho]
  have ctr_t : ∀ (off : Nat) (sy : String),
      (lookup sy opensslDebianAesGcmCtText.symbols).isSome = true →
      T.target pl { off := off, kind := .adrGotPage, sym := sy } = lib.fnAddr pl sy := by
    intro off sy hs
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
    rw [target_symbol rfl rfl ho, fnAddr_of ho]
  have bit : ∀ x : BitVec 5 → BitVec 64, x 3#5 = cap1.zeroExtend 64 →
      (x 3#5).getLsbD 16 = cap1.getLsbD 16 := by
    intro x h; rw [h]; simp
  have w2eq : r2 2#5 = r1 2#5 := a2
  -- tbz w3, #16
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 sl_ik 12 0xf9d0 0x368002e3#32
    (.tbz .W32 false (.gpr 3#5) 16 0x5c#64) (by rfl) (by decide) (by decide +kernel) (by rfl)
    rfl ?_
  rw [ex_tbz' 3#5 (by decide), ex_tbz' 3#5 (by decide)]
  have h16 : (cap1.zeroExtend 64).getLsbD 16 = cap1.getLsbD 16 := by simp
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h16]
  cases hb : cap1.getLsbD 16
  · rw [if_pos rfl, show pl.base + BitVec.ofNat 64 (0xf9d0 : Nat) + 0x5c#64 =
      pl.base + BitVec.ofNat 64 0xfa2c by rw [BitVec.add_assoc]; rfl]
    have rc1 : T.relocAt? (0xfa2c + 24) =
        some ⟨0xfa44, .adrGotPage, "aes_v8_ctr32_encrypt_blocks", 0, false⟩ := by decide +kernel
    have rc2 : T.relocAt? (0xfa2c + 24 + 4) =
        some ⟨0xfa48, .ld64GotLo12Nc, "aes_v8_ctr32_encrypt_blocks", 0, false⟩ := by decide +kernel
    have re1 : T.relocAt? (0xfa2c + 4) =
        some ⟨0xfa30, .adrGotPage, "aes_v8_encrypt", 0, false⟩ := by decide +kernel
    have re2 : T.relocAt? (0xfa2c + 4 + 4) =
        some ⟨0xfa34, .ld64GotLo12Nc, "aes_v8_encrypt", 0, false⟩ := by
      decide +kernel
    refine ik_path hEnv hsk hinit hc 0xfa2c sl_ik2' (by decide) (by decide)
      { off := 0xfa2c, kind := .call26, sym := "aes_v8_set_encrypt_key" } _ _
      { off := 0xfa40, kind := .call26, sym := "CRYPTO_gcm128_init" } _ _
      (by decide +kernel) rfl (by decide +kernel) (target_symbol rfl rfl (by decide +kernel))
      re1 re2
      (gotPair_of re1 re2 (w1 := 0x90000002#32) (w2 := 0xf9400042#32)
        (wordAt_of_slice sl_ik2' 1 (by decide)) (wordAt_of_slice sl_ik2' 2 (by decide))
        (by decide))
      (local_got _ _ re1 rfl (by decide +kernel)) (enc_t _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
      (target_symbol rfl rfl (by decide +kernel)) rc1 rc2
      (gotPair_of rc1 rc2 (w1 := 0x90000002#32) (w2 := 0xf9400042#32)
        (wordAt_of_slice sl_ik2' 6 (by decide)) (wordAt_of_slice sl_ik2' 7 (by decide))
        (by decide))
      (local_got _ _ rc1 rfl (by decide +kernel))
      c1 c2 sp _ _ _ _ o1 o2 _ _ hrun1 hrun2 hD1 hD2 hal' (r1 0#5) (r1 1#5) ro1
      (eb1.take 448) (eb2.take 448) ((eb1.drop 456).take 244) ((eb2.drop 456).take 244)
      key1 key2 ca1 cap1 _ _ hcapok (lcb _ heb1) (lcb _ heb2) (lks _ heb1) (lks _ heb2)
      hkl1 hlen hk0 hks0
      (by simp [upd]) (by simp [upd, a1]) (by simpa [upd] using hbits)
      (by simp [upd, w2eq]) (by simp [upd]) (by simp [upd, a0])
      (by simp [upd]) (by simp [upd, a0]) (by simp [upd]) (by simp [upd, a0])
      M1 M2 ?_
    intro f1 f2 t1 t2 n1' n2' g1 g2 G1' G2' h12 h22 K1 K2 cc1 cc2 kk1 kk2 co1 co2 cp ko1 ko2 kr
      Q1 Q2 qs1 qs2 w1 w2
    -- b back to the common end
    have rb : T.relocAt? 0xfa4c = none := by decide +kernel
    refine rstepS hc g1 g2 hP G1' G2' sl_ik2 8 0xfa4c 0x17ffffea#32
      (.b 0xffffffffffffffa8#64) (by rfl) (by decide) rb (by decide +kernel) rfl ?_
    rw [ex_b, ex_b, show pl.base + BitVec.ofNat 64 (0xfa4c : Nat) + 0xffffffffffffffa8#64 =
      pl.base + BitVec.ofNat 64 0xf9f4 by
        rw [BitVec.add_assoc]; rfl]
    refine fin f1 f2 t1 t2 n1' n2' _ g1 g2 G1' G2' h12 h22 ?_ ?_ ?_ ?_ ?_ cc1 cc2 kk1 kk2 co1 co2
      cp ko1 ko2 kr Q1 Q2 _ _ _ _
    rotate_left 4
    · first
      | exact Or.inl (ctr_t _ _ (by decide +kernel))
      | exact Or.inr (ctr_t _ _ (by decide +kernel))
    · rw [K1 19#5 (by decide) (by decide)]; simp [upd]
    · rw [K2 19#5 (by decide) (by decide)]; simp [upd, a0]
    · intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 21 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [K1 k (by omega) (by omega)]
      simp [upd, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
        ne 3#5 (by decide), ne 19#5 (by decide), ne 20#5 (by decide), ne 29#5 (by decide)]
    · intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 21 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [K2 k (by omega) (by omega)]
      simp [upd, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
        ne 3#5 (by decide), ne 19#5 (by decide), ne 20#5 (by decide), ne 29#5 (by decide)]
  · rw [if_neg (by decide), pc4]
    have rc1 : T.relocAt? (0xf9d4 + 24) =
        some ⟨0xf9ec, .adrGotPage, "aes_v8_ctr32_encrypt_blocks_unroll12_eor3", 0, false⟩ := by decide +kernel
    have rc2 : T.relocAt? (0xf9d4 + 24 + 4) =
        some ⟨0xf9f0, .ld64GotLo12Nc, "aes_v8_ctr32_encrypt_blocks_unroll12_eor3", 0, false⟩ := by decide +kernel
    have re1 : T.relocAt? (0xf9d4 + 4) =
        some ⟨0xf9d8, .adrGotPage, "aes_v8_encrypt", 0, false⟩ := by decide +kernel
    have re2 : T.relocAt? (0xf9d4 + 4 + 4) =
        some ⟨0xf9dc, .ld64GotLo12Nc, "aes_v8_encrypt", 0, false⟩ := by
      decide +kernel
    refine ik_path hEnv hsk hinit hc 0xf9d4 sl_ik1 (by decide) (by decide)
      { off := 0xf9d4, kind := .call26, sym := "aes_v8_set_encrypt_key" } _ _
      { off := 0xf9e8, kind := .call26, sym := "CRYPTO_gcm128_init" } _ _
      (by decide +kernel) rfl (by decide +kernel) (target_symbol rfl rfl (by decide +kernel))
      re1 re2
      (gotPair_of re1 re2 (w1 := 0x90000002#32) (w2 := 0xf9400042#32)
        (wordAt_of_slice sl_ik1 1 (by decide)) (wordAt_of_slice sl_ik1 2 (by decide))
        (by decide))
      (local_got _ _ re1 rfl (by decide +kernel)) (enc_t _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
      (target_symbol rfl rfl (by decide +kernel)) rc1 rc2
      (gotPair_of rc1 rc2 (w1 := 0x90000002#32) (w2 := 0xf9400042#32)
        (wordAt_of_slice sl_ik1 6 (by decide)) (wordAt_of_slice sl_ik1 7 (by decide))
        (by decide))
      (local_got _ _ rc1 rfl (by decide +kernel))
      c1 c2 sp _ _ _ _ o1 o2 _ _ hrun1 hrun2 hD1 hD2 hal' (r1 0#5) (r1 1#5) ro1
      (eb1.take 448) (eb2.take 448) ((eb1.drop 456).take 244) ((eb2.drop 456).take 244)
      key1 key2 ca1 cap1 _ _ hcapok (lcb _ heb1) (lcb _ heb2) (lks _ heb1) (lks _ heb2)
      hkl1 hlen hk0 hks0
      (by simp [upd]) (by simp [upd, a1]) (by simpa [upd] using hbits)
      (by simp [upd, w2eq]) (by simp [upd]) (by simp [upd, a0])
      (by simp [upd]) (by simp [upd, a0]) (by simp [upd]) (by simp [upd, a0])
      M1 M2 ?_
    intro f1 f2 t1 t2 n1' n2' g1 g2 G1' G2' h12 h22 K1 K2 cc1 cc2 kk1 kk2 co1 co2 cp ko1 ko2 kr
      Q1 Q2 qs1 qs2 w1 w2
    rw [show (0xf9d4 : Nat) + 32 = 0xf9f4 from rfl]
    refine fin f1 f2 t1 t2 n1' n2' _ g1 g2 G1' G2' h12 h22 ?_ ?_ ?_ ?_ ?_ cc1 cc2 kk1 kk2 co1 co2
      cp ko1 ko2 kr Q1 Q2 _ _ _ _
    rotate_left 4
    · first
      | exact Or.inl (ctr_t _ _ (by decide +kernel))
      | exact Or.inr (ctr_t _ _ (by decide +kernel))
    · rw [K1 19#5 (by decide) (by decide)]; simp [upd]
    · rw [K2 19#5 (by decide) (by decide)]; simp [upd, a0]
    · intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 21 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [K1 k (by omega) (by omega)]
      simp [upd, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
        ne 3#5 (by decide), ne 19#5 (by decide), ne 20#5 (by decide), ne 29#5 (by decide)]
    · intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 21 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [K2 k (by omega) (by omega)]
      simp [upd, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
        ne 3#5 (by decide), ne 19#5 (by decide), ne 20#5 (by decide), ne 29#5 (by decide)]

/-- `armv8_aes_gcm_initkey` is constant-time (the mission's conjunct), given the relational
contracts of `aes_v8_set_encrypt_key` and `CRYPTO_gcm128_init`. -/
theorem initkey_ct (hsk : ∀ pl ex, EnvOk pl ex → SetKeyCall pl ex)
    (hinit : ∀ pl ex, EnvOk pl ex → InitCall pl ex 0xe620) :
    ctCallOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" 3 provInitkeyPre
      provInitkeyPub provInitkeyPost :=
  ctCallOk_of_call 0xf9a0 3 (by decide +kernel) (by decide +kernel)
    fun pl ex hE => initkey_call hE (hsk pl ex hE) (hinit pl ex hE)

end AesCtGoal
end

section
/-! # Piece: `armv8_aes_gcm_initkey` from the milestones on the key schedule and `CRYPTO_gcm128_init` -/

set_option autoImplicit false

namespace AesCtGoal

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmFw

theorem piece_initkey :
    ctCallOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" 3 provInitkeyPre
      provInitkeyPub provInitkeyPost :=
  initkey_ct
    (fun pl ex hE => callCT_of_bundle (name := "aes_v8_set_encrypt_key") (by decide)
      (ctPublicCallOk_aes_v8_set_encrypt_key.2.2 pl ex hE))
    (fun pl ex hE => callCT_of_bundle (name := "CRYPTO_gcm128_init") (by decide)
      (ctPublicCallOk_CRYPTO_gcm128_api.1.2.2 pl ex hE))

end AesCtGoal
end

open AesGcmDebianCt Arm64 Arm64.Obj in
theorem solution : type_of% @AesCtGoal.piece_initkey := @AesCtGoal.piece_initkey
