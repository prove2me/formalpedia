-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_gcm_ghash_v8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:29:19.137519+00:00
-- url     : https://prove2.me/submissions/4a01efbf-ff57-4b2c-ad35-056d072c0cc7

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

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

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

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

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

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

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmCtText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmCtText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    opensslDebianAesGcmCtLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmCtFw
end

section
/-! `gcm_ghash_v8`: text offsets `0x3820`–`0x3990`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_gcm_ghash_v8 : List (BitVec 32) := [0xd503245f#32, 0xf101007f#32, 0x54000b42#32, 0x4c407c00#32, 0xf1008063#32, 0xd280020c#32,
  0x4cdfac34#32, 0x4f07e433#32, 0x4c407c36#32, 0x9a8c03ec#32, 0x6e004000#32, 0x4cdf7c50#32,
  0x4f795673#32, 0x4e200a10#32, 0x4e200800#32, 0x6e104203#32, 0x54000683#32, 0x4ccc7c51#32,
  0x4e200a31#32, 0x6e114227#32, 0x6e201c63#32, 0x0ee7e284#32, 0x6e271e31#32, 0x4ee7e286#32,
  0x14000004#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0x6e034072#32, 0xf1008063#32,
  0x0ee3e2c0#32, 0x9a8c33ec#32, 0x0ef1e2a5#32, 0x6e231e52#32, 0x4ee3e2c2#32, 0x6e241c00#32,
  0x4ef2e2a1#32, 0x4ccc7c50#32, 0x6e261c42#32, 0x9a8c03ec#32, 0x6e251c21#32, 0x6e024011#32,
  0x6e221c12#32, 0x6e311c21#32, 0x4ccc7c51#32, 0x4e200a10#32, 0x6e321c21#32, 0x0ef3e012#32,
  0x4e200a31#32, 0x6e084422#32, 0x6e180401#32, 0x6e114227#32, 0x6e104203#32, 0x6e321c20#32,
  0x0ee7e284#32, 0x6e221c63#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e321c63#32, 0x6e271e31#32,
  0x6e201c63#32, 0x4ee7e286#32, 0x54fffbc2#32, 0x6e321c42#32, 0x6e104203#32, 0xb1008063#32,
  0x6e221c00#32, 0x54000280#32, 0x6e004012#32, 0x6e201c63#32, 0x6e321e11#32, 0x0ee3e280#32,
  0x6e231e31#32, 0x4ee3e282#32, 0x0ef1e2a1#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32,
  0x6e321c21#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32,
  0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x4e200800#32, 0x6e004000#32, 0x4c007c00#32,
  0xd65f03c0#32, 0xd503201f#32]

theorem s_gcm_ghash_v8 : Slice 0x3820 w_gcm_ghash_v8 := by unfold Slice w_gcm_ghash_v8; decide +kernel

end AesGcmCtFw
end

section
/-! `gcm_ghash_v8_4x [libcrypto_lib_ghashv8_armx]`: text offsets `0x3990`–`0x3ce0`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_gcm_ghash_v8_4x : List (BitVec 32) := [0x4c407c00#32, 0x4cdf6c34#32, 0x4f07e433#32, 0x4c406c3a#32, 0x4f795673#32, 0x4cdf2c44#32,
  0x4e200800#32, 0x4e2008a5#32, 0x4e2008c6#32, 0x4e2008e7#32, 0x4e200884#32, 0x6e0740f9#32,
  0x6e0640d8#32, 0x6e0540b7#32, 0x0ef9e29d#32, 0x6e391ce7#32, 0x4ef9e29f#32, 0x0ee7e2be#32,
  0x0ef8e2d0#32, 0x6e381cc6#32, 0x4ef8e2d8#32, 0x4ee6e2a6#32, 0x6e301fbd#32, 0x6e381fff#32,
  0x6e261fde#32, 0x0ef7e347#32, 0x6e371ca5#32, 0x4ef7e357#32, 0x0ee5e365#32, 0x6e271fbd#32,
  0x6e371fff#32, 0x6e251fde#32, 0xf1020063#32, 0x540006a3#32, 0x14000002#32, 0xd503201f#32,
  0x6e201c90#32, 0x4cdf2c44#32, 0x6e104203#32, 0x4e2008a5#32, 0x4e2008c6#32, 0x4e2008e7#32,
  0x4e200884#32, 0x0ee3e380#32, 0x6e231e10#32, 0x4ee3e382#32, 0x6e0740f9#32, 0x4ef0e361#32,
  0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e0640d8#32, 0x6e3e1c21#32, 0x6e0540b7#32, 0x6e024011#32,
  0x6e221c12#32, 0x0ef9e29d#32, 0x6e391ce7#32, 0x6e311c21#32, 0x4ef9e29f#32, 0x6e321c21#32,
  0x0ee7e2be#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x0ef8e2d0#32, 0x6e381cc6#32,
  0x4ef8e2d8#32, 0x6e321c20#32, 0x4ee6e2a6#32, 0x6e301fbd#32, 0x6e381fff#32, 0x6e261fde#32,
  0x6e004012#32, 0x0ef3e000#32, 0x0ef7e347#32, 0x6e371ca5#32, 0x6e221e52#32, 0x4ef7e357#32,
  0x0ee5e365#32, 0x6e321c00#32, 0x6e271fbd#32, 0x6e371fff#32, 0x6e004000#32, 0x6e251fde#32,
  0xf1010063#32, 0x54fff9e2#32, 0x6e201c90#32, 0x6e104203#32, 0x0ee3e380#32, 0x6e231e10#32,
  0x4ee3e382#32, 0x4ef0e361#32, 0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e3e1c21#32, 0xb1010063#32,
  0x54000c20#32, 0xf100807f#32, 0x54000943#32, 0x54000520#32, 0x6e024011#32, 0x6e221c12#32,
  0x6e311c21#32, 0x4c406c44#32, 0x6e321c21#32, 0x4e2008a5#32, 0x4e2008c6#32, 0x4e200884#32,
  0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e0640d8#32, 0x6e0540b7#32, 0x6e321c20#32,
  0x0ef8e29d#32, 0x6e381cc6#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x4ef8e29f#32,
  0x0ee6e2be#32, 0x6e321c00#32, 0x0ef7e2c7#32, 0x6e371ca5#32, 0x6e004000#32, 0x4ef7e2d7#32,
  0x6e201c90#32, 0x4ee5e2a5#32, 0x6e104203#32, 0x6e271fbd#32, 0x6e371fff#32, 0x6e251fde#32,
  0x0ee3e340#32, 0x6e231e10#32, 0x4ee3e342#32, 0x0ef0e361#32, 0x6e3d1c00#32, 0x6e3f1c42#32,
  0x6e3e1c21#32, 0x14000036#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x4c40ac44#32,
  0x6e321c21#32, 0x4e2008a5#32, 0x4e200884#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32,
  0x6e0540b7#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32,
  0x6e004000#32, 0x0ef7e29d#32, 0x6e371ca5#32, 0x6e201c90#32, 0x6e104203#32, 0x4ef7e29f#32,
  0x0ee5e2be#32, 0x0ee3e2c0#32, 0x6e231e10#32, 0x4ee3e2c2#32, 0x4ef0e2a1#32, 0x6e3d1c00#32,
  0x6e3f1c42#32, 0x6e3e1c21#32, 0x14000017#32, 0xd503201f#32, 0x6e024011#32, 0x6e221c12#32,
  0x6e311c21#32, 0x4c407c44#32, 0x6e321c21#32, 0x4e200884#32, 0x0ef3e012#32, 0x6e084422#32,
  0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32,
  0x6e004000#32, 0x6e201c90#32, 0x6e104203#32, 0x0ee3e280#32, 0x6e231e10#32, 0x4ee3e282#32,
  0x0ef0e2a1#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x6e321c21#32, 0x0ef3e012#32,
  0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32,
  0x6e321c00#32, 0x6e004000#32, 0x4e200800#32, 0x4c007c00#32, 0xd65f03c0#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32]

theorem s_gcm_ghash_v8_4x : Slice 0x3990 w_gcm_ghash_v8_4x := by unfold Slice w_gcm_ghash_v8_4x; decide +kernel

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

end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesGcmCtFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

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

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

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
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

def stepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

/-- The successful branch of a memory instruction; any other instruction runs as it is. -/
def eff (i : Instr) (s : State) : State :=
  match i with
  | .ldpSimd sz vt1 vt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeVReg128 vt1
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
      (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + stepBytes sz))).advancePC
  | .stpSimd sz vt1 vt2 addr =>
    (wbk (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized sz
      ((evalAddrMode s addr).1 + stepBytes sz) (s.readVReg128 vt2))) (evalAddrMode s addr).2).advancePC
  | .ldrSimd sz vt addr =>
    ((wbk s (evalAddrMode s addr).2).writeVReg128 vt
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC
  | .strSimd sz vt addr =>
    (wbk (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
      (evalAddrMode s addr).2).advancePC
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    let sz := SimdMemSize.ofQ q
    let ea := s.readReg64 rn
    let total := nregs * sz.bytes
    let finish (s' : State) : State :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
        (s'.writeReg64 rn (ea + inc)).advancePC
      else s'.advancePC
    if isLoad then finish (simdLoadRegs sz s.mem nregs vt ea s)
    else finish (s.setMem (simdStoreRegs sz s.readVReg128 nregs vt ea s.mem))
  | i => execInstWithSvc id i s

/-- The accesses of `i` in `s` are permitted. -/
def Ok (i : Instr) (s : State) : Prop :=
  match i with
  | .ldpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .stpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .ldrSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true
  | .strSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
  | .simdLdSt1Multi isLoad q _ nregs rn _ _ _ =>
    checkRegSPAligned s rn = true ∧
      (if isLoad then s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
       else s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
  | _ => True

/-- What every instruction of a block satisfies. -/
def Good (i : Instr) : Prop :=
  ∀ (svc : State → State) (s : State), Ok i s →
    execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64

def chain (Q : State → Prop) : List Instr → State → Prop
  | [], s => Q s
  | i :: is, s => Ok i s ∧ chain Q is (eff i s)

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

theorem simdLoadRegs_status_pc (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).status = s.status ∧ (simdLoadRegs sz m n vt ea s).pc = s.pc
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_status_pc sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem writeReg64_status (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).status = s.status := by
  have := wbk_status s (some (r, x)); exact this
theorem writeReg64_pc (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).pc = s.pc := by
  have := wbk_pc s (some (r, x)); exact this

theorem good_multi (l q : Bool) (size : BitVec 2) (n : Nat) (rn : Reg) (post : Bool) (rm vt : BitVec 5) :
    Good (.simdLdSt1Multi l q size n rn post rm vt) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [execInstWithSvc, eff, h1, h2]
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_status, hp.1] <;> rfl
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_pc, hp.2] <;> rfl

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 67272)
    (hrel : (AesGcmDebianCt.opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 67272 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : AesGcmDebianCt.opensslDebianAesGcmCtText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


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

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-- The state after running a block. -/
def runI (is : List Instr) (s : State) : State := is.foldl (fun s i => eff i s) s

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

structure Acc where
  base : Option (BitVec 5)
  off : Nat
  len : Nat
  wr : Bool

def baseVal (s : State) : Option (BitVec 5) → BitVec 64
  | some n => s.regs.regs n
  | none => s.sp

def Perm0 (s0 : State) (a : Acc) : Prop :=
  if a.wr then s0.mem.canWrite (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true
  else s0.mem.canRead (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true

/-- `s` relates to the entry state `s0`: base register `n ∈ B` has advanced by `d n`. -/
structure Rel (B : List (BitVec 5)) (s0 : State) (d : BitVec 5 → Nat) (s : State) : Prop where
  regs : ∀ n ∈ B, s.regs.regs n = s0.regs.regs n + BitVec.ofNat 64 (d n)
  sp : s.sp = s0.sp
  al : s.spAligned = true
  mono : Mono s0.mem s.mem

def One (B : List (BitVec 5)) (i : Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) : Prop :=
  ∀ s0 s : State, Rel B s0 d s → (∀ a ∈ acc, Perm0 s0 a) → Ok i s ∧ Rel B s0 d' (eff i s)

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem addr_off {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (off : BitVec 64) :
    s.readReg64 (.gpr n) + off = baseVal s0 (some n) + BitVec.ofNat 64 (d n + off.toNat) := by
  rw [AesGcmCtFw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AesGcmCtFw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AesGcmCtFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AesGcmCtFw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AesGcmCtFw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [upd_ne _ _ h, upd_ne _ _ h]; exact r.regs k hk

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem perm_wr {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, true⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canWrite a len = true := by
  subst e; exact (r.mono _ _).2 h

theorem one_ldr_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldrd_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .D64 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 8, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldr_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of (rel_write r hn h31 off) rfl rfl (Mono.refl _)

theorem one_str_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.strSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_ldp_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) d d
      [⟨some n, d n + off.toNat, 16, false⟩, ⟨some n, d n + off.toNat + 16, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (addr_off r hn h31 off),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + off + 16#64 = _
    rw [addr_off r hn h31 off, BitVec.add_assoc, BitVec.ofNat_add (d n + off.toNat) 16]
  · exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldp_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldpSimd .Q128 a b (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, false⟩, ⟨some n, d n + 16, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (readGpr_base r hn h31),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + 16#64 = _
    rw [readGpr_base r hn h31, BitVec.add_assoc, BitVec.ofNat_add (d n) 16]
  · exact rel_of (rel_write r hn h31 off) rfl rfl (Mono.refl _)

theorem one_stp_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.stpSimd .Q128 a b (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, true⟩, ⟨some n, d n + 16, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_cons_self ..)) (readGpr_base r hn h31),
    perm_wr r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + 16#64 = _
    rw [readGpr_base r hn h31, BitVec.add_assoc, BitVec.ofNat_add (d n) 16]
  · have r1 : Rel B s0 d (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.readVReg128 a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.readVReg128 b))) :=
      rel_of r rfl rfl (Mono.trans (mono_write128 _ _ _) (mono_write128 _ _ _))
    exact rel_of (rel_write r1 hn h31 off) rfl rfl (Mono.refl _)

theorem one_ld1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_st1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_st1_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 vt) d (upd d n (d n + (16#64).toNat))
      [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.readVReg128 vt))) :=
    rel_of r rfl rfl (mono_write128 _ _ _)
  exact rel_of (rel_write r1 hn h31 16#64) rfl rfl (Mono.refl _)

theorem one_ld1_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz 1 (.gpr n) true 31#5 vt) d (upd d n (d n + (16#64).toNat))
      [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.writeVReg128 vt (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n)))) :=
    rel_of r rfl rfl (Mono.refl _)
  exact rel_of (rel_write r1 hn h31 16#64) rfl rfl (Mono.refl _)

theorem one_ld1_2 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz 2 (.gpr n) false rm vt) d d [⟨some n, d n, 32, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

/-- The `n` bytes at `b` may be read. -/
def Rd (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canRead (b + BitVec.ofNat 64 k) len = true

/-- The `n` bytes at `b` may be written. -/
def Wr (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canWrite (b + BitVec.ofNat 64 k) len = true

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

end AesGcmCtFw
end

section
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : AesGcmDebianCt.opensslDebianAesGcmCtLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 67272)
    (hrel : (AesGcmDebianCt.opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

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

/-- The registers, `sp` and flags of the results agree. -/
structure QEq (s₁ s₂ : State) : Prop where
  sp : s₁.sp = s₂.sp
  regs : s₁.regs = s₂.regs
  pstate : s₁.pstate = s₂.pstate

/-- The instructions of the kernel's blocks. -/
def pubOk : Instr → Bool
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .simdLdSt1Multi .. => true
  | .aes .. | .cryptoSha3FourReg .. | .simdExt .. | .simdImmShift ..
  | .simdPermute .. | .simdPmull .. | .simdThreeSame .. | .simdTwoRegMisc .. => true
  | .simdInsDup _ op _ imm4 _ _ => op || imm4 == 3#4
  | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalShift .. | .logicalImm .. | .bitfield ..
  | .condSelect .. | .dataProc2 _ .LSRV .. | .hint .. => true
  | _ => false

theorem readReg64_peq {s₁ s₂ : State} (h : QEq s₁ s₂) (r : Reg) : s₁.readReg64 r = s₂.readReg64 r := by
  unfold State.readReg64; rw [h.regs, h.sp]

theorem readReg32_peq {s₁ s₂ : State} (h : QEq s₁ s₂) (r : Reg) : s₁.readReg32 r = s₂.readReg32 r := by
  unfold State.readReg32; rw [readReg64_peq h]

theorem readReg_peq {s₁ s₂ : State} (h : QEq s₁ s₂) (w : RegWidth) (r : Reg) :
    s₁.readReg w r = s₂.readReg w r := by
  unfold State.readReg; cases w <;> simp only [readReg64_peq h, readReg32_peq h]

theorem addr_peq {s₁ s₂ : State} (h : QEq s₁ s₂) (a : AddrMode) :
    evalAddrMode s₁ a = evalAddrMode s₂ a := by
  cases a <;> simp [evalAddrMode, readReg64_peq h, readReg32_peq h]

/-- The same registers, stack pointer and flags. -/
def Same (s t : State) : Prop :=
  t.regs = s.regs ∧ t.sp = s.sp ∧ t.pstate = s.pstate ∧ t.mem = s.mem

theorem simdLoadRegs_same (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State), Same s (simdLoadRegs sz m n vt ea s)
  | 0, _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_same sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem same_ite {s a b : State} {c : Prop} [Decidable c] (h1 : Same s a) (h2 : Same s b) :
    Same s (if c then a else b) := by split <;> assumption

/-- Vector instructions other than loads and stores leave registers, `sp` and flags alone. -/
def isVec : Instr → Bool
  | .simdInsDup _ op _ imm4 _ _ => op || imm4 == 3#4
  | .aes .. | .cryptoSha3FourReg .. | .simdExt .. | .simdImmShift ..
  | .simdPermute .. | .simdPmull .. | .simdThreeSame .. | .simdTwoRegMisc .. => true
  | _ => false

set_option maxHeartbeats 4000000 in
theorem same_aes (op a b) (s : State) : Same s (execInstWithSvc id (.aes op a b) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_cryptoSha3FourReg (x a b c d) (s : State) : Same s (execInstWithSvc id (.cryptoSha3FourReg x a b c d) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdExt (q a b c d) (s : State) : Same s (execInstWithSvc id (.simdExt q a b c d) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdImmShift (q a b c d e f) (s : State) : Same s (execInstWithSvc id (.simdImmShift q a b c d e f) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

theorem same_simdInsDup (q op : Bool) (b : BitVec 5) (c : BitVec 4) (d e : BitVec 5)
    (h : (op || c == 3#4) = true) (s : State) :
    Same s (execInstWithSvc id (.simdInsDup q op b c d e) s) := by
  have h1 : (!op && c == 0b0111#4) = false := by
    cases op <;> simp_all
  have h2 : (!op && c == 0b0101#4) = false := by
    cases op <;> simp_all
  simp only [execInstWithSvc, h1, h2, Bool.false_and, Bool.false_eq_true, if_false]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split)

set_option maxHeartbeats 4000000 in
theorem same_simdPermute (q a b c d e) (s : State) : Same s (execInstWithSvc id (.simdPermute q a b c d e) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdPmull (q a b c d) (s : State) : Same s (execInstWithSvc id (.simdPmull q a b c d) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdThreeSame (q a b c d e f) (s : State) : Same s (execInstWithSvc id (.simdThreeSame q a b c d e f) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

set_option maxHeartbeats 4000000 in
theorem same_simdTwoRegMisc (q a b c d e) (s : State) : Same s (execInstWithSvc id (.simdTwoRegMisc q a b c d e) s) := by
  simp only [execInstWithSvc]
  repeat' (first | exact ⟨rfl, rfl, rfl, rfl⟩ | apply same_ite | split | dsimp only [applySimdResult, applySimdSatResult] | unfold applySimdResult applySimdSatResult)

theorem vec_same (i : Instr) (hi : isVec i = true) (s : State) : Same s (execInstWithSvc id i s) := by
  cases i <;> simp only [isVec, Bool.false_eq_true] at hi
  case aes => exact same_aes ..
  case cryptoSha3FourReg => exact same_cryptoSha3FourReg ..
  case simdExt => exact same_simdExt ..
  case simdImmShift => exact same_simdImmShift ..
  case simdInsDup => exact same_simdInsDup _ _ _ _ _ _ hi _
  case simdPermute => exact same_simdPermute ..
  case simdPmull => exact same_simdPmull ..
  case simdThreeSame => exact same_simdThreeSame ..
  case simdTwoRegMisc => exact same_simdTwoRegMisc ..


theorem qeq_write {s₁ s₂ : State} (h : QEq s₁ s₂) (r : Reg) (v : BitVec 64) :
    QEq (s₁.writeReg64 r v) (s₂.writeReg64 r v) := by
  cases r <;> simp only [State.writeReg64] <;> (try split)
  all_goals first
    | exact h
    | exact ⟨rfl, h.regs, h.pstate⟩
    | exact ⟨h.sp, by show _ = _; rw [h.regs], h.pstate⟩

theorem qeq_wbk {s₁ s₂ : State} (h : QEq s₁ s₂) (wb : Option (Reg × BitVec 64)) :
    QEq (wbk s₁ wb) (wbk s₂ wb) := by
  rcases wb with _ | ⟨r, v⟩
  · exact h
  · exact qeq_write h r v

theorem qeq_writeReg {s₁ s₂ : State} (h : QEq s₁ s₂) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    QEq (s₁.writeReg w r v) (s₂.writeReg w r v) := by
  unfold State.writeReg; exact qeq_write h r _

theorem qeq_adv {s₁ s₂ : State} (h : QEq s₁ s₂) : QEq s₁.advancePC s₂.advancePC :=
  ⟨h.sp, h.regs, h.pstate⟩

theorem qeq_same {s₁ s₂ t₁ t₂ : State} (h : QEq s₁ s₂) (h1 : Same s₁ t₁) (h2 : Same s₂ t₂) :
    QEq t₁ t₂ :=
  ⟨by rw [h1.2.1, h2.2.1, h.sp], by rw [h1.1, h2.1, h.regs], by rw [h1.2.2.1, h2.2.2.1, h.pstate]⟩

theorem qeq_setP {s₁ s₂ : State} (h : QEq s₁ s₂) (ps : PState) :
    QEq (s₁.setPState ps) (s₂.setPState ps) := ⟨h.sp, h.regs, rfl⟩

/-- Integer instructions. -/
def isInt : Instr → Bool
  | .addSubImm .. | .addSubShift .. | .moveWide .. | .logicalShift .. | .logicalImm .. | .bitfield ..
  | .condSelect .. | .dataProc2 _ .LSRV .. | .hint .. => true
  | _ => false

set_option maxHeartbeats 4000000 in
theorem int_qeq (i : Instr) (hi : isInt i = true) {s₁ s₂ : State} (h : QEq s₁ s₂) :
    QEq (execInstWithSvc id i s₁) (execInstWithSvc id i s₂) := by
  cases i <;> simp only [isInt, Bool.false_eq_true] at hi
  all_goals
    simp only [execInstWithSvc, execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execCondSelect, execDataProc2, readReg_peq h,
      readReg64_peq h, readReg32_peq h, h.pstate]
  all_goals
    repeat' (first | exact h | apply qeq_adv | apply qeq_setP | apply qeq_writeReg | apply qeq_write | split | exact ⟨h.sp, h.regs, rfl⟩)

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

theorem qeq_vreg {s₁ s₂ : State} (h : QEq s₁ s₂) (i : BitVec 5) (a b : BitVec 128) :
    QEq (s₁.writeVReg128 i a) (s₂.writeVReg128 i b) := ⟨h.sp, h.regs, h.pstate⟩

theorem eff_qeq (i : Instr) (hi : pubOk i = true) {s₁ s₂ : State} (h : QEq s₁ s₂) :
    QEq (eff i s₁) (eff i s₂) := by
  by_cases hv : isVec i = true
  · have e : ∀ s : State, eff i s = execInstWithSvc id i s := by
      intro s; cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
    rw [e, e]; exact qeq_same h (vec_same i hv _) (vec_same i hv _)
  by_cases hn : isInt i = true
  · have e : ∀ s : State, eff i s = execInstWithSvc id i s := by
      intro s; cases i <;> first | rfl | (simp only [isInt, Bool.false_eq_true] at hn)
    rw [e, e]; exact int_qeq i hn h
  cases i with
  | ldpSimd sz a b addr =>
    simp only [eff, addr_peq h addr]
    exact qeq_adv (qeq_vreg (qeq_vreg (qeq_wbk h _) _ _ _) _ _ _)
  | ldrSimd sz a addr =>
    simp only [eff, addr_peq h addr]
    exact qeq_adv (qeq_vreg (qeq_wbk h _) _ _ _)
  | stpSimd sz a b addr =>
    simp only [eff, addr_peq h addr]
    refine qeq_adv (qeq_wbk ?_ _)
    exact ⟨h.sp, h.regs, h.pstate⟩
  | strSimd sz a addr =>
    simp only [eff, addr_peq h addr]
    refine qeq_adv (qeq_wbk ?_ _)
    exact ⟨h.sp, h.regs, h.pstate⟩
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    simp only [eff, readReg64_peq h]
    cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact ⟨h.sp, h.regs, h.pstate⟩
    · refine qeq_adv (qeq_write ?_ _ _)
      exact ⟨h.sp, h.regs, h.pstate⟩
    all_goals
      have h1 := simdLoadRegs_same (SimdMemSize.ofQ q) s₁.mem nregs vt (s₂.readReg64 rn) s₁
      have h2 := simdLoadRegs_same (SimdMemSize.ofQ q) s₂.mem nregs vt (s₂.readReg64 rn) s₂
      have h3 := qeq_same h h1 h2
    · exact qeq_adv h3
    · exact qeq_adv (qeq_write h3 _ _)
  | dataProc2 w op rd rn rm => cases op <;> simp_all [pubOk, isInt]
  | _ => simp_all [pubOk, isVec, isInt]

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

def intDest : Instr → Option Reg
  | .addSubImm _ _ rd _ _ _ => some rd
  | .addSubShift _ _ rd _ _ _ _ => some rd
  | .moveWide _ _ rd _ _ => some rd
  | .logicalShift _ _ rd _ _ _ _ => some rd
  | .logicalImm _ _ rd _ _ => some rd
  | .bitfield _ _ rd _ _ _ => some rd
  | .condSelect _ _ rd _ _ _ => some rd
  | .dataProc2 _ _ rd _ _ => some rd
  | _ => none

/-- `t` has the memory of `s`, and its `sp` and register `n` unless `r` names them. -/
def Fr1 (r : Option Reg) (s t : State) : Prop :=
  t.mem = s.mem ∧ (r ≠ some .sp → t.sp = s.sp) ∧
    ∀ n : BitVec 5, r ≠ some (.gpr n) → t.regs.regs n = s.regs.regs n

theorem fr1_refl (r : Option Reg) (s : State) : Fr1 r s s := ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem writeReg64_fr (s : State) (r : Reg) (v : BitVec 64) : Fr1 (some r) s (s.writeReg64 r v) := by
  cases r with
  | gpr i =>
    simp only [State.writeReg64]
    split
    · exact fr1_refl _ _
    · refine ⟨rfl, fun _ => rfl, fun n hn => ?_⟩
      have hne : n ≠ i := fun e => hn (by rw [e])
      have := AesGcmCtFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs i v
      rw [AesGcmCtFw.mkS_self, if_neg (by simp_all)] at this
      have e : s.writeReg64 (.gpr i) v = { s with regs := ⟨upd s.regs.regs i v⟩ } := this
      simp only [State.writeReg64] at e
      rw [if_neg (by simp_all)] at e
      rw [e]; exact upd_ne _ _ hne
  | sp => exact ⟨rfl, fun h => absurd rfl h, fun _ _ => rfl⟩
  | xzr => exact fr1_refl _ _

set_option maxHeartbeats 4000000 in
theorem int_frame (i : Instr) (hi : isInt i = true) (s : State) : Fr1 (intDest i) s (eff i s) := by
  have e : eff i s = execInstWithSvc id i s := by
    cases i <;> first | rfl | (simp only [isInt, Bool.false_eq_true] at hi)
  rw [e]
  have w : ∀ (t : State) (r : Reg) (wd : RegWidth) (v : BitVec 64), Fr1 (some r) s t →
      Fr1 (some r) s (t.writeReg wd r v) := fun t r wd v h => by
    have k := writeReg64_fr t r (match wd with | .W32 => (v.truncate 32).zeroExtend 64 | .W64 => v)
    exact ⟨k.1.trans h.1, fun x => (k.2.1 x).trans (h.2.1 x),
      fun n x => (k.2.2 n x).trans (h.2.2 n x)⟩
  have a : ∀ (t : State) (r : Option Reg), Fr1 r s t → Fr1 r s t.advancePC := fun _ _ h => h
  have p : ∀ (t : State) (r : Option Reg) (ps : PState), Fr1 r s t → Fr1 r s (t.setPState ps) :=
    fun _ _ _ h => h
  cases i <;> simp only [isInt, Bool.false_eq_true] at hi
  all_goals
    simp only [execInstWithSvc, execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execCondSelect, execDataProc2, intDest]
  all_goals
    repeat' (first
      | with_reducible apply a | with_reducible apply p | with_reducible apply w
      | with_reducible exact writeReg64_fr _ _ _ | with_reducible exact fr1_refl _ _ | split)

def isGpr (d : Option Reg) (r : BitVec 5) : Bool :=
  match d with | some (.gpr n) => n == r | _ => false

def notSp (d : Option Reg) : Bool := match d with | some .sp => false | _ => true

theorem notSp_ne {d : Option Reg} (h : notSp d = true) : d ≠ some .sp := by
  intro e; rw [e] at h; cases h

/-- `i` may change general register `r`. -/
def writesReg (i : Instr) (r : BitVec 5) : Bool :=
  if isVec i then false
  else if isInt i then isGpr (intDest i) r
  else match i with
    | .ldrSimd _ _ a | .strSimd _ _ a | .ldpSimd _ _ _ a | .stpSimd _ _ _ a =>
      match a with
      | .Offset .. => false
      | .PostIndex (.gpr n) _ => n == r
      | .PreIndex (.gpr n) _ => n == r
      | .PostIndex .sp _ => false
      | .PreIndex .sp _ => false
      | _ => true
    | .simdLdSt1Multi _ _ _ _ rn postIdx _ _ =>
      if postIdx then (match rn with | .gpr n => n == r | .sp => false | .xzr => false) else false
    | _ => true

theorem wbk_regs (s : State) (b : Reg) (v : BitVec 64) (r : BitVec 5) (h : b ≠ .gpr r) :
    (wbk s (some (b, v))).regs.regs r = s.regs.regs r :=
  (writeReg64_fr s b v).2.2 r (fun e => h (Option.some.inj e))

theorem eff_regs (i : Instr) (r : BitVec 5) (h : writesReg i r = false) (s : State) :
    (eff i s).regs.regs r = s.regs.regs r := by
  by_cases hv : isVec i = true
  · have e : eff i s = execInstWithSvc id i s := by
      cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
    rw [e, (vec_same i hv s).1]
  by_cases hn : isInt i = true
  · refine (int_frame i hn s).2.2 r (fun e => ?_)
    unfold writesReg at h
    rw [if_neg hv, if_pos hn, e] at h
    simp [isGpr] at h
  unfold writesReg at h
  rw [if_neg hv, if_neg hn] at h
  have addr : ∀ a : AddrMode, (match a with
      | .Offset .. => false
      | .PostIndex (.gpr n) _ => n == r
      | .PreIndex (.gpr n) _ => n == r
      | .PostIndex .sp _ => false
      | .PreIndex .sp _ => false
      | _ => true) = false → ∀ t : State,
      (wbk t (evalAddrMode t a).2).regs.regs r = t.regs.regs r := by
    intro a ha t
    cases a with
    | Offset b o => rfl
    | PostIndex b o =>
      cases b with
      | gpr n => exact wbk_regs _ _ _ _ (fun e => by cases e; simp at ha)
      | sp => exact wbk_regs _ _ _ _ (fun e => by cases e)
      | xzr => simp at ha
    | PreIndex b o =>
      cases b with
      | gpr n => exact wbk_regs _ _ _ _ (fun e => by cases e; simp at ha)
      | sp => exact wbk_regs _ _ _ _ (fun e => by cases e)
      | xzr => simp at ha
    | UnscaledOffset => simp at ha
    | RegOffset => simp at ha
  cases i with
  | ldpSimd sz a b ad => exact addr ad h s
  | ldrSimd sz a ad => exact addr ad h s
  | stpSimd sz a b ad =>
    exact addr ad h (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s ad).1
      (s.readVReg128 a)).writeSimdSized sz ((evalAddrMode s ad).1 + stepBytes sz)
      (s.readVReg128 b)))
  | strSimd sz a ad =>
    exact addr ad h (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s ad).1 (s.readVReg128 a)))
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
    have fin : ∀ t : State, t.regs = s.regs → ∀ v : BitVec 64,
        ((if postIdx then (t.writeReg64 rn v).advancePC else t.advancePC) : State).regs.regs r =
          s.regs.regs r := by
      intro t ht v
      cases postIdx with
      | false => show t.regs.regs r = _; rw [ht]
      | true =>
        show (t.writeReg64 rn v).regs.regs r = _
        rw [(writeReg64_fr t rn v).2.2 r (fun e => ?_), ht]
        cases Option.some.inj e
        simp at h
    cases isLoad with
    | true =>
      exact fin _ (simdLoadRegs_same (SimdMemSize.ofQ q) s.mem nregs vt (s.readReg64 rn) s).1 _
    | false =>
      exact fin (s.setMem (simdStoreRegs (SimdMemSize.ofQ q) s.readVReg128 nregs vt
        (s.readReg64 rn) s.mem)) rfl _
  | _ => simp [isVec, isInt] at h hv hn ⊢ <;> simp_all

theorem runI_cons (i : Instr) (is : List Instr) (s : State) :
    runI (i :: is) s = runI is (eff i s) := rfl

theorem runI_regs (r : BitVec 5) : ∀ (is : List Instr) (s : State),
    is.all (fun i => !writesReg i r) = true → (runI is s).regs.regs r = s.regs.regs r
  | [], _, _ => rfl
  | i :: is, s, h => by
    rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [runI_cons, runI_regs r is _ h.2, eff_regs i r h.1]

theorem runI_filter : ∀ (is : List Instr) (s t : State), is.all pubOk = true → QEq s t →
    QEq (runI is s) (runI (is.filter fun i => !isVec i) t)
  | [], _, _, _, h => h
  | i :: is, s, t, hp, h => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    by_cases hv : isVec i = true
    · rw [List.filter_cons_of_neg (by simp [hv]), runI_cons]
      refine runI_filter is _ t hp.2 ?_
      have e : eff i s = execInstWithSvc id i s := by
        cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
      have S := vec_same i hv s
      rw [← e] at S
      exact ⟨S.2.1.trans h.sp, S.1.trans h.regs, S.2.2.1.trans h.pstate⟩
    · rw [List.filter_cons_of_pos (by simp [hv]), runI_cons, runI_cons]
      exact runI_filter is _ _ hp.2 (eff_qeq i hp.1 h)

/-! ## Permissions of a block -/

def pureOk (B : List (BitVec 5)) (i : Instr) : Bool :=
  (isVec i || (isInt i && notSp (intDest i))) && B.all (fun n => !writesReg i n)

abbrev Disp := BitVec 5 → Nat

def pureStep (B : List (BitVec 5)) (i : Instr) (d : Disp) : Option (Disp × List Acc) :=
  if pureOk B i then some (d, []) else none

def based (B : List (BitVec 5)) (n : BitVec 5) : Bool := decide (n ∈ B) && n != 31#5

def stepD (B : List (BitVec 5)) (i : Instr) (d : Disp) : Option (Disp × List Acc) :=
  match i with
  | .ldrSimd .Q128 _ (.Offset (.gpr n) off) =>
    if based B n then some (d, [⟨some n, d n + off.toNat, 16, false⟩]) else none
  | .ldrSimd .D64 _ (.Offset (.gpr n) off) =>
    if based B n then some (d, [⟨some n, d n + off.toNat, 8, false⟩]) else none
  | .ldrSimd .Q128 _ (.PostIndex (.gpr n) off) =>
    if based B n then some (upd d n (d n + off.toNat), [⟨some n, d n, 16, false⟩]) else none
  | .strSimd .Q128 _ (.Offset (.gpr n) off) =>
    if based B n then some (d, [⟨some n, d n + off.toNat, 16, true⟩]) else none
  | .ldpSimd .Q128 _ _ (.Offset (.gpr n) off) =>
    if based B n then some (d, [⟨some n, d n + off.toNat, 16, false⟩,
      ⟨some n, d n + off.toNat + 16, 16, false⟩]) else none
  | .ldpSimd .Q128 _ _ (.PostIndex (.gpr n) off) =>
    if based B n then some (upd d n (d n + off.toNat), [⟨some n, d n, 16, false⟩,
      ⟨some n, d n + 16, 16, false⟩]) else none
  | .stpSimd .Q128 _ _ (.PostIndex (.gpr n) off) =>
    if based B n then some (upd d n (d n + off.toNat), [⟨some n, d n, 16, true⟩,
      ⟨some n, d n + 16, 16, true⟩]) else none
  | .simdLdSt1Multi true true _ 1 (.gpr n) false _ _ =>
    if based B n then some (d, [⟨some n, d n, 16, false⟩]) else none
  | .simdLdSt1Multi false true _ 1 (.gpr n) false _ _ =>
    if based B n then some (d, [⟨some n, d n, 16, true⟩]) else none
  | .simdLdSt1Multi false true _ 1 (.gpr n) true rm _ =>
    if based B n && rm == 31#5 then
      some (upd d n (d n + (16#64).toNat), [⟨some n, d n, 16, true⟩]) else none
  | .simdLdSt1Multi true true _ 1 (.gpr n) true rm _ =>
    if based B n && rm == 31#5 then
      some (upd d n (d n + (16#64).toNat), [⟨some n, d n, 16, false⟩]) else none
  | .simdLdSt1Multi true true _ 2 (.gpr n) false _ _ =>
    if based B n then some (d, [⟨some n, d n, 32, false⟩]) else none
  | i => pureStep B i d

theorem pure_one {B : List (BitVec 5)} {i : Instr} {d d' : Disp} {acc : List Acc}
    (h : pureStep B i d = some (d', acc)) : One B i d d' acc := by
  unfold pureStep at h
  split at h
  case isFalse => cases h
  case isTrue hp =>
    cases h
    unfold pureOk at hp
    rw [Bool.and_eq_true, Bool.or_eq_true] at hp
    obtain ⟨hk, hB⟩ := hp
    have regs : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n := fun s n hn =>
      eff_regs i n (by simpa using List.all_eq_true.mp hB n hn) s
    refine one_pure (fun s => ?_) (fun s => ?_) regs
    · rcases hk with hv | hn
      · cases i <;> first | trivial | (simp only [isVec, Bool.false_eq_true] at hv)
      · rw [Bool.and_eq_true] at hn
        have hn := hn.1
        cases i <;> first | trivial | (simp only [isInt, Bool.false_eq_true] at hn)
    · rcases hk with hv | hn
      · have e : eff i s = execInstWithSvc id i s := by
          cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
        have S := vec_same i hv s
        rw [← e] at S
        exact ⟨S.2.1, S.2.2.2⟩
      · rw [Bool.and_eq_true] at hn
        have F := int_frame i hn.1 s
        exact ⟨F.2.1 (notSp_ne hn.2), F.1⟩

theorem based_spec {B : List (BitVec 5)} {n : BitVec 5} (h : based B n = true) :
    n ∈ B ∧ n ≠ 31#5 := by
  unfold based at h
  rw [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact h

theorem stepD_one {B : List (BitVec 5)} {i : Instr} {d d' : Disp} {acc : List Acc}
    (h : stepD B i d = some (d', acc)) : One B i d d' acc := by
  unfold stepD at h
  split at h
  all_goals first
    | exact pure_one h
    | skip
  all_goals
    split at h
    case isFalse => cases h
  all_goals rename_i hb
  all_goals cases h
  all_goals first
    | exact one_ldr_off _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ldrd_off _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ldr_post _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_str_off _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ldp_off _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ldp_post _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_stp_post _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ld1 _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_st1 _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ld1_2 _ _ _ _ (based_spec hb).1 (based_spec hb).2
    | skip
  all_goals
    rw [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨hb, rfl⟩ := hb
    first
    | exact one_st1_post _ _ _ (based_spec hb).1 (based_spec hb).2
    | exact one_ld1_post _ _ _ (based_spec hb).1 (based_spec hb).2

/-- Offsets `[lo, hi)` from register `base` may be read (`wr = false`) or written. -/
structure Rg where
  base : BitVec 5
  lo : Nat
  hi : Nat
  wr : Bool

def Rg.Ok (s : State) (r : Rg) : Prop :=
  ∀ off len : Nat, r.lo ≤ off → off + len ≤ r.hi → Perm0 s ⟨some r.base, off, len, r.wr⟩

def covers (r : Rg) (a : Acc) : Bool :=
  a.base == some r.base && a.wr == r.wr && decide (r.lo ≤ a.off) && decide (a.off + a.len ≤ r.hi)

theorem rg_rd {s : State} {b : BitVec 5} {n : Nat} (h : Rd s.mem (baseVal s (some b)) n) :
    Rg.Ok s ⟨b, 0, n, false⟩ := fun off len _ hh => h.perm hh

theorem rg_wr {s : State} {b : BitVec 5} {n : Nat} (h : Wr s.mem (baseVal s (some b)) n) :
    Rg.Ok s ⟨b, 0, n, true⟩ := fun off len _ hh => h.perm hh

/-! ## Slices -/

theorem take_drop_flat {W : List (BitVec 32)} :
    ∀ (k : Nat) (W : List (BitVec 32)),
      (W.flatMap bytesOfWordLE).drop (4 * k) = (W.drop k).flatMap bytesOfWordLE
  | 0, W => by simp
  | k + 1, [] => by simp
  | k + 1, w :: W => by
    rw [List.flatMap_cons, show 4 * (k + 1) = (bytesOfWordLE w).length + 4 * k by
        rw [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left, List.drop_succ_cons]
    exact take_drop_flat (W := W) k W

theorem take_flat :
    ∀ (k : Nat) (W : List (BitVec 32)),
      (W.flatMap bytesOfWordLE).take (4 * k) = (W.take k).flatMap bytesOfWordLE
  | 0, W => by simp
  | k + 1, [] => by simp
  | k + 1, w :: W => by
    rw [List.flatMap_cons, show 4 * (k + 1) = (bytesOfWordLE w).length + 4 * k by
        rw [length_bytesOfWordLE]; omega,
      List.take_length_add_append, List.take_succ_cons, List.flatMap_cons, take_flat k W]

theorem slice_sub {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k : Nat)
    (V : List (BitVec 32)) {G : Nat} (hG : G = F + 4 * k) (hk : k + V.length ≤ W.length)
    (hV : (W.drop k).take V.length = V) : Slice G V := by
  unfold Slice at S ⊢
  have e : (AesGcmDebianCt.opensslDebianAesGcmCtPlacedCode.drop G).take (4 * V.length) =
      (((AesGcmDebianCt.opensslDebianAesGcmCtPlacedCode.drop F).take (4 * W.length)).drop
        (4 * k)).take (4 * V.length) := by
    rw [List.drop_take, List.take_take, List.drop_drop, ← hG,
      Nat.min_eq_left (by omega)]
  rw [e, S, take_drop_flat (W := W), take_flat, hV]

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

structure Ag (P : List (BitVec 5)) (fl : Bool) (s t : State) : Prop where
  sp : s.sp = t.sp
  regs : ∀ n ∈ P, s.regs.regs n = t.regs.regs n
  flags : fl = true → s.pstate = t.pstate

def addrRegs : AddrMode → List Reg
  | .Offset b _ => [b]
  | .UnscaledOffset b _ => [b]
  | .PreIndex b _ => [b]
  | .PostIndex b _ => [b]
  | .RegOffset b i _ _ => [b, i]

/-- The general registers whose values an instruction's address or integer result depends on. -/
def srcs : Instr → List Reg
  | .ldrSimd _ _ a | .strSimd _ _ a | .ldpSimd _ _ _ a | .stpSimd _ _ _ a => addrRegs a
  | .simdLdSt1Multi _ _ _ _ rn post rm _ =>
    rn :: (if post && rm != 31#5 then [Reg.fromZRBits rm] else [])
  | .addSubImm _ _ _ rn _ _ => [rn]
  | .addSubShift _ _ _ rn rm _ _ => [rn, rm]
  | .moveWide _ _ rd _ _ => [rd]
  | .logicalShift _ _ _ rn rm _ _ => [rn, rm]
  | .logicalImm _ _ _ rn _ => [rn]
  | .bitfield _ _ rd rn _ _ => [rd, rn]
  | .condSelect _ _ _ rn rm _ => [rn, rm]
  | .dataProc2 _ _ _ rn rm => [rn, rm]
  | _ => []

/-- Sources that need to be public: a move or bit-field that overwrites its destination does not
read it. -/
def reads : Instr → List Reg
  | .moveWide _ .MOVZ _ _ _ => []
  | .bitfield _ .UBFM _ rn _ _ => [rn]
  | i => srcs i

def usesF : Instr → Bool
  | .condSelect .. => true
  | _ => false

def setsF : Instr → Bool
  | .addSubImm _ op _ _ _ _ => op == .SUBS
  | .addSubShift _ op _ _ _ _ _ => op == .SUBS
  | _ => false

def regPub (P : List (BitVec 5)) : Reg → Bool
  | .gpr n => decide (n ∈ P) || n == 31#5
  | _ => true

def newPub : Reg → List (BitVec 5)
  | .gpr n => if n = 31#5 then [] else [n]
  | _ => []

def destP (i : Instr) : List (BitVec 5) :=
  match intDest i with
  | some r => newPub r
  | none => []

/-- No logical instruction that reads the flags back into them. -/
def logicOk : Instr → Bool
  | .logicalShift _ op _ _ _ _ _ => op != .ANDS && op != .BICS
  | .logicalImm _ op _ _ _ => op != .ANDS && op != .BICS
  | _ => true

def checkStep (P : List (BitVec 5)) (fl : Bool) (i : Instr) : Option (List (BitVec 5) × Bool) :=
  if pubOk i && logicOk i && (reads i).all (regPub P) && (!usesF i || fl) then
    some (destP i ++ P, fl || setsF i) else none

def checkRun (P : List (BitVec 5)) (fl : Bool) : List Instr → Option (List (BitVec 5) × Bool)
  | [] => some (P, fl)
  | i :: is =>
    match checkStep P fl i with
    | some (P', fl') => checkRun P' fl' is
    | none => none

theorem read_pub {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (r : Reg)
    (hr : regPub P r = true) : s.readReg64 r = t.readReg64 r := by
  cases r with
  | gpr n =>
    unfold State.readReg64
    simp only
    by_cases e : n = 31#5
    · subst e; rfl
    · unfold regPub at hr
      rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hr
      have := h.regs n (hr.resolve_right e)
      simp only [RegFile.read, this]
  | sp => exact h.sp
  | xzr => rfl

theorem ag_write {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (r : Reg)
    (v : BitVec 64) : Ag (newPub r ++ P) fl (s.writeReg64 r v) (t.writeReg64 r v) := by
  cases r with
  | gpr d =>
    by_cases e31 : d = 31#5
    · have z : ∀ u : State, u.writeReg64 (.gpr d) v = u := fun u => by
        simp [State.writeReg64, e31]
      rw [z, z]
      simpa [newPub, e31] using h
    have F1 := writeReg64_fr s (.gpr d) v
    have F2 := writeReg64_fr t (.gpr d) v
    refine ⟨?_, ?_, ?_⟩
    · rw [F1.2.1 (by simp), F2.2.1 (by simp)]; exact h.sp
    · intro n hn
      by_cases e : d = n
      · subst e
        have w : ∀ u : State, (u.writeReg64 (.gpr d) v).regs.regs d = v := fun u => by
          have := AesGcmCtFw.mkS_writeGpr u u.pc u.regs.regs u.sp u.pstate u.mem u.vregs.regs d v
          rw [AesGcmCtFw.mkS_self, if_neg e31] at this
          rw [this]; exact upd_same _ _ _
        rw [w, w]
      · rw [F1.2.2 n (by simp [e]), F2.2.2 n (by simp [e])]
        simp only [newPub, if_neg e31, List.singleton_append, List.mem_cons] at hn
        exact h.regs n (hn.resolve_left (Ne.symm e))
    · intro hf
      have p : ∀ u : State, (u.writeReg64 (.gpr d) v).pstate = u.pstate := fun u => by
        simp [State.writeReg64, apply_ite State.pstate]
      rw [p, p]; exact h.flags hf
  | sp => exact ⟨rfl, h.regs, h.flags⟩
  | xzr => exact h

theorem ag_writeW {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (w : RegWidth)
    (r : Reg) (v : BitVec 64) : Ag (newPub r ++ P) fl (s.writeReg w r v) (t.writeReg w r v) := by
  unfold State.writeReg; exact ag_write h r _

theorem ag_adv {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) :
    Ag P fl s.advancePC t.advancePC := ⟨h.sp, h.regs, h.flags⟩

theorem ag_setP {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (ps : PState) :
    Ag P true (s.setPState ps) (t.setPState ps) := ⟨h.sp, h.regs, fun _ => rfl⟩

theorem ag_same {P : List (BitVec 5)} {fl : Bool} {s t s' t' : State} (h : Ag P fl s t)
    (h1 : Same s s') (h2 : Same t t') : Ag P fl s' t' :=
  ⟨by rw [h1.2.1, h2.2.1]; exact h.sp, fun n hn => by rw [h1.1, h2.1]; exact h.regs n hn,
    fun hf => by rw [h1.2.2.1, h2.2.2.1]; exact h.flags hf⟩

theorem ag_wbk {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t)
    (wb : Option (Reg × BitVec 64)) : Ag P fl (wbk s wb) (wbk t wb) := by
  rcases wb with _ | ⟨r, v⟩
  · exact h
  · have k := ag_write h r v
    exact ⟨k.sp, fun n hn => k.regs n (List.mem_append_right _ hn), k.flags⟩

theorem ag_weaken {P Q : List (BitVec 5)} {fl fl' : Bool} {s t : State} (h : Ag P fl s t)
    (hs : ∀ n ∈ Q, n ∈ P) (hf : fl' = true → fl = true) : Ag Q fl' s t :=
  ⟨h.sp, fun n hn => h.regs n (hs n hn), fun x => h.flags (hf x)⟩

theorem addr_ag {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (a : AddrMode)
    (hr : (addrRegs a).all (regPub P) = true) : evalAddrMode s a = evalAddrMode t a := by
  have k := List.all_eq_true.mp hr
  cases a <;> simp only [addrRegs, List.mem_cons, List.not_mem_nil, or_false] at k
  all_goals
    first
    | (have e := read_pub h _ (k _ rfl); simp only [evalAddrMode, e])
    | (have e1 := read_pub h _ (k _ (Or.inl rfl)); have e2 := read_pub h _ (k _ (Or.inr rfl))
       simp only [evalAddrMode, e1, e2])

set_option maxHeartbeats 4000000 in
theorem ag_int {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (i : Instr)
    (hi : isInt i = true) (ho : logicOk i = true) (hr : (reads i).all (regPub P) = true) (hf : usesF i = true → fl = true) :
    Ag (destP i ++ P) (fl || setsF i) (execInstWithSvc id i s) (execInstWithSvc id i t) := by
  have k := List.all_eq_true.mp hr
  have r64 : ∀ r ∈ reads i, t.readReg64 r = s.readReg64 r := fun r hm =>
    (read_pub h r (k r hm)).symm
  have rw_ : ∀ r ∈ reads i, ∀ w, t.readReg w r = s.readReg w r := fun r hm w => by
    unfold State.readReg State.readReg32; cases w <;> simp only [r64 r hm]
  have keep : ∀ b : Bool, b = false → (fl || b) = true → fl = true := fun b hb x => by
    rw [hb, Bool.or_false] at x; exact x
  cases i with
  | addSubImm w op rd rn imm12 sh =>
    have e := rw_ rn (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execAddSubImm, e, destP, intDest]
    cases op <;> simp only [evalAddSub] <;> cases w <;>
      first
      | exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
      | exact ag_weaken (ag_adv (ag_setP (ag_writeW h _ _ _) _)) (fun _ x => x) (fun _ => rfl)
      | exact ag_weaken (ag_setP (ag_adv (ag_writeW h _ _ _)) _) (fun _ x => x) (fun _ => rfl)
  | addSubShift w op rd rn rm sh am =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execAddSubShift, e1, e2, destP, intDest]
    cases op <;> simp only [evalAddSub] <;> cases w <;>
      first
      | exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
      | exact ag_weaken (ag_adv (ag_setP (ag_writeW h _ _ _) _)) (fun _ x => x) (fun _ => rfl)
      | exact ag_weaken (ag_setP (ag_adv (ag_writeW h _ _ _)) _) (fun _ x => x) (fun _ => rfl)
  | moveWide w op rd imm hw =>
    cases op with
    | MOVZ =>
      simp only [execInstWithSvc, execMoveWide, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | MOVN =>
      simp only [execInstWithSvc, execMoveWide, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | MOVK =>
      have e := rw_ rd (by simp [reads, srcs]) w
      simp only [execInstWithSvc, execMoveWide, e, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | logicalShift w op rd rn rm sh am =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execLogicalShift, e1, e2, destP, intDest]
    cases op <;> first | exact absurd ho Bool.false_ne_true | skip
    all_goals cases w <;>
      simp only [evalLogical, Bool.false_eq_true, if_false] <;>
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | logicalImm w op rd rn mask =>
    have e := rw_ rn (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execLogicalImm, e, destP, intDest]
    cases op <;> first | exact absurd ho Bool.false_ne_true | skip
    all_goals cases w <;>
      simp only [evalLogical, Bool.false_eq_true, if_false] <;>
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | bitfield w op rd rn immr imms =>
    cases op with
    | UBFM =>
      have e := rw_ rn (by simp [reads]) w
      have ig : ∀ x y z : BitVec 64, evalBitfield w .UBFM x z immr imms =
          evalBitfield w .UBFM y z immr imms := fun x y z => by cases w <;> rfl
      simp only [execInstWithSvc, execBitfield, e, destP, intDest]
      rw [ig (t.readReg w rd) (s.readReg w rd)]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | SBFM =>
      have e1 := rw_ rd (by simp [reads, srcs]) w
      have e2 := rw_ rn (by simp [reads, srcs]) w
      simp only [execInstWithSvc, execBitfield, e1, e2, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
    | BFM =>
      have e1 := rw_ rd (by simp [reads, srcs]) w
      have e2 := rw_ rn (by simp [reads, srcs]) w
      simp only [execInstWithSvc, execBitfield, e1, e2, destP, intDest]
      exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | condSelect w op rd rn rm c =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    have ps : t.pstate = s.pstate := (h.flags (hf rfl)).symm
    simp only [execInstWithSvc, execCondSelect, e1, e2, ps, destP, intDest]
    exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | dataProc2 w op rd rn rm =>
    have e1 := rw_ rn (by simp [reads, srcs]) w
    have e2 := rw_ rm (by simp [reads, srcs]) w
    simp only [execInstWithSvc, execDataProc2, e1, e2, destP, intDest]
    exact ag_weaken (ag_adv (ag_writeW h _ _ _)) (fun _ x => x) (keep _ rfl)
  | hint imm =>
    simp only [execInstWithSvc, destP, intDest, List.nil_append]
    exact ag_weaken (ag_adv h) (fun _ x => x) (keep _ rfl)
  | _ => simp [isInt] at hi

theorem leak_ag {P : List (BitVec 5)} {fl : Bool} {s t : State} (h : Ag P fl s t) (i : Instr)
    (hp : pubOk i = true) (hr : (reads i).all (regPub P) = true) :
    leakedValues i s = leakedValues i t := by
  cases i <;> simp only [pubOk, Bool.false_eq_true] at hp
  case ldpSimd sz a b ad => simp only [leakedValues, addr_ag h ad hr]
  case stpSimd sz a b ad => simp only [leakedValues, addr_ag h ad hr]
  case ldrSimd sz a ad => simp only [leakedValues, addr_ag h ad hr]
  case strSimd sz a ad => simp only [leakedValues, addr_ag h ad hr]
  case simdLdSt1Multi l q sz n rn post rm vt =>
    have e := read_pub h rn (List.all_eq_true.mp hr rn (by simp [reads, srcs]))
    simp only [leakedValues, e]
  case dataProc2 w op rd rn rm => cases op <;> first | rfl | (simp [pubOk] at hp)
  all_goals rfl

/-- The results of a checked instruction are public again. -/
theorem ag_step {P Q : List (BitVec 5)} {fl fl' : Bool} {s t : State} (i : Instr)
    (hc : checkStep P fl i = some (Q, fl')) (h : Ag P fl s t) :
    leakedValues i s = leakedValues i t ∧ Ag Q fl' (eff i s) (eff i t) := by
  unfold checkStep at hc
  split at hc
  case isFalse => cases hc
  case isTrue g =>
    cases hc
    simp only [Bool.and_eq_true] at g
    obtain ⟨⟨⟨hp, ho⟩, hr⟩, hf⟩ := g
    refine ⟨leak_ag h i hp hr, ?_⟩
    by_cases hn : isInt i = true
    · have e : ∀ u : State, eff i u = execInstWithSvc id i u := fun u => by
        cases i <;> first | rfl | (simp only [isInt, Bool.false_eq_true] at hn)
      rw [e, e]
      refine ag_int h i hn ho hr (fun x => ?_)
      rw [x] at hf; simpa using hf
    have nd : destP i = [] ∧ setsF i = false := by
      cases i with
      | dataProc2 w op rd rn rm =>
        cases op <;> first | exact absurd rfl hn | exact absurd hp Bool.false_ne_true
      | _ => first | exact ⟨rfl, rfl⟩ | exact absurd rfl hn
    rw [nd.1, nd.2, Bool.or_false, List.nil_append]
    by_cases hv : isVec i = true
    · have e : ∀ u : State, eff i u = execInstWithSvc id i u := fun u => by
        cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
      rw [e, e]; exact ag_same h (vec_same i hv _) (vec_same i hv _)
    have vreg : ∀ (a b : State) (n : BitVec 5) (x y : BitVec 128), Ag P fl a b →
        Ag P fl (a.writeVReg128 n x) (b.writeVReg128 n y) := fun a b n x y k =>
      ⟨k.sp, k.regs, k.flags⟩
    have mem : ∀ (a b : State) (x y : Memory), Ag P fl a b → Ag P fl (a.setMem x) (b.setMem y) :=
      fun a b x y k => ⟨k.sp, k.regs, k.flags⟩
    cases i with
    | ldpSimd sz a b ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (vreg _ _ _ _ _ (vreg _ _ _ _ _ (ag_wbk h _)))
    | ldrSimd sz a ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (vreg _ _ _ _ _ (ag_wbk h _))
    | stpSimd sz a b ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (ag_wbk (mem _ _ _ _ h) _)
    | strSimd sz a ad =>
      simp only [eff, ← addr_ag h ad hr]
      exact ag_adv (ag_wbk (mem _ _ _ _ h) _)
    | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
      have k := List.all_eq_true.mp hr
      have e : t.readReg64 rn = s.readReg64 rn :=
        (read_pub h rn (k rn (by simp [reads, srcs]))).symm
      have inc : ∀ tot : BitVec 64, postIdx = true →
          (if rm == 31#5 then tot else t.readReg64 (Reg.fromZRBits rm)) =
            (if rm == 31#5 then tot else s.readReg64 (Reg.fromZRBits rm)) := fun tot hpost => by
        by_cases x : rm = 31#5
        · simp [x]
        · have := read_pub h (Reg.fromZRBits rm) (k _ (by simp [reads, srcs, hpost, x]))
          simp [x, this]
      have wr : ∀ (a b : State) (v : BitVec 64), Ag P fl a b →
          Ag P fl (a.writeReg64 rn v) (b.writeReg64 rn v) := fun a b v k => by
        have w := ag_write k rn v
        exact ⟨w.sp, fun n hn => w.regs n (List.mem_append_right _ hn), w.flags⟩
      cases isLoad <;> cases postIdx <;>
        simp only [eff, e, Bool.false_eq_true, if_false, if_true]
      · exact ag_adv (mem _ _ _ _ h)
      · rw [inc _ rfl]; exact ag_adv (wr _ _ _ (mem _ _ _ _ h))
      · exact ag_adv (ag_same h (simdLoadRegs_same _ _ _ _ _ _) (simdLoadRegs_same _ _ _ _ _ _))
      · rw [inc _ rfl]
        exact ag_adv (wr _ _ _ (ag_same h (simdLoadRegs_same _ _ _ _ _ _)
          (simdLoadRegs_same _ _ _ _ _ _)))
    | dataProc2 w op rd rn rm =>
      cases op <;> first | exact absurd rfl hn | exact absurd hp Bool.false_ne_true
    | _ => simp_all [pubOk, isVec, isInt]

end AesGcmCtFw
end

section
/-! # What a block may change in memory

`Dlt W m₀ m`: `m` has the permissions of `m₀`, and the same bytes outside `W`. The writes of a
block lie in the writable ranges its permission check was given (`block_dlt`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw

/-- `a` is one of the `n` bytes at `b`. -/
def InR (b : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := ∃ i, i < n ∧ a = b + BitVec.ofNat 64 i

theorem inR_sub {b a : BitVec 64} {k n L : Nat} (h : InR (b + BitVec.ofNat 64 k) n a)
    (hk : k + n ≤ L) : InR b L a := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨k + i, by omega, by rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]⟩

structure Dlt (W : BitVec 64 → Prop) (m0 m : Memory) : Prop where
  perm : ∀ a, m.perm a = m0.perm a
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true
  out : ∀ a, ¬ W a → m.read8 a = m0.read8 a ∧ m.isLazyFree a = m0.isLazyFree a

theorem Dlt.refl (W : BitVec 64 → Prop) (m : Memory) : Dlt W m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Dlt.trans {W : BitVec 64 → Prop} {a b c : Memory} (h : Dlt W a b) (k : Dlt W b c) :
    Dlt W a c :=
  ⟨fun x => (k.perm x).trans (h.perm x), fun x => (k.anon x).trans (h.anon x),
    fun x y => h.lazy x (k.lazy x y), fun x y =>
      ⟨(k.out x y).1.trans (h.out x y).1, (k.out x y).2.trans (h.out x y).2⟩⟩

theorem Dlt.mono {W W' : BitVec 64 → Prop} {a b : Memory} (h : Dlt W a b)
    (s : ∀ x, W x → W' x) : Dlt W' a b :=
  ⟨h.perm, h.anon, h.lazy, fun x y => h.out x (fun w => y (s x w))⟩

theorem dlt_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    Dlt (InR x 1) m (m.write8 x v) := by
  refine ⟨fun a => Memory.perm_write8' m x a v, fun a => Memory.isAnon_write8' m x a v,
    fun a h => ?_, fun a h => ?_⟩
  · by_cases e : a = x
    · subst e; rw [Memory.isLazyFree_write8_same'] at h; cases h
    · rwa [Memory.isLazyFree_write8_ne' _ _ e] at h
  · have e : a ≠ x := fun e => h ⟨0, by omega, by simp [e]⟩
    exact ⟨Memory.read8_write8_ne' m v e, Memory.isLazyFree_write8_ne' m v e⟩

theorem dlt_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) :
    Dlt (InR x 8) m (m.write64 x v) := by
  have one : ∀ (m' : Memory) (k : Nat) (w : BitVec 8), k < 8 →
      Dlt (InR x 8) m' (m'.write8 (x + BitVec.ofNat 64 k) w) := fun m' k w hk =>
    (dlt_write8 _ _ _).mono fun a h => inR_sub h (by omega)
  unfold Memory.write64
  dsimp only
  refine Dlt.trans ?_ (one _ 7 _ (by omega))
  refine Dlt.trans ?_ (one _ 6 _ (by omega))
  refine Dlt.trans ?_ (one _ 5 _ (by omega))
  refine Dlt.trans ?_ (one _ 4 _ (by omega))
  refine Dlt.trans ?_ (one _ 3 _ (by omega))
  refine Dlt.trans ?_ (one _ 2 _ (by omega))
  refine Dlt.trans ?_ (one _ 1 _ (by omega))
  exact one _ 0 _ (by omega)

theorem dlt_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) :
    Dlt (InR x 16) m (m.write128 x v) := by
  unfold Memory.write128
  dsimp only
  refine Dlt.trans ((dlt_write64 _ _ _).mono fun a h => ?_)
    ((dlt_write64 _ _ _).mono fun a h => ?_)
  · obtain ⟨i, hi, e⟩ := h; exact ⟨i, by omega, e⟩
  · exact inR_sub (k := 8) h (by omega)

def AccW (s0 : State) (acc : List Acc) (a : BitVec 64) : Prop :=
  ∃ x ∈ acc, x.wr = true ∧ InR (baseVal s0 x.base + BitVec.ofNat 64 x.off) x.len a

theorem stepD_dlt {B : List (BitVec 5)} {s0 s : State} {i : Instr} {d d' : Disp} {acc : List Acc}
    (h : stepD B i d = some (d', acc)) (r : Rel B s0 d s) :
    Dlt (AccW s0 acc) s.mem (eff i s).mem := by
  have pure : pureStep B i d = some (d', acc) → Dlt (AccW s0 acc) s.mem (eff i s).mem := by
    intro h
    unfold pureStep at h
    split at h
    case isFalse => cases h
    case isTrue hp =>
      cases h
      unfold pureOk at hp
      rw [Bool.and_eq_true, Bool.or_eq_true] at hp
      have e : (eff i s).mem = s.mem := by
        rcases hp.1 with hv | hn
        · have e : eff i s = execInstWithSvc id i s := by
            cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
          rw [e]; exact (vec_same i hv s).2.2.2
        · rw [Bool.and_eq_true] at hn
          exact (int_frame i hn.1 s).1
      rw [e]; exact Dlt.refl _ _
  have w1 : ∀ (m : Memory) (n : BitVec 5) (o : Nat) (a : BitVec 64) (v : BitVec 128),
      (⟨some n, o, 16, true⟩ : Acc) ∈ acc → a = baseVal s0 (some n) + BitVec.ofNat 64 o →
      Dlt (AccW s0 acc) m (m.write128 a v) := fun m n o a v hm e =>
    (dlt_write128 m a v).mono fun x hx => ⟨_, hm, rfl, e ▸ hx⟩
  unfold stepD at h
  split at h
  all_goals first
    | exact pure h
    | skip
  all_goals
    split at h
    case isFalse => cases h
  all_goals rename_i hb
  all_goals cases h
  all_goals first
    | exact Dlt.refl _ _
    | skip
  · rename_i vt n off
    have hb := based_spec hb
    exact w1 _ n _ _ _ (List.mem_singleton_self _) (addr_off r hb.1 hb.2 off)
  · rename_i a b n off
    have hb := based_spec hb
    refine Dlt.trans (w1 _ n (d n) _ _ (List.mem_cons_self ..) (readGpr_base r hb.1 hb.2))
      (w1 _ n (d n + 16) _ _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) ?_)
    show s.readReg64 (.gpr n) + 16#64 = _
    rw [readGpr_base r hb.1 hb.2, BitVec.add_assoc, BitVec.ofNat_add (d n) 16]
  · rename_i sz n rm vt
    have hb := based_spec hb
    exact w1 _ n (d n) _ _ (List.mem_singleton_self _) (readGpr_base r hb.1 hb.2)
  · rename_i sz n rm vt
    rw [Bool.and_eq_true] at hb
    have hb := based_spec hb.1
    exact w1 _ n (d n) _ _ (List.mem_singleton_self _) (readGpr_base r hb.1 hb.2)

/-- The writable ranges among `R`, at the entry state `s`. -/
def RW (R : List Rg) (s : State) (a : BitVec 64) : Prop :=
  ∃ r ∈ R, r.wr = true ∧ InR (s.regs.regs r.base + BitVec.ofNat 64 r.lo) (r.hi - r.lo) a

end AesGcmCtFw
end

section
/-! # The footprint comes back

A run that changes only bytes of four owned regions leaves a memory satisfying the same separating
conjunction with new contents of those regions (`back4`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw

/-- Memories with the same bytes and permissions satisfy the same assertions. -/
theorem sat_congr {m m' : Memory} {P : SepProp} (h : m ⊨ P)
    (e : ∀ x, m'.read8 x = m.read8 x ∧ m'.perm x = m.perm x ∧ m'.isAnon x = m.isAnon x ∧
      m'.isLazyFree x = m.isLazyFree x) : m' ⊨ P := by
  obtain ⟨h0, hh, hm⟩ := SepProp.satisfies_iff.mp h
  refine SepProp.satisfies_iff.mpr ⟨h0, hh, fun a c hc => ?_, hm.2.1, fun a ha => ?_⟩
  · have := hm.1 a c hc
    obtain ⟨e1, e2, -, e4⟩ := e a
    cases c <;> simp only at this ⊢ <;> simp only [e1, e2, e4] <;> exact this
  · obtain ⟨-, e2, e3, -⟩ := e a
    rw [e2, e3]; exact hm.2.2 a ha

/-- Copy the `n` bytes at `a` of `src` into `m`. -/
def copy (src m : Memory) (a : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (copy src m a n).write8 (a + BitVec.ofNat 64 n) (src.read8 (a + BitVec.ofNat 64 n))

theorem copy_sat {src m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) : ∀ n, n ≤ bs.length →
    ∃ bs' : List (BitVec 8), bs'.length = bs.length ∧ (copy src m a n ⊨ (a ↦ₛ bs') ∗ F)
  | 0, _ => ⟨bs, rfl, h⟩
  | n + 1, hn => by
    obtain ⟨bs', hl, h'⟩ := copy_sat h n (by omega)
    exact ⟨bs'.set n (src.read8 (a + BitVec.ofNat 64 n)), by rw [List.length_set, hl],
      sat_bytes_write h' n (by omega) _⟩

theorem copy_facts (src m : Memory) (a : BitVec 64) : ∀ n,
    Dlt (InR a n) m (copy src m a n) ∧
    (∀ x, InR a n x → (copy src m a n).read8 x = src.read8 x ∧
      (copy src m a n).isLazyFree x = false)
  | 0 => ⟨Dlt.refl _ _, fun x ⟨i, hi, _⟩ => absurd hi (by omega)⟩
  | n + 1 => by
    obtain ⟨d, v⟩ := copy_facts src m a n
    have w := dlt_write8 (copy src m a n) (a + BitVec.ofNat 64 n)
      (src.read8 (a + BitVec.ofNat 64 n))
    refine ⟨Dlt.trans (d.mono fun x ⟨i, hi, e⟩ => ⟨i, by omega, e⟩)
      (w.mono fun x h => inR_sub h (by omega)), fun x hx => ?_⟩
    show (Memory.write8 _ _ _).read8 x = _ ∧ (Memory.write8 _ _ _).isLazyFree x = false
    by_cases e : x = a + BitVec.ofNat 64 n
    · subst e
      exact ⟨Memory.read8_write8_same' _ _ _, Memory.isLazyFree_write8_same' _ _ _⟩
    · rw [Memory.read8_write8_ne' _ _ e, Memory.isLazyFree_write8_ne' _ _ e]
      refine v x ?_
      obtain ⟨i, hi, ei⟩ := hx
      by_cases c : i = n
      · exact absurd (c ▸ ei) e
      · exact ⟨i, by omega, ei⟩

theorem owned_lazy {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) (x : BitVec 64) (hx : InR a bs.length x) :
    m.isLazyFree x = false := by
  obtain ⟨i, hi, e⟩ := hx
  rw [e]; exact (sat_bytes_read h i hi).2.2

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

/-- The states at a return of the call entered at `c`. -/
theorem ret_of {pl : Placement} {ex : String → Option (State → State)} {c f : State}
    (pc : f.pc = c.regs.regs 30#5) (sp : f.sp = c.sp) (run : f.status = .Running)
    (code : (lib.program pl ex).CodeLoaded f.mem)
    (kept : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f.regs.regs k = c.regs.regs k) :
    Ret pl ex c f := ⟨pc, sp, run, code, kept⟩

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-! ## Hooked external functions -/

end step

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
/-! # Shared lemmas of the provider-function proofs

Stack frames as byte slices, reads of words inside owned bytes, the provider table in the data
object, and the instruction shapes the C code of the provider uses that `AesGcmDebianFw` lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Stack frames -/

/-! ## Stores and loads of single cells -/

/-! ## Words inside readable bytes -/

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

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

/-! ## The provider table in the data object -/

end AesGcmCtFw
end

section
/-! # Straight-line blocks of the GHASH code on two runs

* `oe_blk`: the block rule for two runs agreeing on the public registers (`checkRun`);
* `chain_multi`: permissions of a block with multi-register `ld1` / `st1`, computed;
* `runI_mem`: a block without stores leaves memory alone;
* `back1`: an owned region comes back after writes inside it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGh

open Arm64 Arm64.Obj AesGcmDebianCt Leakage AesGcmCtFw
open AesGcmDebian (bytesIn)

/-! ## The block rule for runs agreeing on public registers -/

theorem oe_chain2 {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}
    (hc : StopCompat stop₁ stop₂) {Q₁ Q₂ : State → Prop} :
    ∀ (is : List Instr) (P P' : List (BitVec 5)) (fl fl' : Bool) (s₁ s₂ : State),
      (∀ i ∈ is, Good i) → checkRun P fl is = some (P', fl') → Ag P fl s₁ s₂ → s₁.pc = s₂.pc →
      s₁.status = .Running → s₂.status = .Running →
      p.CodeLoaded s₁.mem → p.CodeLoaded s₂.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s₁.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain Q₁ is s₁ → chain Q₂ is s₂ →
      (∀ t₁ t₂ : State, Q₁ t₁ → Q₂ t₂ → Ag P' fl' t₁ t₂ → t₁.pc = t₂.pc → t₁.status = .Running →
        t₂.status = .Running → p.CodeLoaded t₁.mem → p.CodeLoaded t₂.mem →
        t₁.pc = s₁.pc + BitVec.ofNat 64 (4 * is.length) →
        ObsEquiv p ar stop₁ stop₂ t₁ t₂) →
      ObsEquiv p ar stop₁ stop₂ s₁ s₂
  | [], P, P', fl, fl', s₁, s₂, _, hck, h, hpc, r1, r2, c1, c2, _, q1, q2, k => by
    cases hck
    exact k s₁ s₂ q1 q2 h hpc r1 r2 c1 c2 (by simp)
  | i :: is, P, P', fl, fl', s₁, s₂, hg, hck, h, hpc, r1, r2, c1, c2, hf, q1, q2, k => by
    unfold checkRun at hck
    split at hck
    case h_2 => cases hck
    case h_1 Pm flm hs =>
    obtain ⟨ok1, q1⟩ := q1
    obtain ⟨ok2, q2⟩ := q2
    obtain ⟨he1, hst1, hpc1⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s₁ ok1
    obtain ⟨he2, hst2, hpc2⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s₂ ok2
    have f1 : p.fetchMem s₁.mem s₁.pc = some i := by
      have := hf s₁.mem 0 (by simp) c1
      simpa using this
    have f2 : p.fetchMem s₂.mem s₂.pc = some i := by
      have := hf s₂.mem 0 (by simp) c2
      rw [← hpc]; simpa using this
    have hstep1 : Step p s₁ (eff i s₁) := he1 ▸ Step.exec r1 f1
    have hstep2 : Step p s₂ (eff i s₂) := he2 ▸ Step.exec r2 f2
    have c1' : p.CodeLoaded (eff i s₁).mem :=
      codeLoaded_steps (Steps.step hstep1 (Steps.refl _)) c1
    have c2' : p.CodeLoaded (eff i s₂).mem :=
      codeLoaded_steps (Steps.step hstep2 (Steps.refl _)) c2
    obtain ⟨lk, h'⟩ := ag_step i hs h
    refine oe_exec hc hpc h.sp r1 r2 f1 f2 lk ?_
    show ObsEquiv p ar stop₁ stop₂ (execInstWithSvc (evalSvc p.svc) i s₁)
      (execInstWithSvc (evalSvc p.svc) i s₂)
    rw [he1, he2]
    refine oe_chain2 hc is Pm P' flm fl' (eff i s₁) (eff i s₂)
      (fun j hj => hg j (List.mem_cons_of_mem _ hj)) hck h' (by rw [hpc1, hpc2, hpc])
      (by rw [hst1]; exact r1) (by rw [hst2]; exact r2) c1' c2' (fun m n hn hm => ?_) q1 q2
      (fun t₁ t₂ a b c d e f g' h'' hpc' => k t₁ t₂ a b c d e f g' h'' (by
        rw [hpc', hpc1, BitVec.add_assoc, List.length_cons,
          show 4 * (is.length + 1) = 4 + 4 * is.length by omega, BitVec.ofNat_add]))
    have := hf m (n + 1) (by simpa using hn) hm
    rw [hpc1, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      ← BitVec.ofNat_add, show 4 + 4 * n = 4 * (n + 1) by omega]
    simpa using this

/-! ## Permissions, with multi-register `ld1` / `st1` -/

theorem mono_storeRegs (rd : BitVec 5 → BitVec 128) : ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64)
    (m : Memory), Mono m (simdStoreRegs .Q128 rd k vt ea m)
  | 0, _, _, m => Mono.refl m
  | k + 1, vt, ea, m => by
    rw [simdStoreRegs]
    exact Mono.trans (mono_write128 m ea (rd vt)) (mono_storeRegs rd k _ _ _)

theorem dlt_storeRegs (rd : BitVec 5 → BitVec 128) : ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64)
    (m : Memory), Dlt (InR ea (k * 16)) m (simdStoreRegs .Q128 rd k vt ea m)
  | 0, _, _, m => Dlt.refl _ m
  | k + 1, vt, ea, m => by
    rw [simdStoreRegs]
    refine Dlt.trans ((dlt_write128 m ea (rd vt)).mono fun a h => ?_)
      ((dlt_storeRegs rd k _ _ _).mono fun a h => ?_)
    · obtain ⟨i, hi, e⟩ := h; exact ⟨i, by omega, e⟩
    · exact inR_sub (b := ea) (k := 16) (n := k * 16) h (by omega)

/-- One instruction: permitted, the base registers advance as computed, and memory changes only
inside the written accesses. -/
def One' (B : List (BitVec 5)) (i : Instr) (d d' : Disp) (acc : List Acc) : Prop :=
  ∀ s0 s : State, Rel B s0 d s → (∀ a ∈ acc, Perm0 s0 a) →
    Ok i s ∧ Rel B s0 d' (eff i s) ∧ Dlt (AccW s0 acc) s.mem (eff i s).mem

theorem writeReg64_mem (t : State) (r : Reg) (v : BitVec 64) : (t.writeReg64 r v).mem = t.mem := by
  cases r <;> simp [State.writeReg64, apply_ite State.mem]

def stepM (B : List (BitVec 5)) (i : Instr) (d : Disp) : Option (Disp × List Acc) :=
  match i with
  | .simdLdSt1Multi l true _ k (.gpr n) post rm _ =>
    if based B n && (!post || rm == 31#5) then
      some (if post then upd d n (d n + (BitVec.ofNat 64 (k * 16)).toNat) else d,
        [⟨some n, d n, k * 16, !l⟩])
    else none
  | i => stepD B i d

theorem stepM_one {B : List (BitVec 5)} {i : Instr} {d d' : Disp} {acc : List Acc}
    (h : stepM B i d = some (d', acc)) : One' B i d d' acc := by
  unfold stepM at h
  split at h
  case h_2 =>
    intro s0 s r hp
    obtain ⟨a, b⟩ := stepD_one h s0 s r hp
    exact ⟨a, b, stepD_dlt h r⟩
  case h_1 l sz k n post rm vt =>
    split at h
    case isFalse => cases h
    rename_i hb
    rw [Bool.and_eq_true] at hb
    obtain ⟨hb, hpm⟩ := hb
    have hb := based_spec hb
    cases h
    intro s0 s r hp
    have hbytes : (SimdMemSize.ofQ true).bytes = 16 := rfl
    have hq : SimdMemSize.ofQ true = .Q128 := rfl
    have base := readGpr_base r hb.1 hb.2
    have perm := hp _ (List.mem_singleton_self _)
    cases l with
    | true =>
      have rd : s.mem.canRead (s.readReg64 (.gpr n)) (k * 16) = true := perm_rd r perm base
      have S := simdLoadRegs_same (SimdMemSize.ofQ true) s.mem k vt (s.readReg64 (.gpr n)) s
      have r1 : Rel B s0 d (simdLoadRegs (SimdMemSize.ofQ true) s.mem k vt
          (s.readReg64 (.gpr n)) s) :=
        rel_of r S.1 S.2.1 (by rw [S.2.2.2]; exact Mono.refl _)
      refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
      · simpa only [if_true, hbytes] using rd
      · cases post with
        | false =>
          simp only [eff, if_true, Bool.false_eq_true, if_false]
          exact rel_of r1 rfl rfl (Mono.refl _)
        | true =>
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hpm
          subst hpm
          simp only [eff, if_true, beq_self_eq_true, hbytes]
          have e : (simdLoadRegs (SimdMemSize.ofQ true) s.mem k vt (s.readReg64 (.gpr n)) s).readReg64
              (.gpr n) = s.readReg64 (.gpr n) := by
            rw [readGpr_eq _ _ hb.2, readGpr_eq _ _ hb.2,
              (simdLoadRegs_same _ _ _ _ _ _).1]
          have w := rel_write r1 hb.1 hb.2 (BitVec.ofNat 64 (k * 16))
          rw [e] at w
          exact rel_of w rfl rfl (Mono.refl _)
      · have e : (eff (.simdLdSt1Multi true true sz k (.gpr n) post rm vt) s).mem = s.mem := by
          cases post <;> simp only [eff, if_true, Bool.false_eq_true, if_false]
          · exact S.2.2.2
          · simp only [State.advancePC, writeReg64_mem]; exact S.2.2.2
        rw [e]; exact Dlt.refl _ _
    | false =>
      have wr : s.mem.canWrite (s.readReg64 (.gpr n)) (k * 16) = true := perm_wr r perm base
      have r1 : Rel B s0 d (s.setMem (simdStoreRegs (SimdMemSize.ofQ true) s.readVReg128 k vt
          (s.readReg64 (.gpr n)) s.mem)) :=
        rel_of r rfl rfl (mono_storeRegs _ _ _ _ _)
      have D : Dlt (AccW s0 [⟨some n, d n, k * 16, !false⟩]) s.mem
          (simdStoreRegs (SimdMemSize.ofQ true) s.readVReg128 k vt (s.readReg64 (.gpr n)) s.mem) := by
        refine (dlt_storeRegs _ _ _ _ _).mono fun a h => ⟨_, List.mem_singleton_self _, rfl, ?_⟩
        rw [base] at h; exact h
      refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
      · simpa only [Bool.false_eq_true, if_false, hbytes] using wr
      · cases post with
        | false =>
          simp only [eff, Bool.false_eq_true, if_false]
          exact rel_of r1 rfl rfl (Mono.refl _)
        | true =>
          simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hpm
          subst hpm
          simp only [eff, Bool.false_eq_true, if_true, if_false, beq_self_eq_true, hbytes]
          have w := rel_write r1 hb.1 hb.2 (BitVec.ofNat 64 (k * 16))
          exact rel_of w rfl rfl (Mono.refl _)
      · have e : (eff (.simdLdSt1Multi false true sz k (.gpr n) post rm vt) s).mem =
            simdStoreRegs (SimdMemSize.ofQ true) s.readVReg128 k vt (s.readReg64 (.gpr n)) s.mem := by
          cases post <;> simp only [eff, Bool.false_eq_true, if_true, if_false]
          · rfl
          · simp only [State.advancePC, writeReg64_mem]; rfl
        rw [e]; exact D

def simM (B : List (BitVec 5)) : List Instr → Disp → Option (Disp × List Acc)
  | [], d => some (d, [])
  | i :: is, d =>
    match stepM B i d with
    | some (d1, a1) =>
      match simM B is d1 with
      | some (d2, a2) => some (d2, a1 ++ a2)
      | none => none
    | none => none

theorem simM_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : Disp) (acc : List Acc) (s : State),
      simM B is d = some (d', acc) → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Dlt (AccW s0 acc) s.mem (runI is s).mem → Q (runI is s)) →
      chain Q is s
  | [], d, d', acc, s, h, _, r, q => by
    cases h; exact q r (Dlt.refl _ _)
  | i :: is, d, d', acc, s, h, hp, r, q => by
    unfold simM at h
    split at h
    case h_2 => cases h
    case h_1 d1 a1 e1 =>
      split at h
      case h_2 => cases h
      case h_1 x y e2 =>
        cases h
        obtain ⟨ok, r1, D1⟩ := stepM_one e1 s0 s r (fun a ha => hp a (List.mem_append_left _ ha))
        refine ⟨ok, simM_chain is d1 _ _ (eff i s) e2
          (fun a ha => hp a (List.mem_append_right _ ha)) r1 (fun rr D2 => q rr ?_)⟩
        have sub : ∀ (l : List Acc), (∀ x ∈ l, x ∈ a1 ++ y) → ∀ a, AccW s0 l a →
            AccW s0 (a1 ++ y) a := fun l hl a ⟨x, hx, k⟩ => ⟨x, hl x hx, k⟩
        rw [runI_cons]
        exact Dlt.trans (D1.mono (sub _ fun _ h => List.mem_append_left _ h))
          (D2.mono (sub _ fun _ h => List.mem_append_right _ h))

def checkM (B : List (BitVec 5)) (R : List Rg) (is : List Instr) : Bool :=
  match simM B is (fun _ => 0) with
  | some (_, acc) => acc.all fun a => R.any fun r => covers r a
  | none => false

/-- A block whose accesses lie in the regions `R` runs, and changes only the writable ones. -/
theorem chain_multi (B : List (BitVec 5)) (R : List Rg) (is : List Instr) (s : State)
    (Q : State → Prop) (hal : s.spAligned = true) (hr : ∀ r ∈ R, r.Ok s)
    (hc : checkM B R is = true)
    (h : Mono s.mem (runI is s).mem → (runI is s).sp = s.sp →
      Dlt (RW R s) s.mem (runI is s).mem → Q (runI is s)) : chain Q is s := by
  unfold checkM at hc
  cases e : simM B is (fun _ => 0) with
  | none => rw [e] at hc; cases hc
  | some x =>
    obtain ⟨d, acc⟩ := x
    rw [e] at hc
    have cov : ∀ a ∈ acc, ∃ r ∈ R, covers r a = true := fun a ha => by
      exact List.any_eq_true.mp (List.all_eq_true.mp hc a ha)
    have parts : ∀ (r : Rg) (a : Acc), covers r a = true →
        a.base = some r.base ∧ a.wr = r.wr ∧ r.lo ≤ a.off ∧ a.off + a.len ≤ r.hi := fun r a h => by
      unfold covers at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    have perm : ∀ a ∈ acc, Perm0 s a := fun a ha => by
      obtain ⟨r, hr', hcov⟩ := cov a ha
      obtain ⟨hb, hw, hl, hh⟩ := parts r a hcov
      have := hr r hr' a.off a.len hl hh
      rw [← hb, ← hw] at this
      exact this
    refine simM_chain is _ d acc s e perm (rel_self _ s hal) (fun rr D => h rr.mono rr.sp ?_)
    refine D.mono fun a ⟨x, hx, hw, hin⟩ => ?_
    obtain ⟨r, hr', hcov⟩ := cov x hx
    obtain ⟨hb, hww, hl, hh⟩ := parts r x hcov
    refine ⟨r, hr', by rw [← hww]; exact hw, ?_⟩
    rw [hb] at hin
    refine inR_sub (k := x.off - r.lo) (n := x.len) ?_ (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show r.lo + (x.off - r.lo) = x.off by omega]
    exact hin

/-! ## Owned and read-only regions -/

theorem rd_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (n : Nat)
    (hn : n ≤ bs.length) : Rd m a n :=
  fun k len hk => canRead_slice h k len (by omega)

theorem wr_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) (n : Nat) (hn : n ≤ bs.length) : Wr m a n := by
  intro k len hk
  refine canWrite_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (sat_bytes_read h (k + i) (by omega)).2.1

/-- Writes inside owned bytes keep the assertion, with new bytes. -/
theorem back1 {m f : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
    {W : BitVec 64 → Prop} (h : m ⊨ (a ↦ₛ bs) ∗ R) (d : Dlt W m f)
    (hW : ∀ x, W x → InR a bs.length x) :
    ∃ y : List (BitVec 8), y.length = bs.length ∧ (f ⊨ (a ↦ₛ y) ∗ R) := by
  obtain ⟨y, e, s⟩ := copy_sat (src := f) h bs.length (Nat.le_refl _)
  refine ⟨y, e, sat_congr s fun x => ?_⟩
  have D := (copy_facts f m a bs.length).1
  have l := owned_lazy h
  by_cases c : InR a bs.length x
  · have v := (copy_facts f m a bs.length).2 x c
    have fl : f.isLazyFree x = false := by
      cases hf : f.isLazyFree x with
      | false => rfl
      | true => have := d.lazy x hf; rw [l x c] at this; cases this
    exact ⟨v.1.symm, by rw [d.perm, D.perm], by rw [d.anon, D.anon], by rw [fl, v.2]⟩
  · have w := d.out x (fun w => c (hW x w))
    have o := D.out x c
    exact ⟨by rw [w.1, o.1], by rw [d.perm, D.perm], by rw [d.anon, D.anon], by rw [w.2, o.2]⟩

/-! ## Blocks without stores -/

def noSt : Instr → Bool
  | .simdLdSt1Multi l .. => l
  | i => isVec i || isInt i

theorem eff_mem (i : Instr) (h : noSt i = true) (s : State) : (eff i s).mem = s.mem := by
  have pure : (isVec i || isInt i) = true → (eff i s).mem = s.mem := by
    intro h
    rw [Bool.or_eq_true] at h
    rcases h with hv | hn
    · have e : eff i s = execInstWithSvc id i s := by
        cases i <;> first | rfl | (simp only [isVec, Bool.false_eq_true] at hv)
      rw [e]; exact (vec_same i hv s).2.2.2
    · exact (int_frame i hn s).1
  cases i with
  | simdLdSt1Multi l q sz k rn post rm vt =>
    simp only [noSt] at h
    subst h
    have S := (simdLoadRegs_same (SimdMemSize.ofQ q) s.mem k vt (s.readReg64 rn) s).2.2.2
    cases post <;> simp only [eff, if_true, Bool.false_eq_true, if_false]
    · exact S
    · simp only [State.advancePC, writeReg64_mem]; exact S
  | _ => exact pure h

theorem runI_mem : ∀ (is : List Instr) (s : State), is.all noSt = true → (runI is s).mem = s.mem
  | [], _, _ => rfl
  | i :: is, s, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [runI_cons, runI_mem is _ h.2, eff_mem i h.1]

/-! ## The return -/

theorem oe_ret {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}
    (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {lr : BitVec 64}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp) (r1 : s₁.status = .Running)
    (r2 : s₂.status = .Running)
    (f1 : p.fetchMem s₁.mem s₁.pc = some (.ret (.gpr 30#5)))
    (f2 : p.fetchMem s₂.mem s₂.pc = some (.ret (.gpr 30#5)))
    (l1 : s₁.regs.regs 30#5 = lr) (l2 : s₂.regs.regs 30#5 = lr)
    (k : ObsEquiv p ar stop₁ stop₂ { s₁ with pc := lr } { s₂ with pc := lr }) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have e : ∀ t : State, t.regs.regs 30#5 = lr →
      execInstWithSvc (evalSvc p.svc) (.ret (.gpr 30#5)) t = { t with pc := lr } := by
    intro t ht
    have := ex_ret (svc := evalSvc p.svc) (s0 := t) (pc := t.pc) (r := t.regs.regs) (sp := t.sp)
      (ps := t.pstate) (m := t.mem) (v := t.vregs.regs)
    rw [mkS_self, ht] at this
    exact this
  refine oe_exec hc hpc hsp r1 r2 f1 f2 ?_ ?_
  · have h1 : s₁.readReg64 (.gpr 30#5) = lr := (readGpr_eq s₁ 30#5 (by decide)).trans l1
    have h2 : s₂.readReg64 (.gpr 30#5) = lr := (readGpr_eq s₂ 30#5 (by decide)).trans l2
    simp only [leakedValues, h1, h2]
  · show ObsEquiv _ _ _ _ (execInstWithSvc (evalSvc p.svc) _ s₁)
      (execInstWithSvc (evalSvc p.svc) _ s₂)
    rw [e s₁ l1, e s₂ l2]
    exact k

end AesGcmCtGh
end

section
/-! Generated by `gen.py`: the straight-line blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGh

open Arm64 Arm64.Obj AesGcmCtFw

def wH0 : List (BitVec 32) := (w_gcm_ghash_v8.drop 0).take 2

def iH0 : List Instr :=
  Arm64.Instr.hint 0x22#7 ::
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) 0x040#12 false :: []

theorem sH0 : Slice 14368 wH0 :=
  slice_sub s_gcm_ghash_v8 0 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dH0 : wH0.map decode = iH0.map some := by decide +kernel

theorem gH0 : ∀ i ∈ iH0, Good i := by
  unfold iH0
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wH1 : List (BitVec 32) := (w_gcm_ghash_v8.drop 3).take 13

def iH1 : List Instr :=
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5 ::
  Arm64.Instr.addSubImm
  (Arm64.RegWidth.W64)
  (Arm64.AddSubOp.SUBS)
  (Arm64.Reg.gpr 0x03#5)
  (Arm64.Reg.gpr 0x03#5)
  0x020#12
  false ::
  Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x0010#16 0 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 2 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5 ::
  Arm64.Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x01#5) false 0x00#5 0x16#5 ::
  Arm64.Instr.condSelect
  (Arm64.RegWidth.W64)
  (Arm64.CondSelectOp.CSEL)
  (Arm64.Reg.gpr 0x0c#5)
  (Arm64.Reg.xzr)
  (Arm64.Reg.gpr 0x0c#5)
  (Arm64.CondCode.EQ) ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x10#5 ::
  Arm64.Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x10#5 0x10#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5 :: []

theorem sH1 : Slice 14380 wH1 :=
  slice_sub s_gcm_ghash_v8 3 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dH1 : wH1.map decode = iH1.map some := by decide +kernel

theorem gH1 : ∀ i ∈ iH1, Good i := by
  unfold iH1
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wL1 : List (BitVec 32) := (w_gcm_ghash_v8.drop 17).take 1

def iL1 : List Instr :=
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x0c#5 0x11#5 :: []

theorem sL1 : Slice 14436 wL1 :=
  slice_sub s_gcm_ghash_v8 17 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dL1 : wL1.map decode = iL1.map some := by decide +kernel

theorem gL1 : ∀ i ∈ iL1, Good i := by
  unfold iL1
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wH2 : List (BitVec 32) := (w_gcm_ghash_v8.drop 18).take 6

def iH2 : List Instr :=
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x11#5 0x11#5 ::
  Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x07#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5 ::
  Arm64.Instr.simdPmull false true 0x07#5 0x14#5 0x04#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x11#5 0x11#5 ::
  Arm64.Instr.simdPmull true true 0x07#5 0x14#5 0x06#5 :: []

theorem sH2 : Slice 14440 wH2 :=
  slice_sub s_gcm_ghash_v8 18 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dH2 : wH2.map decode = iH2.map some := by decide +kernel

theorem gH2 : ∀ i ∈ iH2, Good i := by
  unfold iH2
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wL2 : List (BitVec 32) := (w_gcm_ghash_v8.drop 37).take 1

def iL2 : List Instr :=
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x0c#5 0x10#5 :: []

theorem sL2 : Slice 14516 wL2 :=
  slice_sub s_gcm_ghash_v8 37 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dL2 : wL2.map decode = iL2.map some := by decide +kernel

theorem gL2 : ∀ i ∈ iL2, Good i := by
  unfold iL2
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wL3 : List (BitVec 32) := (w_gcm_ghash_v8.drop 44).take 1

def iL3 : List Instr :=
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x0c#5 0x11#5 :: []

theorem sL3 : Slice 14544 wL3 :=
  slice_sub s_gcm_ghash_v8 44 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dL3 : wL3.map decode = iL3.map some := by decide +kernel

theorem gL3 : ∀ i ∈ iL3, Good i := by
  unfold iL3
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wP0 : List (BitVec 32) := (w_gcm_ghash_v8.drop 28).take 9

def iP0 : List Instr :=
  Arm64.Instr.simdExt true 0x03#5 0x8#4 0x03#5 0x12#5 ::
  Arm64.Instr.addSubImm
  (Arm64.RegWidth.W64)
  (Arm64.AddSubOp.SUBS)
  (Arm64.Reg.gpr 0x03#5)
  (Arm64.Reg.gpr 0x03#5)
  0x020#12
  false ::
  Arm64.Instr.simdPmull false true 0x03#5 0x16#5 0x00#5 ::
  Arm64.Instr.condSelect
  (Arm64.RegWidth.W64)
  (Arm64.CondSelectOp.CSEL)
  (Arm64.Reg.gpr 0x0c#5)
  (Arm64.Reg.xzr)
  (Arm64.Reg.gpr 0x0c#5)
  (Arm64.CondCode.CC) ::
  Arm64.Instr.simdPmull false true 0x11#5 0x15#5 0x05#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x12#5 0x12#5 ::
  Arm64.Instr.simdPmull true true 0x03#5 0x16#5 0x02#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdPmull true true 0x12#5 0x15#5 0x01#5 :: []

theorem sP0 : Slice 14480 wP0 :=
  slice_sub s_gcm_ghash_v8 28 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dP0 : wP0.map decode = iP0.map some := by decide +kernel

theorem gP0 : ∀ i ∈ iP0, Good i := by
  unfold iP0
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wP1 : List (BitVec 32) := (w_gcm_ghash_v8.drop 38).take 6

def iP1 : List Instr :=
  Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x02#5 0x02#5 ::
  Arm64.Instr.condSelect
  (Arm64.RegWidth.W64)
  (Arm64.CondSelectOp.CSEL)
  (Arm64.Reg.gpr 0x0c#5)
  (Arm64.Reg.xzr)
  (Arm64.Reg.gpr 0x0c#5)
  (Arm64.CondCode.EQ) ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5 :: []

theorem sP1 : Slice 14520 wP1 :=
  slice_sub s_gcm_ghash_v8 38 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dP1 : wP1.map decode = iP1.map some := by decide +kernel

theorem gP1 : ∀ i ∈ iP1, Good i := by
  unfold iP1
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wP2 : List (BitVec 32) := (w_gcm_ghash_v8.drop 45).take 17

def iP2 : List Instr :=
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x10#5 0x10#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x11#5 0x11#5 ::
  Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5 ::
  Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5 ::
  Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x07#5 ::
  Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5 ::
  Arm64.Instr.simdPmull false true 0x07#5 0x14#5 0x04#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x03#5 0x03#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x03#5 0x03#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x11#5 0x11#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5 ::
  Arm64.Instr.simdPmull true true 0x07#5 0x14#5 0x06#5 :: []

theorem sP2 : Slice 14548 wP2 :=
  slice_sub s_gcm_ghash_v8 45 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dP2 : wP2.map decode = iP2.map some := by decide +kernel

theorem gP2 : ∀ i ∈ iP2, Good i := by
  unfold iP2
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wE0 : List (BitVec 32) := (w_gcm_ghash_v8.drop 63).take 4

def iE0 : List Instr :=
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x02#5 0x02#5 ::
  Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5 ::
  Arm64.Instr.addSubImm
  (Arm64.RegWidth.W64)
  (Arm64.AddSubOp.ADDS)
  (Arm64.Reg.gpr 0x03#5)
  (Arm64.Reg.gpr 0x03#5)
  0x020#12
  false ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x00#5 :: []

theorem sE0 : Slice 14620 wE0 :=
  slice_sub s_gcm_ghash_v8 63 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dE0 : wE0.map decode = iE0.map some := by decide +kernel

theorem gE0 : ∀ i ∈ iE0, Good i := by
  unfold iE0
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wT : List (BitVec 32) := (w_gcm_ghash_v8.drop 68).take 19

def iT : List Instr :=
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x10#5 0x11#5 ::
  Arm64.Instr.simdPmull false true 0x03#5 0x14#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x11#5 0x11#5 ::
  Arm64.Instr.simdPmull true true 0x03#5 0x14#5 0x02#5 ::
  Arm64.Instr.simdPmull false true 0x11#5 0x15#5 0x01#5 ::
  Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5 ::
  Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5 :: []

theorem sT : Slice 14640 wT :=
  slice_sub s_gcm_ghash_v8 68 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dT : wT.map decode = iT.map some := by decide +kernel

theorem gT : ∀ i ∈ iT, Good i := by
  unfold iT
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wF : List (BitVec 32) := (w_gcm_ghash_v8.drop 87).take 3

def iF : List Instr :=
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5 ::
  Arm64.Instr.simdLdSt1Multi false true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5 :: []

theorem sF : Slice 14716 wF :=
  slice_sub s_gcm_ghash_v8 87 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dF : wF.map decode = iF.map some := by decide +kernel

theorem gF : ∀ i ∈ iF, Good i := by
  unfold iF
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wQ0 : List (BitVec 32) := (w_gcm_ghash_v8_4x.drop 0).take 33

def iQ0 : List Instr :=
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 3 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5 ::
  Arm64.Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 3 (Arm64.Reg.gpr 0x01#5) false 0x00#5 0x1a#5 ::
  Arm64.Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 4 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x04#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5 ::
  Arm64.Instr.simdExt true 0x07#5 0x8#4 0x07#5 0x19#5 ::
  Arm64.Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5 ::
  Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5 ::
  Arm64.Instr.simdPmull false true 0x19#5 0x14#5 0x1d#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x07#5 0x07#5 ::
  Arm64.Instr.simdPmull true true 0x19#5 0x14#5 0x1f#5 ::
  Arm64.Instr.simdPmull false true 0x07#5 0x15#5 0x1e#5 ::
  Arm64.Instr.simdPmull false true 0x18#5 0x16#5 0x10#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x06#5 0x06#5 ::
  Arm64.Instr.simdPmull true true 0x18#5 0x16#5 0x18#5 ::
  Arm64.Instr.simdPmull true true 0x06#5 0x15#5 0x06#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x1d#5 0x1d#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x1f#5 0x1f#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x1e#5 0x1e#5 ::
  Arm64.Instr.simdPmull false true 0x17#5 0x1a#5 0x07#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5 ::
  Arm64.Instr.simdPmull true true 0x17#5 0x1a#5 0x17#5 ::
  Arm64.Instr.simdPmull false true 0x05#5 0x1b#5 0x05#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1d#5 0x1d#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x1f#5 0x1f#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5 ::
  Arm64.Instr.addSubImm
  (Arm64.RegWidth.W64)
  (Arm64.AddSubOp.SUBS)
  (Arm64.Reg.gpr 0x03#5)
  (Arm64.Reg.gpr 0x03#5)
  0x080#12
  false :: []

theorem sQ0 : Slice 14736 wQ0 :=
  slice_sub s_gcm_ghash_v8_4x 0 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dQ0 : wQ0.map decode = iQ0.map some := by decide +kernel

theorem gQ0 : ∀ i ∈ iQ0, Good i := by
  unfold iQ0
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wBody : List (BitVec 32) := (w_gcm_ghash_v8_4x.drop 36).take 49

def iBody : List Instr :=
  Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 4 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x04#5 ::
  Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5 ::
  Arm64.Instr.simdPmull false true 0x03#5 0x1c#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5 ::
  Arm64.Instr.simdPmull true true 0x03#5 0x1c#5 0x02#5 ::
  Arm64.Instr.simdExt true 0x07#5 0x8#4 0x07#5 0x19#5 ::
  Arm64.Instr.simdPmull true true 0x10#5 0x1b#5 0x01#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5 ::
  Arm64.Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5 ::
  Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdPmull false true 0x19#5 0x14#5 0x1d#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x07#5 0x07#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdPmull true true 0x19#5 0x14#5 0x1f#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdPmull false true 0x07#5 0x15#5 0x1e#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5 ::
  Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5 ::
  Arm64.Instr.simdPmull false true 0x18#5 0x16#5 0x10#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x06#5 0x06#5 ::
  Arm64.Instr.simdPmull true true 0x18#5 0x16#5 0x18#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5 ::
  Arm64.Instr.simdPmull true true 0x06#5 0x15#5 0x06#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x1d#5 0x1d#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x1f#5 0x1f#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x1e#5 0x1e#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdPmull false true 0x17#5 0x1a#5 0x07#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5 ::
  Arm64.Instr.simdPmull true true 0x17#5 0x1a#5 0x17#5 ::
  Arm64.Instr.simdPmull false true 0x05#5 0x1b#5 0x05#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1d#5 0x1d#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x1f#5 0x1f#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5 ::
  Arm64.Instr.addSubImm
  (Arm64.RegWidth.W64)
  (Arm64.AddSubOp.SUBS)
  (Arm64.Reg.gpr 0x03#5)
  (Arm64.Reg.gpr 0x03#5)
  0x040#12
  false :: []

theorem sBody : Slice 14880 wBody :=
  slice_sub s_gcm_ghash_v8_4x 36 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dBody : wBody.map decode = iBody.map some := by decide +kernel

theorem gBody : ∀ i ∈ iBody, Good i := by
  unfold iBody
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wQ1 : List (BitVec 32) := (w_gcm_ghash_v8_4x.drop 86).take 10

def iQ1 : List Instr :=
  Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5 ::
  Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5 ::
  Arm64.Instr.simdPmull false true 0x03#5 0x1c#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5 ::
  Arm64.Instr.simdPmull true true 0x03#5 0x1c#5 0x02#5 ::
  Arm64.Instr.simdPmull true true 0x10#5 0x1b#5 0x01#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.addSubImm
  (Arm64.RegWidth.W64)
  (Arm64.AddSubOp.ADDS)
  (Arm64.Reg.gpr 0x03#5)
  (Arm64.Reg.gpr 0x03#5)
  0x040#12
  false :: []

theorem sQ1 : Slice 15080 wQ1 :=
  slice_sub s_gcm_ghash_v8_4x 86 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dQ1 : wQ1.map decode = iQ1.map some := by decide +kernel

theorem gQ1 : ∀ i ∈ iQ1, Good i := by
  unfold iQ1
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wC : List (BitVec 32) := (w_gcm_ghash_v8_4x.drop 97).take 1

def iC : List Instr :=
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) 0x020#12 false :: []

theorem sC : Slice 15124 wC :=
  slice_sub s_gcm_ghash_v8_4x 97 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dC : wC.map decode = iC.map some := by decide +kernel

theorem gC : ∀ i ∈ iC, Good i := by
  unfold iC
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wR3 : List (BitVec 32) := (w_gcm_ghash_v8_4x.drop 100).take 39

def iR3 : List Instr :=
  Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 3 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x04#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5 ::
  Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5 ::
  Arm64.Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5 ::
  Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5 ::
  Arm64.Instr.simdPmull false true 0x18#5 0x14#5 0x1d#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x06#5 0x06#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5 ::
  Arm64.Instr.simdPmull true true 0x18#5 0x14#5 0x1f#5 ::
  Arm64.Instr.simdPmull false true 0x06#5 0x15#5 0x1e#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdPmull false true 0x17#5 0x16#5 0x07#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5 ::
  Arm64.Instr.simdPmull true true 0x17#5 0x16#5 0x17#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5 ::
  Arm64.Instr.simdPmull true true 0x05#5 0x15#5 0x05#5 ::
  Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1d#5 0x1d#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x1f#5 0x1f#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5 ::
  Arm64.Instr.simdPmull false true 0x03#5 0x1a#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5 ::
  Arm64.Instr.simdPmull true true 0x03#5 0x1a#5 0x02#5 ::
  Arm64.Instr.simdPmull false true 0x10#5 0x1b#5 0x01#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5 :: []

theorem sR3 : Slice 15136 wR3 :=
  slice_sub s_gcm_ghash_v8_4x 100 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dR3 : wR3.map decode = iR3.map some := by decide +kernel

theorem gR3 : ∀ i ∈ iR3, Good i := by
  unfold iR3
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wR2 : List (BitVec 32) := (w_gcm_ghash_v8_4x.drop 140).take 30

def iR2 : List Instr :=
  Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 2 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x04#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5 ::
  Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5 ::
  Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5 ::
  Arm64.Instr.simdPmull false true 0x17#5 0x14#5 0x1d#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5 ::
  Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5 ::
  Arm64.Instr.simdPmull true true 0x17#5 0x14#5 0x1f#5 ::
  Arm64.Instr.simdPmull false true 0x05#5 0x15#5 0x1e#5 ::
  Arm64.Instr.simdPmull false true 0x03#5 0x16#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5 ::
  Arm64.Instr.simdPmull true true 0x03#5 0x16#5 0x02#5 ::
  Arm64.Instr.simdPmull true true 0x10#5 0x15#5 0x01#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5 :: []

theorem sR2 : Slice 15296 wR2 :=
  slice_sub s_gcm_ghash_v8_4x 140 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dR2 : wR2.map decode = iR2.map some := by decide +kernel

theorem gR2 : ∀ i ∈ iR2, Good i := by
  unfold iR2
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wR1 : List (BitVec 32) := (w_gcm_ghash_v8_4x.drop 172).take 21

def iR1 : List Instr :=
  Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x04#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5 ::
  Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5 ::
  Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5 ::
  Arm64.Instr.simdPmull false true 0x03#5 0x14#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5 ::
  Arm64.Instr.simdPmull true true 0x03#5 0x14#5 0x02#5 ::
  Arm64.Instr.simdPmull false true 0x10#5 0x15#5 0x01#5 :: []

theorem sR1 : Slice 15424 wR1 :=
  slice_sub s_gcm_ghash_v8_4x 172 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dR1 : wR1.map decode = iR1.map some := by decide +kernel

theorem gR1 : ∀ i ∈ iR1, Good i := by
  unfold iR1
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

def wG : List (BitVec 32) := (w_gcm_ghash_v8_4x.drop 193).take 15

def iG : List Instr :=
  Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5 ::
  Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5 ::
  Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5 ::
  Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5 ::
  Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5 ::
  Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5 ::
  Arm64.Instr.simdLdSt1Multi false true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5 :: []

theorem sG : Slice 15508 wG :=
  slice_sub s_gcm_ghash_v8_4x 193 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem dG : wG.map decode = iG.map some := by decide +kernel

theorem gG : ∀ i ∈ iG, Good i := by
  unfold iG
  repeat' first
    | exact good_nil
    | refine good_cons (good_multi _ _ _ _ _ _ _ _) ?_
    | refine good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) ?_

end AesGcmCtGh
end

section
/-! # Facts shared by the two GHASH proofs -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGh

open Arm64 Arm64.Obj AesGcmDebianCt Leakage AesGcmCtFw
open AesGcmDebian (bytesIn)

/-- The block `is` writes none of `x19`–`x30`. -/
def keeps (is : List Instr) : Bool :=
  (List.range 12).all fun j => is.all fun i => !writesReg i (BitVec.ofNat 5 (19 + j))

theorem kept_run {is : List Instr} (h : keeps is = true) (s : State) (k : BitVec 5)
    (h1 : 19 ≤ k.toNat) (h2 : k.toNat < 31) : (runI is s).regs.regs k = s.regs.regs k := by
  refine runI_regs k is s ?_
  have := List.all_eq_true.mp h (k.toNat - 19) (List.mem_range.mpr (by omega))
  rwa [show 19 + (k.toNat - 19) = k.toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- The registers `x19`–`x30` of `s` are those of `c`. -/
def Kp (c s : State) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 31 → s.regs.regs k = c.regs.regs k

theorem Kp.refl (c : State) : Kp c c := fun _ _ _ => rfl

theorem Kp.run {c s : State} (h : Kp c s) {is : List Instr} (k : keeps is = true) :
    Kp c (runI is s) := fun r a b => (kept_run k s r a b).trans (h r a b)

theorem split_pre {m : Memory} {φ : Prop} {A B D F : SepProp}
    (h : m ⊨ (⌜φ⌝ ∗ A ∗ B) ∗ D ∗ F) : φ ∧ (m ⊨ A ∗ (B ∗ D ∗ F)) := by
  refine sat_pure_sep.mp (Satisfies.of_eq h ?_)
  ac_rfl

theorem aligned_of {s : State} {x : BitVec 64} (h : s.sp = x) (a : x &&& 0b1111#64 = 0#64) :
    s.spAligned = true := by
  unfold State.spAligned; rw [h, a]; rfl

theorem rw_of_rd {m : Memory} {a : BitVec 64} {ro : Bool} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ bytesIn ro a bs ∗ F) (n : Nat) (hn : n ≤ bs.length) : Rd m a n :=
  rd_of (readable_of_bytesIn h) n hn

end AesGcmCtGh
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGh

open Arm64 Arm64.Obj AesGcmCtFw

theorem eSubs (rd : Reg) (k : BitVec 12) (s : State) :
    execInstWithSvc id (.addSubImm .W64 .SUBS rd (.gpr 3#5) k false) s =
      ((s.writeReg64 rd (AddWithCarry64 (s.regs.regs 3#5) (~~~(k.zeroExtend 64)) true).1).setPState
        (AddWithCarry64 (s.regs.regs 3#5) (~~~(k.zeroExtend 64)) true).2).advancePC := rfl

theorem eAdds (rd : Reg) (k : BitVec 12) (s : State) :
    execInstWithSvc id (.addSubImm .W64 .ADDS rd (.gpr 3#5) k false) s =
      ((s.writeReg64 rd (AddWithCarry64 (s.regs.regs 3#5) (k.zeroExtend 64) false).1).setPState
        (AddWithCarry64 (s.regs.regs 3#5) (k.zeroExtend 64) false).2).advancePC := rfl

theorem eMov (s : State) :
    execInstWithSvc id (.moveWide .W64 .MOVZ (.gpr 12#5) 0x10#16 0) s =
      (s.writeReg64 (.gpr 12#5) 16#64).advancePC := rfl

theorem eCsel (rd rn rm : Reg) (c : CondCode) (s : State) :
    execInstWithSvc id (.condSelect .W64 .CSEL rd rn rm c) s =
      (s.writeReg64 rd (if ConditionHolds c s.pstate then s.readReg64 rn else s.readReg64 rm)).advancePC := rfl

theorem eHint (k : BitVec 7) (s : State) : execInstWithSvc id (.hint k) s = s.advancePC := rfl

theorem vH0 (s : State) :
    (runI iH0 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iH0 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iH0 s).regs.regs 3#5 = s.regs.regs 3#5 ∧ (runI iH0 s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iH0 s).pstate = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x40#64) true).2 := by
  have q := runI_filter iH0 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iH0, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vH1 (s : State) :
    (runI iH1 s).regs.regs 1#5 = s.regs.regs 1#5 + 32#64 ∧ (runI iH1 s).regs.regs 2#5 = s.regs.regs 2#5 + 16#64 ∧
      (runI iH1 s).regs.regs 3#5 = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x20#64) true).1 ∧ (runI iH1 s).regs.regs 12#5 = (if ConditionHolds .EQ (AddWithCarry64 (s.regs.regs 3#5) (~~~0x20#64) true).2 then 0#64 else 16#64) ∧
      (runI iH1 s).pstate = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x20#64) true).2 := by
  have q := runI_filter iH1 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iH1, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vH2 (s : State) :
    (runI iH2 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iH2 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iH2 s).regs.regs 3#5 = s.regs.regs 3#5 ∧ (runI iH2 s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iH2 s).pstate = s.pstate := by
  have q := runI_filter iH2 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iH2, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vP0 (s : State) :
    (runI iP0 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iP0 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iP0 s).regs.regs 3#5 = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x20#64) true).1 ∧ (runI iP0 s).regs.regs 12#5 = (if ConditionHolds .CC (AddWithCarry64 (s.regs.regs 3#5) (~~~0x20#64) true).2 then 0#64 else s.regs.regs 12#5) ∧
      (runI iP0 s).pstate = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x20#64) true).2 := by
  have q := runI_filter iP0 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iP0, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vP1 (s : State) :
    (runI iP1 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iP1 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iP1 s).regs.regs 3#5 = s.regs.regs 3#5 ∧ (runI iP1 s).regs.regs 12#5 = (if ConditionHolds .EQ s.pstate then 0#64 else s.regs.regs 12#5) ∧
      (runI iP1 s).pstate = s.pstate := by
  have q := runI_filter iP1 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iP1, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vP2 (s : State) :
    (runI iP2 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iP2 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iP2 s).regs.regs 3#5 = s.regs.regs 3#5 ∧ (runI iP2 s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iP2 s).pstate = s.pstate := by
  have q := runI_filter iP2 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iP2, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vE0 (s : State) :
    (runI iE0 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iE0 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iE0 s).regs.regs 3#5 = (AddWithCarry64 (s.regs.regs 3#5) 0x20#64 false).1 ∧ (runI iE0 s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iE0 s).pstate = (AddWithCarry64 (s.regs.regs 3#5) 0x20#64 false).2 := by
  have q := runI_filter iE0 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iE0, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vT (s : State) :
    (runI iT s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iT s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iT s).regs.regs 3#5 = s.regs.regs 3#5 ∧ (runI iT s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iT s).pstate = s.pstate := by
  have q := runI_filter iT s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iT, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vQ0 (s : State) :
    (runI iQ0 s).regs.regs 1#5 = s.regs.regs 1#5 + 48#64 ∧ (runI iQ0 s).regs.regs 2#5 = s.regs.regs 2#5 + 64#64 ∧
      (runI iQ0 s).regs.regs 3#5 = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x80#64) true).1 ∧ (runI iQ0 s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iQ0 s).pstate = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x80#64) true).2 := by
  have q := runI_filter iQ0 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iQ0, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vBody (s : State) :
    (runI iBody s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iBody s).regs.regs 2#5 = s.regs.regs 2#5 + 64#64 ∧
      (runI iBody s).regs.regs 3#5 = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x40#64) true).1 ∧ (runI iBody s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iBody s).pstate = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x40#64) true).2 := by
  have q := runI_filter iBody s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iBody, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vQ1 (s : State) :
    (runI iQ1 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iQ1 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iQ1 s).regs.regs 3#5 = (AddWithCarry64 (s.regs.regs 3#5) 0x40#64 false).1 ∧ (runI iQ1 s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iQ1 s).pstate = (AddWithCarry64 (s.regs.regs 3#5) 0x40#64 false).2 := by
  have q := runI_filter iQ1 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iQ1, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vC (s : State) :
    (runI iC s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iC s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iC s).regs.regs 3#5 = s.regs.regs 3#5 ∧ (runI iC s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iC s).pstate = (AddWithCarry64 (s.regs.regs 3#5) (~~~0x20#64) true).2 := by
  have q := runI_filter iC s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iC, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vR3 (s : State) :
    (runI iR3 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iR3 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iR3 s).regs.regs 3#5 = s.regs.regs 3#5 ∧ (runI iR3 s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iR3 s).pstate = s.pstate := by
  have q := runI_filter iR3 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iR3, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vR2 (s : State) :
    (runI iR2 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iR2 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iR2 s).regs.regs 3#5 = s.regs.regs 3#5 ∧ (runI iR2 s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iR2 s).pstate = s.pstate := by
  have q := runI_filter iR2 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iR2, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

theorem vR1 (s : State) :
    (runI iR1 s).regs.regs 1#5 = s.regs.regs 1#5 ∧ (runI iR1 s).regs.regs 2#5 = s.regs.regs 2#5 ∧
      (runI iR1 s).regs.regs 3#5 = s.regs.regs 3#5 ∧ (runI iR1 s).regs.regs 12#5 = s.regs.regs 12#5 ∧
      (runI iR1 s).pstate = s.pstate := by
  have q := runI_filter iR1 s s (by decide +kernel) ⟨rfl, rfl, rfl⟩
  rw [q.regs, q.pstate]
  simp [iR1, List.filter, isVec, runI, eSubs, eAdds, eMov, eCsel, eHint, eff,
    State.writeReg64, State.readReg, State.readReg64,
    State.writeVReg128, State.advancePC, State.setPState, State.setMem, SimdMemSize.ofQ,
    simdLoadRegs,
    SimdMemSize.bytes, RegFile.read, RegFile.write]

end AesGcmCtGh
end

section
/-! # `gcm_ghash_v8` is constant-time at a call -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGh

open Arm64 Arm64.Obj AesGcmDebianCt Leakage AesGcmCtFw
open AesGcmDebian (bytesIn)

/-! ## Conditions -/

theorem cs_sub (a b : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  simp only [ConditionHolds, AddWithCarry64, if_true]
  rw [BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_not]
  have ha := a.isLt
  have hb := b.isLt
  simp only [show (1#65).toNat = 1 from rfl]
  omega

theorem cc_sub (a b : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  have e : ∀ ps : PState, ConditionHolds .CC ps = !(ConditionHolds .CS ps) := fun _ => rfl
  rw [e, cs_sub, ← decide_not, decide_eq_decide]
  omega

theorem ofNat_sub64 (x k : Nat) (h : k ≤ x) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 k = BitVec.ofNat 64 (x - k) := by
  have e : BitVec.ofNat 64 x = BitVec.ofNat 64 (x - k) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add, show x - k + k = x by omega]
  rw [e, BitVec.add_sub_cancel]

/-! ## The state at a point of the code -/

/-- At offset `n`, running from the entry `c`, with `x1 = a`, `x2 = b`, `x3 = d` and memory still
that of the entry. -/
structure St (pl : Placement) (ex : String → Option (State → State)) (c : State) (n : Nat)
    (a b d : BitVec 64) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 n
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  sp : s.sp = c.sp
  mem : s.mem = c.mem
  kp : Kp c s
  x0 : s.regs.regs 0#5 = c.regs.regs 0#5
  x1 : s.regs.regs 1#5 = a
  x2 : s.regs.regs 2#5 = b
  x3 : s.regs.regs 3#5 = d

/-- The shared facts about the two entry states, and what each may access. -/
structure Two (pl : Placement) (ex : String → Option (State → State)) (c₁ c₂ : State)
    (len : Nat) : Prop where
  hP : opensslDebianAesGcmCtLib.Placeable pl
  sp : c₁.sp = c₂.sp
  al : c₁.sp &&& 0b1111#64 = 0#64
  x0 : c₁.regs.regs 0#5 = c₂.regs.regs 0#5
  x1 : c₁.regs.regs 1#5 = c₂.regs.regs 1#5
  x2 : c₁.regs.regs 2#5 = c₂.regs.regs 2#5
  lr : c₁.regs.regs 30#5 = c₂.regs.regs 30#5

/-- The accesses the function makes are permitted in `c`. -/
structure Pm (c : State) (len : Nat) : Prop where
  r0 : Rd c.mem (c.regs.regs 0#5) 16
  w0 : Wr c.mem (c.regs.regs 0#5) 16
  r1 : Rd c.mem (c.regs.regs 1#5) 192
  r2 : Rd c.mem (c.regs.regs 2#5) len

theorem rd_shift {m : Memory} {a : BitVec 64} {n : Nat} (h : Rd m a n) (o k : Nat)
    (hk : o + k ≤ n) : Rd m (a + BitVec.ofNat 64 o) k := by
  intro i len hi
  rw [add_add_ofNat]
  exact h (o + i) len (by omega)

/-- The regions of a load block: `x0` (16), `x1` (`k1`), `x2` (`k2`). -/
def rL (k1 k2 : Nat) : List Rg := [⟨0#5, 0, 16, false⟩, ⟨1#5, 0, k1, false⟩, ⟨2#5, 0, k2, false⟩]

section
variable {pl : Placement} {ex : String → Option (State → State)} {c c₁ c₂ : State} {len : Nat}
  {stop₁ stop₂ : State → Prop}

theorem rl_ok {n : Nat} {a b d : BitVec 64} {s : State} (A : St pl ex c n a b d s)
    (M : Pm c len) {k1 k2 : Nat} (h1 : Rd c.mem a k1) (h2 : Rd c.mem b k2) :
    ∀ r ∈ rL k1 k2, r.Ok s := by
  intro r hr
  simp only [rL, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · refine rg_rd ?_
    show Rd s.mem (s.regs.regs 0#5) 16
    rw [A.mem, A.x0]; exact M.r0
  · refine rg_rd ?_
    show Rd s.mem (s.regs.regs 1#5) k1
    rw [A.mem, A.x1]; exact h1
  · refine rg_rd ?_
    show Rd s.mem (s.regs.regs 2#5) k2
    rw [A.mem, A.x2]; exact h2

/-- A block of loads runs. -/
theorem ch_load {n : Nat} {a b d : BitVec 64} {s : State} (A : St pl ex c n a b d s)
    (T : c.sp &&& 0b1111#64 = 0#64) (M : Pm c len) {k1 k2 : Nat} (h1 : Rd c.mem a k1)
    (h2 : Rd c.mem b k2) {is : List Instr} (hm : checkM [0#5, 1#5, 2#5] (rL k1 k2) is = true) :
    chain (fun t => t = runI is s ∧ t.sp = s.sp) is s :=
  chain_multi [0#5, 1#5, 2#5] (rL k1 k2) is s _ (aligned_of A.sp T) (rl_ok A M h1 h2) hm
    (fun _ sp _ => ⟨rfl, sp⟩)

/-- The single load `ld1 {v}, [x2], x12`. -/
theorem ch_one {n : Nat} {a b d : BitVec 64} {s : State} (A : St pl ex c n a b d s)
    (h2 : Rd c.mem b 16) (q : Bool) (sz : BitVec 2) (vt : BitVec 5) (hq : q = true) :
    chain (fun t => t = runI [.simdLdSt1Multi true q sz 1 (.gpr 2#5) true 12#5 vt] s ∧
        t.sp = s.sp) [.simdLdSt1Multi true q sz 1 (.gpr 2#5) true 12#5 vt] s := by
  subst hq
  refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
  rotate_left
  · simp [eff, simdLoadRegs, State.writeReg64, State.advancePC, State.writeVReg128]
  have e : s.readReg64 (.gpr 2#5) = b := (readGpr_eq s 2#5 (by decide)).trans A.x2
  show s.mem.canRead (s.readReg64 (.gpr 2#5)) 16 = true
  rw [e, A.mem]
  have := h2 0 16 (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem ag3 (T : Two pl ex c₁ c₂ len) {n : Nat} {a b d : BitVec 64} {s₁ s₂ : State}
    (A : St pl ex c₁ n a b d s₁) (B : St pl ex c₂ n a b d s₂) :
    Ag [0#5, 1#5, 2#5, 3#5, 30#5] false s₁ s₂ := by
  refine ⟨by rw [A.sp, B.sp]; exact T.sp, fun r hr => ?_, fun h => nomatch h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [A.x0, B.x0]; exact T.x0
  · rw [A.x1, B.x1]
  · rw [A.x2, B.x2]
  · rw [A.x3, B.x3]
  · rw [A.kp 30#5 (by decide) (by decide), B.kp 30#5 (by decide) (by decide)]; exact T.lr

theorem ag4 (T : Two pl ex c₁ c₂ len) {n : Nat} {a b d : BitVec 64} {s₁ s₂ : State}
    (A : St pl ex c₁ n a b d s₁) (B : St pl ex c₂ n a b d s₂)
    (h : s₁.regs.regs 12#5 = s₂.regs.regs 12#5) (fl : Bool)
    (hf : fl = true → s₁.pstate = s₂.pstate) :
    Ag [12#5, 0#5, 1#5, 2#5, 3#5, 30#5] fl s₁ s₂ := by
  have g := ag3 T A B
  refine ⟨g.sp, fun r hr => ?_, hf⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h
  · exact g.regs r hr

/-- The public-register check succeeds. -/
def ckOk (Pu : List (BitVec 5)) (fl : Bool) (is : List Instr) : Bool := (checkRun Pu fl is).isSome

/-- It also ends with the flags public. -/
def endF (Pu : List (BitVec 5)) (fl : Bool) (is : List Instr) : Bool :=
  match checkRun Pu fl is with
  | some (_, f) => f
  | none => false

/-- A block without stores, in both runs. -/
theorem seg (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len) {F : Nat}
    {W : List (BitVec 32)} (S : Slice F W) {is : List Instr} (hd : W.map decode = is.map some)
    (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0) (hlen : F + 4 * W.length ≤ 67272)
    (hrel : (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    (hns : is.all noSt = true) (hk : keeps is = true)
    (h0 : is.all (fun i => !writesReg i 0#5) = true)
    {Pu : List (BitVec 5)} {fl : Bool} (hck : ckOk Pu fl is = true)
    {a b d a' b' d' : BitVec 64} {n' : Nat} (hn : F + 4 * is.length = n') {s₁ s₂ : State}
    (A : St pl ex c₁ F a b d s₁) (B : St pl ex c₂ F a b d s₂) (ag : Ag Pu fl s₁ s₂)
    (h1 : chain (fun t => t = runI is s₁ ∧ t.sp = s₁.sp) is s₁)
    (h2 : chain (fun t => t = runI is s₂ ∧ t.sp = s₂.sp) is s₂)
    (v1 : (runI is s₁).regs.regs 1#5 = a' ∧ (runI is s₁).regs.regs 2#5 = b' ∧
      (runI is s₁).regs.regs 3#5 = d')
    (v2 : (runI is s₂).regs.regs 1#5 = a' ∧ (runI is s₂).regs.regs 2#5 = b' ∧
      (runI is s₂).regs.regs 3#5 = d')
    (k : St pl ex c₁ n' a' b' d' (runI is s₁) → St pl ex c₂ n' a' b' d' (runI is s₂) →
      (endF Pu fl is = true → (runI is s₁).pstate = (runI is s₂).pstate) →
      ObsEquiv (P pl ex) arity stop₁ stop₂ (runI is s₁) (runI is s₂)) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  unfold ckOk at hck
  unfold endF at k
  cases e : checkRun Pu fl is with
  | none => rw [e] at hck; cases hck
  | some x =>
    obtain ⟨P', f⟩ := x
    rw [e] at k
    refine oe_chain2 hc is Pu P' fl f s₁ s₂ hg e ag (A.pc.trans B.pc.symm) A.run B.run A.code
      B.code (fun m j h hm => by
        rw [A.pc]; exact fetch_block T.hP S hd hF hlen hrel m j h hm) h1 h2
      (fun t₁ t₂ q1 q2 q hpc r1 r2 c1 c2 hpc' => ?_)
    obtain ⟨q1, qs1⟩ := q1
    obtain ⟨q2, qs2⟩ := q2
    subst q1
    subst q2
    have pc1 : (runI is s₁).pc = pl.base + BitVec.ofNat 64 n' := by
      rw [hpc', A.pc, BitVec.add_assoc, ← BitVec.ofNat_add, hn]
    have mk : ∀ (c s : State), St pl ex c F a b d s →
        (runI is s).pc = pl.base + BitVec.ofNat 64 n' → (runI is s).status = .Running →
        (P pl ex).CodeLoaded (runI is s).mem → (runI is s).sp = c.sp →
        ((runI is s).regs.regs 1#5 = a' ∧ (runI is s).regs.regs 2#5 = b' ∧
          (runI is s).regs.regs 3#5 = d') → St pl ex c n' a' b' d' (runI is s) :=
      fun c s A p r cl sp v =>
        ⟨p, r, cl, sp, (runI_mem is s hns).trans A.mem, A.kp.run hk,
          (runI_regs _ _ _ h0).trans A.x0, v.1, v.2.1, v.2.2⟩
    have sp1 : (runI is s₁).sp = c₁.sp := qs1.trans A.sp
    have sp2 : (runI is s₂).sp = c₂.sp := qs2.trans B.sp
    exact k (mk c₁ s₁ A pc1 r1 c1 sp1 v1) (mk c₂ s₂ B (hpc ▸ pc1) r2 c2 sp2 v2) q.flags

/-- A conditional branch. -/
theorem br (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len) {F : Nat} {w : BitVec 32}
    (S : Slice F [w]) {cc : CondCode} {off : BitVec 64} (hd : decode w = some (.bCond cc off))
    (hF : F % 4 = 0) (hlen : F + 4 ≤ 67272)
    (hrel : (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true)
    {To E : Nat} (hT : BitVec.ofNat 64 F + off = BitVec.ofNat 64 To) (hE : F + 4 = E)
    {a b d : BitVec 64} {s₁ s₂ : State} (A : St pl ex c₁ F a b d s₁)
    (B : St pl ex c₂ F a b d s₂) (fl : s₁.pstate = s₂.pstate) (t : Bool)
    (ht : ConditionHolds cc s₁.pstate = t)
    (k : ∀ u₁ u₂ : State, St pl ex c₁ (if t then To else E) a b d u₁ →
      St pl ex c₂ (if t then To else E) a b d u₂ → u₁.regs = s₁.regs → u₂.regs = s₂.regs →
      u₁.pstate = s₁.pstate → u₂.pstate = s₂.pstate →
      ObsEquiv (P pl ex) arity stop₁ stop₂ u₁ u₂) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  have f1 : (P pl ex).fetchMem s₁.mem s₁.pc = some (.bCond cc off) := by
    rw [A.pc]; exact fetch1 T.hP S hd hF hlen hrel A.code
  have f2 : (P pl ex).fetchMem s₂.mem s₂.pc = some (.bCond cc off) := by
    rw [B.pc]; exact fetch1 T.hP S hd hF hlen hrel B.code
  have ex1 : ∀ s : State, s.pc = pl.base + BitVec.ofNat 64 F → ConditionHolds cc s.pstate = t →
      execInstWithSvc (evalSvc (P pl ex).svc) (.bCond cc off) s =
        { s with pc := pl.base + BitVec.ofNat 64 (if t then To else E) } := by
    intro s hs hcc
    have := ex_bcond (svc := evalSvc (P pl ex).svc) (s0 := s) (pc := s.pc) (r := s.regs.regs)
      (sp := s.sp) (ps := s.pstate) (m := s.mem) (v := s.vregs.regs) cc off
    rw [mkS_self, hcc] at this
    rw [this]
    have e : (if t = true then s.pc + off else s.pc + 4#64) =
        pl.base + BitVec.ofNat 64 (if t then To else E) := by
      cases t
      · simp only [Bool.false_eq_true, if_false]
        rw [hs, BitVec.add_assoc, ← hE, BitVec.ofNat_add F 4]
      · simp only [if_true]
        rw [hs, BitVec.add_assoc, hT]
    rw [e]
    rfl
  have e1 := ex1 s₁ A.pc ht
  have e2 := ex1 s₂ B.pc (fl ▸ ht)
  refine oe_exec hc (A.pc.trans B.pc.symm) (by rw [A.sp, B.sp]; exact T.sp) A.run B.run f1 f2
    (by first | rfl | simp [leakedValues, fl]) ?_
  show ObsEquiv _ _ _ _ (execInstWithSvc (evalSvc (P pl ex).svc) _ s₁)
    (execInstWithSvc (evalSvc (P pl ex).svc) _ s₂)
  rw [e1, e2]
  exact k _ _ ⟨rfl, A.run, A.code, A.sp, A.mem, A.kp, A.x0, A.x1, A.x2, A.x3⟩
    ⟨rfl, B.run, B.code, B.sp, B.mem, B.kp, B.x0, B.x1, B.x2, B.x3⟩ rfl rfl rfl rfl

/-- An unconditional branch. -/
theorem jmp (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len) {F : Nat} {w : BitVec 32}
    (S : Slice F [w]) {off : BitVec 64} (hd : decode w = some (.b off))
    (hF : F % 4 = 0) (hlen : F + 4 ≤ 67272)
    (hrel : (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true)
    {To : Nat} (hT : BitVec.ofNat 64 F + off = BitVec.ofNat 64 To)
    {a b d : BitVec 64} {s₁ s₂ : State} (A : St pl ex c₁ F a b d s₁)
    (B : St pl ex c₂ F a b d s₂)
    (k : ∀ u₁ u₂ : State, St pl ex c₁ To a b d u₁ → St pl ex c₂ To a b d u₂ →
      u₁.regs = s₁.regs → u₂.regs = s₂.regs → u₁.pstate = s₁.pstate → u₂.pstate = s₂.pstate →
      ObsEquiv (P pl ex) arity stop₁ stop₂ u₁ u₂) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  have f1 : (P pl ex).fetchMem s₁.mem s₁.pc = some (.b off) := by
    rw [A.pc]; exact fetch1 T.hP S hd hF hlen hrel A.code
  have f2 : (P pl ex).fetchMem s₂.mem s₂.pc = some (.b off) := by
    rw [B.pc]; exact fetch1 T.hP S hd hF hlen hrel B.code
  have ex1 : ∀ s : State, s.pc = pl.base + BitVec.ofNat 64 F →
      execInstWithSvc (evalSvc (P pl ex).svc) (.b off) s =
        { s with pc := pl.base + BitVec.ofNat 64 To } := by
    intro s hs
    have := ex_b (svc := evalSvc (P pl ex).svc) (s0 := s) (pc := s.pc) (r := s.regs.regs)
      (sp := s.sp) (ps := s.pstate) (m := s.mem) (v := s.vregs.regs) off
    rw [mkS_self] at this
    rw [this]
    have e : s.pc + off = pl.base + BitVec.ofNat 64 To := by rw [hs, BitVec.add_assoc, hT]
    rw [e]
    rfl
  have e1 := ex1 s₁ A.pc
  have e2 := ex1 s₂ B.pc
  refine oe_exec hc (A.pc.trans B.pc.symm) (by rw [A.sp, B.sp]; exact T.sp) A.run B.run f1 f2
    (by first | rfl | simp [leakedValues]) ?_
  show ObsEquiv _ _ _ _ (execInstWithSvc (evalSvc (P pl ex).svc) _ s₁)
    (execInstWithSvc (evalSvc (P pl ex).svc) _ s₂)
  rw [e1, e2]
  exact k _ _ ⟨rfl, A.run, A.code, A.sp, A.mem, A.kp, A.x0, A.x1, A.x2, A.x3⟩
    ⟨rfl, B.run, B.code, B.sp, B.mem, B.kp, B.x0, B.x1, B.x2, B.x3⟩ rfl rfl rfl rfl

/-- What both returns satisfy: each is a `Ret` whose memory differs from the entry's only inside
the 16 bytes at `Xi`. -/
def Done (pl : Placement) (ex : String → Option (State → State))
    (stop₁ stop₂ : State → Prop) (c₁ c₂ : State) : Prop :=
  ∀ f₁ f₂ : State, Ret pl ex c₁ f₁ → Ret pl ex c₂ f₂ →
    Dlt (InR (c₁.regs.regs 0#5) 16) c₁.mem f₁.mem →
    Dlt (InR (c₂.regs.regs 0#5) 16) c₂.mem f₂.mem →
    ObsEquiv (P pl ex) arity stop₁ stop₂ f₁ f₂

/-- The last block, with the store of `Xi`, and the return. -/
theorem fin (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len) (M1 : Pm c₁ len)
    (M2 : Pm c₂ len) (D : Done pl ex stop₁ stop₂ c₁ c₂) {F : Nat} {W : List (BitVec 32)}
    (S : Slice F W) {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i)
    (hF : F % 4 = 0) (hlen : F + 4 * W.length ≤ 67272)
    (hrel : (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    (hk : keeps is = true)
    (hck : ckOk [0#5, 1#5, 2#5, 3#5, 30#5] false is = true)
    (hm : checkM [0#5] [⟨0#5, 0, 16, true⟩] is = true)
    {R : Nat} (hR : F + 4 * is.length = R) {w : BitVec 32} (SR : Slice R [w])
    (hdr : decode w = some (.ret (.gpr 30#5))) (hRm : R % 4 = 0) (hRl : R + 4 ≤ 67272)
    (hRrel : (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < R ∨ R + 4 ≤ r.off)) = true)
    {a b d : BitVec 64} {s₁ s₂ : State} (A : St pl ex c₁ F a b d s₁)
    (B : St pl ex c₂ F a b d s₂) : ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  have mk : ∀ (c s : State), St pl ex c F a b d s → c.sp &&& 0b1111#64 = 0#64 → Pm c len →
      chain (fun t => t = runI is s ∧ t.sp = s.sp ∧
        Dlt (RW [⟨0#5, 0, 16, true⟩] s) s.mem t.mem) is s := by
    intro c s A al M
    refine chain_multi [0#5] _ is s _ (aligned_of A.sp al) (fun r hr => ?_) hm
      (fun _ sp d => ⟨rfl, sp, d⟩)
    rw [List.mem_singleton] at hr
    subst hr
    refine rg_wr ?_
    show Wr s.mem (s.regs.regs 0#5) 16
    rw [A.mem, A.x0]; exact M.w0
  have al2 : c₂.sp &&& 0b1111#64 = 0#64 := T.sp ▸ T.al
  unfold ckOk at hck
  cases e : checkRun [0#5, 1#5, 2#5, 3#5, 30#5] false is with
  | none => rw [e] at hck; cases hck
  | some x =>
    obtain ⟨P', f⟩ := x
    refine oe_chain2 hc is _ P' false f s₁ s₂ hg e (ag3 T A B) (A.pc.trans B.pc.symm) A.run B.run
      A.code B.code (fun m j h hm => by
        rw [A.pc]; exact fetch_block T.hP S hd hF hlen hrel m j h hm)
      (mk c₁ s₁ A T.al M1) (mk c₂ s₂ B al2 M2)
      (fun t₁ t₂ q1 q2 q hpc r1 r2 cl1 cl2 hpc' => ?_)
    have kp1 : Kp c₁ t₁ := q1.1 ▸ A.kp.run hk
    have kp2 : Kp c₂ t₂ := q2.1 ▸ B.kp.run hk
    have p1 : t₁.pc = pl.base + BitVec.ofNat 64 R := by
      rw [hpc', A.pc, BitVec.add_assoc, ← BitVec.ofNat_add, hR]
    have l1 : t₁.regs.regs 30#5 = c₁.regs.regs 30#5 := kp1 30#5 (by decide) (by decide)
    have l2 : t₂.regs.regs 30#5 = c₁.regs.regs 30#5 :=
      (kp2 30#5 (by decide) (by decide)).trans T.lr.symm
    have f1 : (P pl ex).fetchMem t₁.mem t₁.pc = some (.ret (.gpr 30#5)) := by
      rw [p1]; exact fetch1 T.hP SR hdr hRm hRl hRrel cl1
    have f2 : (P pl ex).fetchMem t₂.mem t₂.pc = some (.ret (.gpr 30#5)) := by
      rw [← hpc, p1]; exact fetch1 T.hP SR hdr hRm hRl hRrel cl2
    refine oe_ret hc hpc q.sp r1 r2 f1 f2 l1 l2 ?_
    have dl : ∀ (c s t : State), St pl ex c F a b d s →
        Dlt (RW [⟨0#5, 0, 16, true⟩] s) s.mem t.mem →
        Dlt (InR (c.regs.regs 0#5) 16) c.mem t.mem := by
      intro c s t A D
      rw [A.mem] at D
      refine D.mono (fun y ⟨r, hr, _, hin⟩ => ?_)
      rw [List.mem_singleton] at hr
      subst hr
      have : InR (s.regs.regs 0#5 + BitVec.ofNat 64 0) 16 y := hin
      rwa [A.x0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact D _ _
      (ret_of rfl (q1.2.1.trans A.sp) r1 cl1 (fun k a b => kp1 k a (by omega)))
      (ret_of T.lr (q2.2.1.trans B.sp) r2 cl2 (fun k a b => kp2 k a (by omega)))
      (dl c₁ s₁ t₁ A q1.2.2) (dl c₂ s₂ t₂ B q2.2.2)

end

end AesGcmCtGh
end

section
/-! # `gcm_ghash_v8`: the paths -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGh

open Arm64 Arm64.Obj AesGcmDebianCt Leakage AesGcmCtFw
open AesGcmDebian (bytesIn)

/-- A one-word part of `gcm_ghash_v8` (word `k`), and of `gcm_ghash_v8_4x`. -/
theorem sA (k : Nat) (w : BitVec 32) (hk : k + [w].length ≤ w_gcm_ghash_v8.length)
    (h : (w_gcm_ghash_v8.drop k).take [w].length = [w]) {G : Nat} (hG : G = 0x3820 + 4 * k) :
    Slice G [w] := slice_sub s_gcm_ghash_v8 k _ hG hk h

theorem sB (k : Nat) (w : BitVec 32) (hk : k + [w].length ≤ w_gcm_ghash_v8_4x.length)
    (h : (w_gcm_ghash_v8_4x.drop k).take [w].length = [w]) {G : Nat} (hG : G = 0x3990 + 4 * k) :
    Slice G [w] := slice_sub s_gcm_ghash_v8_4x k _ hG hk h

/-- The single load advances `x2` by `x12`. -/
theorem vL (q : BitVec 2) (vt : BitVec 5) (s : State) :
    let t := runI [.simdLdSt1Multi true true q 1 (.gpr 2#5) true 12#5 vt] s
    t.regs.regs 1#5 = s.regs.regs 1#5 ∧
      t.regs.regs 2#5 = s.regs.regs 2#5 + s.regs.regs 12#5 ∧
      t.regs.regs 3#5 = s.regs.regs 3#5 ∧ t.regs.regs 12#5 = s.regs.regs 12#5 ∧
      t.pstate = s.pstate := by
  simp [runI, eff, simdLoadRegs, State.writeReg64, State.readReg64, State.writeVReg128,
    State.advancePC, Reg.fromZRBits, RegFile.read, RegFile.write]

/-- What both entry states may read: `Xi`, the table and the input. -/
structure Rds (c : State) (X1 X2 : BitVec 64) (len : Nat) : Prop where
  e1 : c.regs.regs 1#5 = X1
  e2 : c.regs.regs 2#5 = X2
  pm : Pm c len

section
variable {pl : Placement} {ex : String → Option (State → State)} {c₁ c₂ : State} {len : Nat}
  {stop₁ stop₂ : State → Prop} {X1 X2 : BitVec 64}

/-- A block that reads `k1` bytes at `X1 + o1` and `k2` bytes at `X2 + o2`. -/
theorem load (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len) {F : Nat}
    {W : List (BitVec 32)} (S : Slice F W) {is : List Instr} (hd : W.map decode = is.map some)
    (hg : ∀ i ∈ is, Good i)
    (side : F % 4 = 0 ∧ F + 4 * W.length ≤ 67272 ∧
      (opensslDebianAesGcmCtText.relocs.all fun r =>
        decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true ∧
      is.all noSt = true ∧ keeps is = true ∧ is.all (fun i => !writesReg i 0#5) = true)
    (o1 k1 o2 k2 : Nat) (h1 : o1 + k1 ≤ 192) (h2 : o2 + k2 ≤ len)
    (hm : checkM [0#5, 1#5, 2#5] (rL k1 k2) is = true)
    {d a' b' d' : BitVec 64} {n' : Nat} (hn : F + 4 * is.length = n') {s₁ s₂ : State}
    (A : St pl ex c₁ F (X1 + BitVec.ofNat 64 o1) (X2 + BitVec.ofNat 64 o2) d s₁)
    (B : St pl ex c₂ F (X1 + BitVec.ofNat 64 o1) (X2 + BitVec.ofNat 64 o2) d s₂)
    {Pu : List (BitVec 5)} {fl : Bool} (ag : Ag Pu fl s₁ s₂) (hck : ckOk Pu fl is = true)
    (v : ∀ s : State, s.regs.regs 1#5 = X1 + BitVec.ofNat 64 o1 →
      s.regs.regs 2#5 = X2 + BitVec.ofNat 64 o2 → s.regs.regs 3#5 = d →
      (runI is s).regs.regs 1#5 = a' ∧ (runI is s).regs.regs 2#5 = b' ∧
        (runI is s).regs.regs 3#5 = d')
    (k : St pl ex c₁ n' a' b' d' (runI is s₁) → St pl ex c₂ n' a' b' d' (runI is s₂) →
      ObsEquiv (P pl ex) arity stop₁ stop₂ (runI is s₁) (runI is s₂)) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  obtain ⟨hF, hlen, hrel, hns, hk, h0⟩ := side
  have ch : ∀ (c s : State), Rds c X1 X2 len → c.sp &&& 0b1111#64 = 0#64 →
      St pl ex c F (X1 + BitVec.ofNat 64 o1) (X2 + BitVec.ofNat 64 o2) d s →
      chain (fun t => t = runI is s ∧ t.sp = s.sp) is s := by
    intro c s R al A
    refine ch_load A al R.pm ?_ ?_ hm
    · rw [← R.e1]; exact rd_shift R.pm.r1 o1 k1 h1
    · rw [← R.e2]; exact rd_shift R.pm.r2 o2 k2 h2
  exact seg hc T S hd hg hF hlen hrel hns hk h0 hck hn A B ag (ch c₁ s₁ R1 T.al A)
    (ch c₂ s₂ R2 (T.sp ▸ T.al) B) (v s₁ A.x1 A.x2 A.x3) (v s₂ B.x1 B.x2 B.x3)
    (fun a b _ => k a b)

/-- The single load `ld1 {v}, [x2], x12`, in both runs. -/
theorem one (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len) {F : Nat}
    {W : List (BitVec 32)} (S : Slice F W) (q : BitVec 2) (vt : BitVec 5)
    (hd : W.map decode = [Instr.simdLdSt1Multi true true q 1 (.gpr 2#5) true 12#5 vt].map some)
    (hg : ∀ i ∈ [Instr.simdLdSt1Multi true true q 1 (.gpr 2#5) true 12#5 vt], Good i)
    (side : F % 4 = 0 ∧ F + 4 * W.length ≤ 67272 ∧
      (opensslDebianAesGcmCtText.relocs.all fun r =>
        decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    (o2 : Nat) (h2 : o2 + 16 ≤ len) {a d w : BitVec 64} {n' : Nat} (hn : F + 4 = n')
    {s₁ s₂ : State} (A : St pl ex c₁ F a (X2 + BitVec.ofNat 64 o2) d s₁)
    (B : St pl ex c₂ F a (X2 + BitVec.ofNat 64 o2) d s₂)
    (w1 : s₁.regs.regs 12#5 = w) (w2 : s₂.regs.regs 12#5 = w) (fl : s₁.pstate = s₂.pstate)
    (k : ∀ t₁ t₂ : State, St pl ex c₁ n' a (X2 + BitVec.ofNat 64 o2 + w) d t₁ →
      St pl ex c₂ n' a (X2 + BitVec.ofNat 64 o2 + w) d t₂ → t₁.regs.regs 12#5 = w →
      t₂.regs.regs 12#5 = w → t₁.pstate = s₁.pstate → t₂.pstate = s₂.pstate →
      ObsEquiv (P pl ex) arity stop₁ stop₂ t₁ t₂) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  obtain ⟨hF, hlen, hrel⟩ := side
  have V1 := vL q vt s₁
  have V2 := vL q vt s₂
  have ch : ∀ (c s : State), Rds c X1 X2 len → St pl ex c F a (X2 + BitVec.ofNat 64 o2) d s →
      chain (fun t => t = runI [.simdLdSt1Multi true true q 1 (.gpr 2#5) true 12#5 vt] s ∧
        t.sp = s.sp) [.simdLdSt1Multi true true q 1 (.gpr 2#5) true 12#5 vt] s := by
    intro c s R A
    refine ch_one A ?_ true q vt rfl
    rw [← R.e2]; exact rd_shift R.pm.r2 o2 16 h2
  refine seg hc T S hd hg hF hlen hrel (by rfl)
    (by simp [keeps, writesReg, isVec, isInt, intDest, isGpr, List.range, List.range.loop,
      Reg.fromZRBits] <;> decide)
    (by simp [writesReg, isVec, isInt, intDest, isGpr, Reg.fromZRBits] <;> decide)
    (Pu := [12#5, 0#5, 1#5, 2#5, 3#5, 30#5]) (fl := false)
    (by simp [ckOk, checkRun, checkStep, pubOk, logicOk, reads, srcs, usesF, regPub,
      Reg.fromZRBits])
    hn A B (ag4 T A B (w1.trans w2.symm) false (fun h => nomatch h)) (ch c₁ s₁ R1 A)
    (ch c₂ s₂ R2 B)
    ⟨V1.1.trans A.x1, by rw [V1.2.1, A.x2, w1], V1.2.2.1.trans A.x3⟩
    ⟨V2.1.trans B.x1, by rw [V2.2.1, B.x2, w2], V2.2.2.1.trans B.x3⟩
    (fun a b _ => k _ _ a b (V1.2.2.2.1.trans w1) (V2.2.2.2.1.trans w2) V1.2.2.2.2 V2.2.2.2.2)

end

end AesGcmCtGh
end

section
/-! # `gcm_ghash_v8`: control flow -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGh

open Arm64 Arm64.Obj AesGcmDebianCt Leakage AesGcmCtFw
open AesGcmDebian (bytesIn)

/-- The side conditions of a block at offset `F`. -/
def sideOk (F : Nat) (W : List (BitVec 32)) (is : List Instr) : Bool :=
  decide (F % 4 = 0) && decide (F + 4 * W.length ≤ 67272) &&
    (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) &&
    is.all noSt && keeps is && is.all (fun i => !writesReg i 0#5)

theorem side_of {F : Nat} {W : List (BitVec 32)} {is : List Instr} (h : sideOk F W is = true) :
    F % 4 = 0 ∧ F + 4 * W.length ≤ 67272 ∧
      (opensslDebianAesGcmCtText.relocs.all fun r =>
        decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true ∧
      is.all noSt = true ∧ keeps is = true ∧ is.all (fun i => !writesReg i 0#5) = true := by
  unfold sideOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The side conditions of a single load. -/
def side1 (F : Nat) (W : List (BitVec 32)) : Bool :=
  decide (F % 4 = 0) && decide (F + 4 * W.length ≤ 67272) &&
    (opensslDebianAesGcmCtText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off))

theorem side1_of {F : Nat} {W : List (BitVec 32)} (h : side1 F W = true) :
    F % 4 = 0 ∧ F + 4 * W.length ≤ 67272 ∧
      (opensslDebianAesGcmCtText.relocs.all fun r =>
        decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true := by
  unfold side1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The side conditions of a one-word instruction. -/
def sideW (F : Nat) : Bool :=
  decide (F % 4 = 0) && decide (F + 4 ≤ 67272) &&
    (opensslDebianAesGcmCtText.relocs.all fun r => decide (r.off < F ∨ F + 4 ≤ r.off))

theorem sideW_of {F : Nat} (h : sideW F = true) :
    F % 4 = 0 ∧ F + 4 ≤ 67272 ∧
      (opensslDebianAesGcmCtText.relocs.all fun r => decide (r.off < F ∨ F + 4 ≤ r.off)) = true := by
  unfold sideW at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

section
variable {pl : Placement} {ex : String → Option (State → State)} {c₁ c₂ : State} {len : Nat}
  {stop₁ stop₂ : State → Prop} {X1 X2 : BitVec 64}

/-- The store of `Xi` and the return of the short path, at `0x397c`. -/
theorem endShort (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len)
    (D : Done pl ex stop₁ stop₂ c₁ c₂) {a b d : BitVec 64} {s₁ s₂ : State}
    (A : St pl ex c₁ 0x397c a b d s₁) (B : St pl ex c₂ 0x397c a b d s₂) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  have h := side1_of (F := 0x397c) (W := wF) (by decide +kernel)
  have r := sideW_of (F := 0x3988) (by decide +kernel)
  exact fin hc T R1.pm R2.pm D sF dF gF h.1 h.2.1 h.2.2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (R := 0x3988) (by decide +kernel)
    (sA 90 0xd65f03c0#32 (by decide +kernel) (by decide +kernel) (by decide))
    (by decide +kernel) r.1 r.2.1 r.2.2 A B

/-- The store of `Xi` and the return of the four-block path, at `0x3c94`. -/
theorem endFour (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len)
    (D : Done pl ex stop₁ stop₂ c₁ c₂) {a b d : BitVec 64} {s₁ s₂ : State}
    (A : St pl ex c₁ 0x3c94 a b d s₁) (B : St pl ex c₂ 0x3c94 a b d s₂) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  have h := side1_of (F := 0x3c94) (W := wG) (by decide +kernel)
  have r := sideW_of (F := 0x3cd0) (by decide +kernel)
  exact fin hc T R1.pm R2.pm D sG dG gG h.1 h.2.1 h.2.2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (R := 0x3cd0) (by decide +kernel)
    (sB 208 0xd65f03c0#32 (by decide +kernel) (by decide +kernel) (by decide))
    (by decide +kernel) r.1 r.2.1 r.2.2 A B

/-- The tail of the short path, at `0x3930`. -/
theorem tailShort (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len) (D : Done pl ex stop₁ stop₂ c₁ c₂)
    {o2 : Nat} (ho : o2 ≤ len) {d : BitVec 64} {s₁ s₂ : State}
    (A : St pl ex c₁ 0x3930 (X1 + BitVec.ofNat 64 32) (X2 + BitVec.ofNat 64 o2) d s₁)
    (B : St pl ex c₂ 0x3930 (X1 + BitVec.ofNat 64 32) (X2 + BitVec.ofNat 64 o2) d s₂) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  refine load hc T R1 R2 sT dT gT (side_of (by decide +kernel)) 32 0 o2 0 (by omega) (by omega)
    (by decide +kernel) (n' := 0x397c) (by decide +kernel) A B (ag3 T A B) (by decide +kernel)
    (fun s h1 h2 h3 => ⟨(vT s).1.trans h1, (vT s).2.1.trans h2, (vT s).2.2.1.trans h3⟩)
    (fun A B => endShort hc T R1 R2 D A B)

/-- Two or three blocks. -/
theorem mid (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len) (D : Done pl ex stop₁ stop₂ c₁ c₂)
    (hl : len = 32 ∨ len = 48) {s₁ s₂ : State}
    (A : St pl ex c₁ 0x3864 (X1 + BitVec.ofNat 64 32) (X2 + BitVec.ofNat 64 16)
      (BitVec.ofNat 64 (len - 32)) s₁)
    (B : St pl ex c₂ 0x3864 (X1 + BitVec.ofNat 64 32) (X2 + BitVec.ofNat 64 16)
      (BitVec.ofNat 64 (len - 32)) s₂)
    (w1 : s₁.regs.regs 12#5 = BitVec.ofNat 64 (len - 32))
    (w2 : s₂.regs.regs 12#5 = BitVec.ofNat 64 (len - 32))
    (fl : s₁.pstate = s₂.pstate) : ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  have h32 : 32 ≤ len := by omega
  refine one hc T R1 R2 sL1 0x3#2 0x11#5 dL1 gL1 (side1_of (by decide +kernel)) 16 (by omega)
    (n' := 0x3868) (by decide) A B w1 w2 fl (fun t₁ t₂ A B w1' w2' p1 p2 => ?_)
  rw [add_add_ofNat] at A B
  have ft : t₁.pstate = t₂.pstate := by rw [p1, p2]; exact fl
  generalize ho : 16 + (len - 32) = o at A B
  have ho2 : o + 16 ≤ len := by omega
  refine load hc T R1 R2 sH2 dH2 gH2 (side_of (by decide +kernel)) 32 0 o 0 (by omega) (by omega)
    (by decide +kernel) (n' := 0x3880) (by decide +kernel) A B (ag3 T A B) (by decide +kernel)
    (fun s h1 h2 h3 => ⟨(vH2 s).1.trans h1, (vH2 s).2.1.trans h2, (vH2 s).2.2.1.trans h3⟩)
    (fun A B => ?_)
  have j := sideW_of (F := 0x3880) (by decide +kernel)
  refine jmp hc T (sA 24 0x14000004#32 (by decide +kernel) (by decide +kernel) (by decide))
    (off := 0x10#64) (by decide +kernel) j.1 j.2.1 j.2.2 (To := 0x3890) (by decide) A B
    (fun u₁ u₂ A B r1 r2 q1 q2 => ?_)
  have u12 : u₁.regs.regs 12#5 = BitVec.ofNat 64 (len - 32) := by
    rw [r1, (vH2 t₁).2.2.2.1, w1']
  have v12 : u₂.regs.regs 12#5 = BitVec.ofNat 64 (len - 32) := by
    rw [r2, (vH2 t₂).2.2.2.1, w2']
  clear r1 r2 q1 q2
  generalize hd : BitVec.ofNat 64 (len - 32) = d at A B u12 v12
  have lo : ConditionHolds .CC (AddWithCarry64 d (~~~0x20#64) true).2 = true := by
    subst hd; rcases hl with h' | h' <;> rw [h'] <;> decide
  refine load hc T R1 R2 sP0 dP0 gP0 (side_of (by decide +kernel)) 32 0 o 0 (by omega) (by omega)
    (by decide +kernel) (n' := 0x38b4) (by decide +kernel) A B
    (ag4 T A B (u12.trans v12.symm) false (fun h => nomatch h)) (by decide +kernel)
    (d' := (AddWithCarry64 d (~~~0x20#64) true).1)
    (fun s h1 h2 h3 => ⟨(vP0 s).1.trans h1, (vP0 s).2.1.trans h2,
      (vP0 s).2.2.1.trans (by rw [h3])⟩)
    (fun A' B' => ?_)
  have z1 : (runI iP0 u₁).regs.regs 12#5 = 0#64 := by
    rw [(vP0 u₁).2.2.2.1, A.x3, lo]; rfl
  have z2 : (runI iP0 u₂).regs.regs 12#5 = 0#64 := by
    rw [(vP0 u₂).2.2.2.1, B.x3, lo]; rfl
  have q1 : (runI iP0 u₁).pstate = (AddWithCarry64 d (~~~0x20#64) true).2 := by
    rw [(vP0 u₁).2.2.2.2, A.x3]
  have q2 : (runI iP0 u₂).pstate = (AddWithCarry64 d (~~~0x20#64) true).2 := by
    rw [(vP0 u₂).2.2.2.2, B.x3]
  generalize runI iP0 u₁ = a₁ at A' z1 q1 ⊢
  generalize runI iP0 u₂ = a₂ at B' z2 q2 ⊢
  refine one hc T R1 R2 sL2 0x3#2 0x10#5 dL2 gL2 (side1_of (by decide +kernel)) o ho2
    (n' := 0x38b8) (by decide) A' B' z1 z2 (q1.trans q2.symm) (fun b₁ b₂ A B z1 z2 p1 p2 => ?_)
  rw [BitVec.add_zero] at A B
  have q1 := p1.trans q1
  have q2 := p2.trans q2
  refine load hc T R1 R2 sP1 dP1 gP1 (side_of (by decide +kernel)) 32 0 o 0 (by omega) (by omega)
    (by decide +kernel) (n' := 0x38d0) (by decide +kernel) A B
    (ag4 T A B (z1.trans z2.symm) true (fun _ => q1.trans q2.symm)) (by decide +kernel)
    (fun s h1 h2 h3 => ⟨(vP1 s).1.trans h1, (vP1 s).2.1.trans h2, (vP1 s).2.2.1.trans h3⟩)
    (fun A' B' => ?_)
  have y1 : (runI iP1 b₁).regs.regs 12#5 = 0#64 := by
    rw [(vP1 b₁).2.2.2.1, z1, ite_self]
  have y2 : (runI iP1 b₂).regs.regs 12#5 = 0#64 := by
    rw [(vP1 b₂).2.2.2.1, z2, ite_self]
  have q1 := (vP1 b₁).2.2.2.2.trans q1
  have q2 := (vP1 b₂).2.2.2.2.trans q2
  generalize runI iP1 b₁ = e₁ at A' y1 q1 ⊢
  generalize runI iP1 b₂ = e₂ at B' y2 q2 ⊢
  refine one hc T R1 R2 sL3 0x3#2 0x11#5 dL3 gL3 (side1_of (by decide +kernel)) o ho2
    (n' := 0x38d4) (by decide) A' B' y1 y2 (q1.trans q2.symm) (fun f₁ f₂ A B y1 y2 p1 p2 => ?_)
  rw [BitVec.add_zero] at A B
  have q1 := p1.trans q1
  have q2 := p2.trans q2
  refine load hc T R1 R2 sP2 dP2 gP2 (side_of (by decide +kernel)) 32 0 o 0 (by omega) (by omega)
    (by decide +kernel) (n' := 0x3918) (by decide +kernel) A B (ag3 T A B) (by decide +kernel)
    (fun s h1 h2 h3 => ⟨(vP2 s).1.trans h1, (vP2 s).2.1.trans h2, (vP2 s).2.2.1.trans h3⟩)
    (fun A' B' => ?_)
  have q1 := (vP2 f₁).2.2.2.2.trans q1
  have q2 := (vP2 f₂).2.2.2.2.trans q2
  generalize runI iP2 f₁ = g₁ at A' q1 ⊢
  generalize runI iP2 f₂ = g₂ at B' q2 ⊢
  have j := sideW_of (F := 0x3918) (by decide +kernel)
  have hs : ConditionHolds .CS (AddWithCarry64 d (~~~0x20#64) true).2 = false := by
    subst hd; rcases hl with h' | h' <;> rw [h'] <;> decide
  refine br hc T (sA 62 0x54fffbc2#32 (by decide +kernel) (by decide +kernel) (by decide))
    (cc := .CS) (off := 0xffffffffffffff78#64) (by decide +kernel) j.1 j.2.1 j.2.2
    (To := 0x3890) (E := 0x391c) (by decide) (by decide) A' B' (q1.trans q2.symm) false
    (by rw [q1]; exact hs) (fun h₁ h₂ A B r1 r2 _ _ => ?_)
  simp only [Bool.false_eq_true, if_false] at A B
  refine load hc T R1 R2 sE0 dE0 gE0 (side_of (by decide +kernel)) 32 0 o 0 (by omega) (by omega)
    (by decide +kernel) (n' := 0x392c) (by decide +kernel) A B (ag3 T A B) (by decide +kernel)
    (d' := (AddWithCarry64 (AddWithCarry64 d (~~~0x20#64) true).1 0x20#64 false).1)
    (fun s h1 h2 h3 => ⟨(vE0 s).1.trans h1, (vE0 s).2.1.trans h2,
      (vE0 s).2.2.1.trans (by rw [h3])⟩)
    (fun A' B' => ?_)
  have q1 : (runI iE0 h₁).pstate =
      (AddWithCarry64 (AddWithCarry64 d (~~~0x20#64) true).1 0x20#64 false).2 := by
    rw [(vE0 h₁).2.2.2.2, A.x3]
  have q2 : (runI iE0 h₂).pstate =
      (AddWithCarry64 (AddWithCarry64 d (~~~0x20#64) true).1 0x20#64 false).2 := by
    rw [(vE0 h₂).2.2.2.2, B.x3]
  generalize runI iE0 h₁ = k₁ at A' q1 ⊢
  generalize runI iE0 h₂ = k₂ at B' q2 ⊢
  have j := sideW_of (F := 0x392c) (by decide +kernel)
  have he : ConditionHolds .EQ
      (AddWithCarry64 (AddWithCarry64 d (~~~0x20#64) true).1 0x20#64 false).2 =
        decide (len = 32) := by
    subst hd; rcases hl with h' | h' <;> rw [h'] <;> decide
  refine br hc T (sA 67 0x54000280#32 (by decide +kernel) (by decide +kernel) (by decide))
    (cc := .EQ) (off := 0x50#64) (by decide +kernel) j.1 j.2.1 j.2.2
    (To := 0x397c) (E := 0x3930) (by decide) (by decide) A' B' (q1.trans q2.symm)
    (decide (len = 32)) (by rw [q1]; exact he) (fun m₁ m₂ A B _ _ _ _ => ?_)
  by_cases h : len = 32
  · simp only [h, decide_true, if_true] at A B
    exact endShort hc T R1 R2 D A B
  · simp only [h, decide_false, Bool.false_eq_true, if_false] at A B
    exact tailShort hc T R1 R2 D (by omega) A B

/-- Fewer than four blocks. -/
theorem shortPath (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len) (D : Done pl ex stop₁ stop₂ c₁ c₂)
    (hl : len = 16 ∨ len = 32 ∨ len = 48) {s₁ s₂ : State}
    (A : St pl ex c₁ 0x382c (X1 + BitVec.ofNat 64 0) (X2 + BitVec.ofNat 64 0)
      (BitVec.ofNat 64 len) s₁)
    (B : St pl ex c₂ 0x382c (X1 + BitVec.ofNat 64 0) (X2 + BitVec.ofNat 64 0)
      (BitVec.ofNat 64 len) s₂) : ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  have h16 : 16 ≤ len := by omega
  refine load hc T R1 R2 sH1 dH1 gH1 (side_of (by decide +kernel)) 0 48 0 16 (by omega)
    (by omega) (by decide +kernel) (n' := 0x3860) (by decide +kernel) A B (ag3 T A B)
    (by decide +kernel) (a' := X1 + BitVec.ofNat 64 32) (b' := X2 + BitVec.ofNat 64 16)
    (d' := (AddWithCarry64 (BitVec.ofNat 64 len) (~~~0x20#64) true).1)
    (fun s h1 h2 h3 => ⟨(vH1 s).1.trans (by rw [h1]; exact add_add_ofNat X1 0 32),
      (vH1 s).2.1.trans (by rw [h2]; exact add_add_ofNat X2 0 16),
      (vH1 s).2.2.1.trans (by rw [h3])⟩)
    (fun A' B' => ?_)
  have q1 : (runI iH1 s₁).pstate =
      (AddWithCarry64 (BitVec.ofNat 64 len) (~~~0x20#64) true).2 := by
    rw [(vH1 s₁).2.2.2.2, A.x3]
  have q2 : (runI iH1 s₂).pstate =
      (AddWithCarry64 (BitVec.ofNat 64 len) (~~~0x20#64) true).2 := by
    rw [(vH1 s₂).2.2.2.2, B.x3]
  have z1 : (runI iH1 s₁).regs.regs 12#5 = (if ConditionHolds .EQ
      (AddWithCarry64 (BitVec.ofNat 64 len) (~~~0x20#64) true).2 then 0#64 else 16#64) := by
    rw [(vH1 s₁).2.2.2.1, A.x3]
  have z2 : (runI iH1 s₂).regs.regs 12#5 = (if ConditionHolds .EQ
      (AddWithCarry64 (BitVec.ofNat 64 len) (~~~0x20#64) true).2 then 0#64 else 16#64) := by
    rw [(vH1 s₂).2.2.2.1, B.x3]
  generalize runI iH1 s₁ = a₁ at A' z1 q1 ⊢
  generalize runI iH1 s₂ = a₂ at B' z2 q2 ⊢
  have j := sideW_of (F := 0x3860) (by decide +kernel)
  have lo : ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 len) (~~~0x20#64) true).2 =
      decide (len = 16) := by
    rcases hl with h' | h' | h' <;> rw [h'] <;> decide
  refine br hc T (sA 16 0x54000683#32 (by decide +kernel) (by decide +kernel) (by decide))
    (cc := .CC) (off := 0xd0#64) (by decide +kernel) j.1 j.2.1 j.2.2
    (To := 0x3930) (E := 0x3864) (by decide) (by decide) A' B' (q1.trans q2.symm)
    (decide (len = 16)) (by rw [q1]; exact lo) (fun u₁ u₂ A B r1 r2 p1 p2 => ?_)
  by_cases h : len = 16
  · simp only [h, decide_true, if_true] at A B
    exact tailShort hc T R1 R2 D (by omega) A B
  · simp only [h, decide_false, Bool.false_eq_true, if_false] at A B
    have hm : len = 32 ∨ len = 48 := by omega
    have ed : (AddWithCarry64 (BitVec.ofNat 64 len) (~~~0x20#64) true).1 =
        BitVec.ofNat 64 (len - 32) := by
      rcases hm with h' | h' <;> rw [h'] <;> decide
    have ew : (if ConditionHolds .EQ
        (AddWithCarry64 (BitVec.ofNat 64 len) (~~~0x20#64) true).2 then 0#64 else 16#64) =
          BitVec.ofNat 64 (len - 32) := by
      rcases hm with h' | h' <;> rw [h'] <;> decide
    rw [ed] at A B
    exact mid hc T R1 R2 D hm A B (by rw [r1, z1, ew]) (by rw [r2, z2, ew])
      (by rw [p1, p2, q1, q2])

end

end AesGcmCtGh
end

section
/-! # `gcm_ghash_v8_4x` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGh

open Arm64 Arm64.Obj AesGcmDebianCt Leakage AesGcmCtFw
open AesGcmDebian (bytesIn)

section
variable {pl : Placement} {ex : String → Option (State → State)} {c₁ c₂ : State} {len : Nat}
  {stop₁ stop₂ : State → Prop} {X1 X2 : BitVec 64}

/-- The tail on the remaining `r = len % 64` bytes, from `0x3ae8`. -/
theorem tail4 (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len) (D : Done pl ex stop₁ stop₂ c₁ c₂)
    {o r : Nat} (ho : o + r ≤ len) (hr : r = 0 ∨ r = 16 ∨ r = 32 ∨ r = 48) {d : BitVec 64}
    (hd : d = BitVec.ofNat 64 r - 64#64) {s₁ s₂ : State}
    (A : St pl ex c₁ 0x3ae8 (X1 + BitVec.ofNat 64 48) (X2 + BitVec.ofNat 64 o) d s₁)
    (B : St pl ex c₂ 0x3ae8 (X1 + BitVec.ofNat 64 48) (X2 + BitVec.ofNat 64 o) d s₂) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  have e1 : (AddWithCarry64 d 0x40#64 false).1 = BitVec.ofNat 64 r := by
    rw [hd]; rcases hr with h' | h' | h' | h' <;> rw [h'] <;> decide
  refine load hc T R1 R2 sQ1 dQ1 gQ1 (side_of (by decide +kernel)) 48 0 o 0 (by omega) (by omega)
    (by decide +kernel) (n' := 0x3b10) (by decide +kernel) A B (ag3 T A B) (by decide +kernel)
    (d' := BitVec.ofNat 64 r)
    (fun s h1 h2 h3 => ⟨(vQ1 s).1.trans h1, (vQ1 s).2.1.trans h2,
      (vQ1 s).2.2.1.trans (by rw [h3, e1])⟩)
    (fun A' B' => ?_)
  have q1 : (runI iQ1 s₁).pstate = (AddWithCarry64 d 0x40#64 false).2 := by
    rw [(vQ1 s₁).2.2.2.2, A.x3]
  have q2 : (runI iQ1 s₂).pstate = (AddWithCarry64 d 0x40#64 false).2 := by
    rw [(vQ1 s₂).2.2.2.2, B.x3]
  generalize runI iQ1 s₁ = a₁ at A' q1 ⊢
  generalize runI iQ1 s₂ = a₂ at B' q2 ⊢
  have j := sideW_of (F := 0x3b10) (by decide +kernel)
  have he : ConditionHolds .EQ (AddWithCarry64 d 0x40#64 false).2 = decide (r = 0) := by
    rw [hd]; rcases hr with h' | h' | h' | h' <;> rw [h'] <;> decide
  refine br hc T (sB 96 0x54000c20#32 (by decide +kernel) (by decide +kernel) (by decide))
    (cc := .EQ) (off := 0x184#64) (by decide +kernel) j.1 j.2.1 j.2.2
    (To := 0x3c94) (E := 0x3b14) (by decide) (by decide) A' B' (q1.trans q2.symm)
    (decide (r = 0)) (by rw [q1]; exact he) (fun u₁ u₂ A B _ _ _ _ => ?_)
  by_cases h0 : r = 0
  · simp only [h0, decide_true, if_true] at A B
    exact endFour hc T R1 R2 D A B
  simp only [h0, decide_false, Bool.false_eq_true, if_false] at A B
  refine load hc T R1 R2 sC dC gC (side_of (by decide +kernel)) 48 0 o 0 (by omega) (by omega)
    (by decide +kernel) (n' := 0x3b18) (by decide +kernel) A B (ag3 T A B) (by decide +kernel)
    (fun s h1 h2 h3 => ⟨(vC s).1.trans h1, (vC s).2.1.trans h2, (vC s).2.2.1.trans h3⟩)
    (fun A' B' => ?_)
  have q1 : (runI iC u₁).pstate = (AddWithCarry64 (BitVec.ofNat 64 r) (~~~0x20#64) true).2 := by
    rw [(vC u₁).2.2.2.2, A.x3]
  have q2 : (runI iC u₂).pstate = (AddWithCarry64 (BitVec.ofNat 64 r) (~~~0x20#64) true).2 := by
    rw [(vC u₂).2.2.2.2, B.x3]
  generalize runI iC u₁ = b₁ at A' q1 ⊢
  generalize runI iC u₂ = b₂ at B' q2 ⊢
  have j := sideW_of (F := 0x3b18) (by decide +kernel)
  have hlo : ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 r) (~~~0x20#64) true).2 =
      decide (r = 16) := by
    rcases hr with h' | h' | h' | h'
    · exact absurd h' h0
    all_goals rw [h']; decide
  refine br hc T (sB 98 0x54000943#32 (by decide +kernel) (by decide +kernel) (by decide))
    (cc := .CC) (off := 0x128#64) (by decide +kernel) j.1 j.2.1 j.2.2
    (To := 0x3c40) (E := 0x3b1c) (by decide) (by decide) A' B' (q1.trans q2.symm)
    (decide (r = 16)) (by rw [q1]; exact hlo) (fun v₁ v₂ A B _ _ p1 p2 => ?_)
  by_cases h16 : r = 16
  · simp only [h16, decide_true, if_true] at A B
    refine load hc T R1 R2 sR1 dR1 gR1 (side_of (by decide +kernel)) 48 0 o 16 (by omega)
      (by omega) (by decide +kernel) (n' := 0x3c94) (by decide +kernel) A B (ag3 T A B)
      (by decide +kernel)
      (fun s h1 h2 h3 => ⟨(vR1 s).1.trans h1, (vR1 s).2.1.trans h2, (vR1 s).2.2.1.trans h3⟩)
      (fun A' B' => endFour hc T R1 R2 D A' B')
  simp only [h16, decide_false, Bool.false_eq_true, if_false] at A B
  have j := sideW_of (F := 0x3b1c) (by decide +kernel)
  have heq : ConditionHolds .EQ (AddWithCarry64 (BitVec.ofNat 64 r) (~~~0x20#64) true).2 =
      decide (r = 32) := by
    rcases hr with h' | h' | h' | h'
    · exact absurd h' h0
    all_goals rw [h']; decide
  have q1 := p1.trans q1
  have q2 := p2.trans q2
  refine br hc T (sB 99 0x54000520#32 (by decide +kernel) (by decide +kernel) (by decide))
    (cc := .EQ) (off := 0xa4#64) (by decide +kernel) j.1 j.2.1 j.2.2
    (To := 0x3bc0) (E := 0x3b20) (by decide) (by decide) A B (q1.trans q2.symm)
    (decide (r = 32)) (by rw [q1]; exact heq) (fun w₁ w₂ A B _ _ _ _ => ?_)
  by_cases h32 : r = 32
  · simp only [h32, decide_true, if_true] at A B
    refine load hc T R1 R2 sR2 dR2 gR2 (side_of (by decide +kernel)) 48 0 o 32 (by omega)
      (by omega) (by decide +kernel) (n' := 0x3c38) (by decide +kernel) A B (ag3 T A B)
      (by decide +kernel)
      (fun s h1 h2 h3 => ⟨(vR2 s).1.trans h1, (vR2 s).2.1.trans h2, (vR2 s).2.2.1.trans h3⟩)
      (fun A' B' => ?_)
    have j := sideW_of (F := 0x3c38) (by decide +kernel)
    exact jmp hc T (sB 170 0x14000017#32 (by decide +kernel) (by decide +kernel) (by decide))
      (off := 0x5c#64) (by decide +kernel) j.1 j.2.1 j.2.2 (To := 0x3c94) (by decide) A' B'
      (fun _ _ A B _ _ _ _ => endFour hc T R1 R2 D A B)
  simp only [h32, decide_false, Bool.false_eq_true, if_false] at A B
  have h48 : r = 48 := by omega
  refine load hc T R1 R2 sR3 dR3 gR3 (side_of (by decide +kernel)) 48 0 o 48 (by omega)
    (by omega) (by decide +kernel) (n' := 0x3bbc) (by decide +kernel) A B (ag3 T A B)
    (by decide +kernel)
    (fun s h1 h2 h3 => ⟨(vR3 s).1.trans h1, (vR3 s).2.1.trans h2, (vR3 s).2.2.1.trans h3⟩)
    (fun A' B' => ?_)
  have j := sideW_of (F := 0x3bbc) (by decide +kernel)
  exact jmp hc T (sB 139 0x14000036#32 (by decide +kernel) (by decide +kernel) (by decide))
    (off := 0xd8#64) (by decide +kernel) j.1 j.2.1 j.2.2 (To := 0x3c94) (by decide) A' B'
    (fun _ _ A B _ _ _ _ => endFour hc T R1 R2 D A B)

/-- `x3` after the loop has taken `k + 64` bytes off the length, for the last `k < 64` of them. -/
theorem x3_exit (n k : Nat) (h : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 (k + 64) = BitVec.ofNat 64 (n - k) - 64#64 := by
  rw [BitVec.ofNat_add, ← BitVec.sub_sub, ofNat_sub64 n k h]

/-- The four-block loop, at `0x3a20`: `j` iterations done. -/
theorem loop4 (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len) (D : Done pl ex stop₁ stop₂ c₁ c₂)
    (hlen : len < 2 ^ 64) (h16 : len % 16 = 0) :
    ∀ (m j : Nat), len - 64 * j = m → 128 + 64 * j ≤ len → ∀ (s₁ s₂ : State),
      St pl ex c₁ 0x3a20 (X1 + BitVec.ofNat 64 48) (X2 + BitVec.ofNat 64 (64 * (j + 1)))
        (BitVec.ofNat 64 (len - (128 + 64 * j))) s₁ →
      St pl ex c₂ 0x3a20 (X1 + BitVec.ofNat 64 48) (X2 + BitVec.ofNat 64 (64 * (j + 1)))
        (BitVec.ofNat 64 (len - (128 + 64 * j))) s₂ →
      ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro j hm hj s₁ s₂ A B
    generalize hd : BitVec.ofNat 64 (len - (128 + 64 * j)) = d at A B
    refine load hc T R1 R2 sBody dBody gBody (side_of (by decide +kernel)) 48 0 (64 * (j + 1)) 64
      (by omega) (by omega) (by decide +kernel) (n' := 0x3ae4) (by decide +kernel) A B
      (ag3 T A B) (by decide +kernel) (b' := X2 + BitVec.ofNat 64 (64 * (j + 2)))
      (d' := (AddWithCarry64 d (~~~0x40#64) true).1)
      (fun s h1 h2 h3 => ⟨(vBody s).1.trans h1,
        (vBody s).2.1.trans (by
          rw [h2, show 64 * (j + 2) = 64 * (j + 1) + 64 by omega]
          exact add_add_ofNat X2 _ 64),
        (vBody s).2.2.1.trans (by rw [h3])⟩)
      (fun A' B' => ?_)
    have q1 : (runI iBody s₁).pstate = (AddWithCarry64 d (~~~0x40#64) true).2 := by
      rw [(vBody s₁).2.2.2.2, A.x3]
    have q2 : (runI iBody s₂).pstate = (AddWithCarry64 d (~~~0x40#64) true).2 := by
      rw [(vBody s₂).2.2.2.2, B.x3]
    generalize runI iBody s₁ = a₁ at A' q1 ⊢
    generalize runI iBody s₂ = a₂ at B' q2 ⊢
    have hdn : d.toNat = len - (128 + 64 * j) := by
      rw [← hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hcs : ConditionHolds .CS (AddWithCarry64 d (~~~0x40#64) true).2 =
        decide (192 + 64 * j ≤ len) := by
      rw [cs_sub, decide_eq_decide, hdn, show (0x40#64).toNat = 64 from rfl]
      omega
    have jj := sideW_of (F := 0x3ae4) (by decide +kernel)
    refine br hc T (sB 85 0x54fff9e2#32 (by decide +kernel) (by decide +kernel) (by decide))
      (cc := .CS) (off := 0xffffffffffffff3c#64) (by decide +kernel) jj.1 jj.2.1 jj.2.2
      (To := 0x3a20) (E := 0x3ae8) (by decide) (by decide) A' B' (q1.trans q2.symm)
      (decide (192 + 64 * j ≤ len)) (by rw [q1]; exact hcs) (fun u₁ u₂ A B _ _ _ _ => ?_)
    rw [awc_sub] at A B
    by_cases h : 192 + 64 * j ≤ len
    · simp only [h, decide_true, if_true] at A B
      have e : d - 0x40#64 = BitVec.ofNat 64 (len - (128 + 64 * (j + 1))) := by
        rw [← hd, show (0x40#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
          ofNat_sub64 _ _ (by omega)]
        congr 1
      rw [e] at A B
      exact ih (len - 64 * (j + 1)) (by omega) (j + 1) rfl (by omega) u₁ u₂ A B
    · simp only [h, decide_false, Bool.false_eq_true, if_false] at A B
      have e : d - 0x40#64 = BitVec.ofNat 64 (len - (128 + 64 * j)) - 64#64 := by rw [← hd]
      exact tail4 hc T R1 R2 D (o := 64 * (j + 2)) (r := len - (128 + 64 * j)) (by omega)
        (by omega) e A B

/-- Four blocks or more, from `0x3990`. -/
theorem four (hc : StopCompat stop₁ stop₂) (T : Two pl ex c₁ c₂ len)
    (R1 : Rds c₁ X1 X2 len) (R2 : Rds c₂ X1 X2 len) (D : Done pl ex stop₁ stop₂ c₁ c₂)
    (hlen : len < 2 ^ 64) (h16 : len % 16 = 0) (h64 : 64 ≤ len) {s₁ s₂ : State}
    (A : St pl ex c₁ 0x3990 (X1 + BitVec.ofNat 64 0) (X2 + BitVec.ofNat 64 0)
      (BitVec.ofNat 64 len) s₁)
    (B : St pl ex c₂ 0x3990 (X1 + BitVec.ofNat 64 0) (X2 + BitVec.ofNat 64 0)
      (BitVec.ofNat 64 len) s₂) : ObsEquiv (P pl ex) arity stop₁ stop₂ s₁ s₂ := by
  generalize hd : BitVec.ofNat 64 len = d at A B
  refine load hc T R1 R2 sQ0 dQ0 gQ0 (side_of (by decide +kernel)) 0 96 0 64 (by omega) (by omega)
    (by decide +kernel) (n' := 0x3a14) (by decide +kernel) A B (ag3 T A B) (by decide +kernel)
    (a' := X1 + BitVec.ofNat 64 48) (b' := X2 + BitVec.ofNat 64 64)
    (d' := (AddWithCarry64 d (~~~0x80#64) true).1)
    (fun s h1 h2 h3 => ⟨(vQ0 s).1.trans (by rw [h1]; exact add_add_ofNat X1 0 48),
      (vQ0 s).2.1.trans (by rw [h2]; exact add_add_ofNat X2 0 64),
      (vQ0 s).2.2.1.trans (by rw [h3])⟩)
    (fun A' B' => ?_)
  have q1 : (runI iQ0 s₁).pstate = (AddWithCarry64 d (~~~0x80#64) true).2 := by
    rw [(vQ0 s₁).2.2.2.2, A.x3]
  have q2 : (runI iQ0 s₂).pstate = (AddWithCarry64 d (~~~0x80#64) true).2 := by
    rw [(vQ0 s₂).2.2.2.2, B.x3]
  generalize runI iQ0 s₁ = a₁ at A' q1 ⊢
  generalize runI iQ0 s₂ = a₂ at B' q2 ⊢
  have hdn : d.toNat = len := by rw [← hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  have hcc : ConditionHolds .CC (AddWithCarry64 d (~~~0x80#64) true).2 =
      decide (len < 128) := by
    rw [cc_sub, decide_eq_decide, hdn, show (0x80#64).toNat = 128 from rfl]
  have jj := sideW_of (F := 0x3a14) (by decide +kernel)
  refine br hc T (sB 33 0x540006a3#32 (by decide +kernel) (by decide +kernel) (by decide))
    (cc := .CC) (off := 0xd4#64) (by decide +kernel) jj.1 jj.2.1 jj.2.2
    (To := 0x3ae8) (E := 0x3a18) (by decide) (by decide) A' B' (q1.trans q2.symm)
    (decide (len < 128)) (by rw [q1]; exact hcc) (fun u₁ u₂ A B _ _ _ _ => ?_)
  rw [awc_sub] at A B
  by_cases h : len < 128
  · simp only [h, decide_true, if_true] at A B
    have e : d - 0x80#64 = BitVec.ofNat 64 (len - 64) - 64#64 := by
      rw [← hd]; exact x3_exit len 64 h64
    exact tail4 hc T R1 R2 D (o := 64) (r := len - 64) (by omega) (by omega) e A B
  · simp only [h, decide_false, Bool.false_eq_true, if_false] at A B
    have jj := sideW_of (F := 0x3a18) (by decide +kernel)
    refine jmp hc T (sB 34 0x14000002#32 (by decide +kernel) (by decide +kernel) (by decide))
      (off := 0x8#64) (by decide +kernel) jj.1 jj.2.1 jj.2.2 (To := 0x3a20) (by decide) A B
      (fun v₁ v₂ A B _ _ _ _ => ?_)
    have e : d - 0x80#64 = BitVec.ofNat 64 (len - (128 + 64 * 0)) := by
      rw [← hd, show (0x80#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
        ofNat_sub64 _ _ (by omega)]
    rw [e] at A B
    exact loop4 hc T R1 R2 D hlen h16 _ 0 rfl (by omega) v₁ v₂ A B

end

/-! ## The contract -/

theorem ghashV8 : ctPublicCallOk "gcm_ghash_v8" 4 ghashPre ghashPub ghashPost := by
  refine publicCallOk_intro 0x3820 (by decide +kernel) (by decide +kernel) fun pl ex hE => ?_
  intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hpub hp₁ hp₂ hk
  obtain ⟨roH, roI, xi, ht, m⟩ := x₁
  obtain ⟨roH', roI', xi', ht', m'⟩ := x₂
  have hP := placeable hE
  have e0 : c₁.regs.regs 0#5 = c₂.regs.regs 0#5 := ha 0#5 (by decide)
  have e1 : c₁.regs.regs 1#5 = c₂.regs.regs 1#5 := ha 1#5 (by decide)
  have e2 : c₁.regs.regs 2#5 = c₂.regs.regs 2#5 := ha 2#5 (by decide)
  have e3 : c₁.regs.regs 3#5 = c₂.regs.regs 3#5 := ha 3#5 (by decide)
  have x0 : ∀ c : State, c.readReg64 .x0 = c.regs.regs 0#5 := fun c => readGpr_eq c 0#5 (by decide)
  have x1 : ∀ c : State, c.readReg64 .x1 = c.regs.regs 1#5 := fun c => readGpr_eq c 1#5 (by decide)
  have x2 : ∀ c : State, c.readReg64 .x2 = c.regs.regs 2#5 := fun c => readGpr_eq c 2#5 (by decide)
  have x3 : ∀ c : State, c.readReg64 .x3 = c.regs.regs 3#5 := fun c => readGpr_eq c 3#5 (by decide)
  simp only [ghashPre, x0, x1, x2, x3] at hp₁ hp₂
  obtain ⟨⟨lx1, lh1, l31, l16, lm⟩, m1⟩ := split_pre hp₁
  obtain ⟨⟨lx2, lh2, l32, -, -⟩, m2⟩ := split_pre hp₂
  have hmm : m'.length = m.length := by rw [← l31, ← l32, e3]
  have pm : ∀ (c : State) (roH roI : Bool) (xi ht m : List (BitVec 8)) (F : SepProp),
      xi.length = 16 → ht.length = 192 →
      (c.mem ⊨ (c.regs.regs 0#5 ↦ₛ xi) ∗
        ((bytesIn roH (c.regs.regs 1#5) ht ∗ bytesIn roI (c.regs.regs 2#5) m) ∗
          lib.dataInit pl ∗ F)) → Pm c m.length := by
    intro c roH roI xi ht m F lx lh h
    refine ⟨rd_of (readable_of_rw h) 16 (by omega), wr_of h 16 (by omega), ?_, ?_⟩
    · exact rw_of_rd (Satisfies.of_eq h (show _ = bytesIn roH (c.regs.regs 1#5) ht ∗
        ((c.regs.regs 0#5 ↦ₛ xi) ∗ bytesIn roI (c.regs.regs 2#5) m ∗ lib.dataInit pl ∗ F) by
          ac_rfl)) 192 (by omega)
    · exact rw_of_rd (Satisfies.of_eq h (show _ = bytesIn roI (c.regs.regs 2#5) m ∗
        ((c.regs.regs 0#5 ↦ₛ xi) ∗ bytesIn roH (c.regs.regs 1#5) ht ∗ lib.dataInit pl ∗ F) by
          ac_rfl)) m.length (Nat.le_refl _)
  have M1 := pm c₁ roH roI xi ht m F₁ lx1 lh1 m1
  have M2 := pm c₂ roH' roI' xi' ht' m' F₂ lx2 lh2 m2
  rw [hmm] at M2
  have T : Two pl ex c₁ c₂ m.length := ⟨hP, he.sp, he.al, e0, e1, e2, he.lr⟩
  have R1 : Rds c₁ (c₁.regs.regs 1#5) (c₁.regs.regs 2#5) m.length := ⟨rfl, rfl, M1⟩
  have R2 : Rds c₂ (c₁.regs.regs 1#5) (c₁.regs.regs 2#5) m.length := ⟨e1.symm, e2.symm, M2⟩
  have D : Done pl ex stop₁ stop₂ c₁ c₂ := by
    intro f₁ f₂ r1 r2 d1 d2
    refine hk f₁ f₂ r1 r2 ?_
    have post : ∀ (c f : State) (roH roI : Bool) (xi ht m : List (BitVec 8)) (F : SepProp),
        xi.length = 16 →
        (c.mem ⊨ (c.regs.regs 0#5 ↦ₛ xi) ∗
          ((bytesIn roH (c.regs.regs 1#5) ht ∗ bytesIn roI (c.regs.regs 2#5) m) ∗
            lib.dataInit pl ∗ F)) → Dlt (InR (c.regs.regs 0#5) 16) c.mem f.mem →
        ∃ y : List (BitVec 8), y.length = 16 ∧
          Returns pl ((c.readReg64 .x0 ↦ₛ y) ∗ bytesIn roH (c.readReg64 .x1) ht ∗
            bytesIn roI (c.readReg64 .x2) m) F f := by
      intro c f roH roI xi ht m F lx h d
      obtain ⟨y, ly, my⟩ := back1 h d (fun a k => by rw [lx]; exact k)
      refine ⟨y, ly.trans lx, ?_⟩
      unfold Returns
      rw [x0, x1, x2]
      exact Satisfies.of_eq my (by ac_rfl)
    exact ⟨post c₁ f₁ roH roI xi ht m F₁ lx1 m1 d1,
      post c₂ f₂ roH' roI' xi' ht' m' F₂ lx2 m2 d2⟩
  have hlen : m.length < 2 ^ 64 := by rw [← l31]; exact BitVec.isLt _
  have h3 : c₁.regs.regs 3#5 = BitVec.ofNat 64 m.length := by
    rw [← l31, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => by simp
  have A : St pl ex c₁ 0x3820 (c₁.regs.regs 1#5 + BitVec.ofNat 64 0)
      (c₁.regs.regs 2#5 + BitVec.ofNat 64 0) (BitVec.ofNat 64 m.length) c₁ :=
    ⟨he.pc₁, he.run₁, he.code₁, rfl, rfl, Kp.refl _, rfl, (z _).symm, (z _).symm, h3⟩
  have B : St pl ex c₂ 0x3820 (c₁.regs.regs 1#5 + BitVec.ofNat 64 0)
      (c₁.regs.regs 2#5 + BitVec.ofNat 64 0) (BitVec.ofNat 64 m.length) c₂ :=
    ⟨he.pc₂, he.run₂, he.code₂, rfl, rfl, Kp.refl _, rfl, by rw [z, e1], by rw [z, e2],
      e3.symm.trans h3⟩
  refine load hc T R1 R2 sH0 dH0 gH0 (side_of (by decide +kernel)) 0 0 0 0 (by omega) (by omega)
    (by decide +kernel) (n' := 0x3828) (by decide +kernel) A B (ag3 T A B) (by decide +kernel)
    (fun s h1 h2 h3 => ⟨(vH0 s).1.trans h1, (vH0 s).2.1.trans h2, (vH0 s).2.2.1.trans h3⟩)
    (fun A' B' => ?_)
  have q1 : (runI iH0 c₁).pstate =
      (AddWithCarry64 (BitVec.ofNat 64 m.length) (~~~0x40#64) true).2 := by
    rw [(vH0 c₁).2.2.2.2, A.x3]
  have q2 : (runI iH0 c₂).pstate =
      (AddWithCarry64 (BitVec.ofNat 64 m.length) (~~~0x40#64) true).2 := by
    rw [(vH0 c₂).2.2.2.2, B.x3]
  generalize runI iH0 c₁ = a₁ at A' q1 ⊢
  generalize runI iH0 c₂ = a₂ at B' q2 ⊢
  have hcs : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 m.length) (~~~0x40#64) true).2 =
      decide (64 ≤ m.length) := by
    rw [cs_sub, decide_eq_decide, show (0x40#64).toNat = 64 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlen]
  have jj := sideW_of (F := 0x3828) (by decide +kernel)
  refine br hc T (sA 2 0x54000b42#32 (by decide +kernel) (by decide +kernel) (by decide))
    (cc := .CS) (off := 0x168#64) (by decide +kernel) jj.1 jj.2.1 jj.2.2
    (To := 0x3990) (E := 0x382c) (by decide) (by decide) A' B' (q1.trans q2.symm)
    (decide (64 ≤ m.length)) (by rw [q1]; exact hcs) (fun u₁ u₂ A B _ _ _ _ => ?_)
  by_cases h : 64 ≤ m.length
  · simp only [h, decide_true, if_true] at A B
    exact four hc T R1 R2 D hlen lm h A B
  · simp only [h, decide_false, Bool.false_eq_true, if_false] at A B
    exact shortPath hc T R1 R2 D (by omega) A B

end AesGcmCtGh
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "gcm_ghash_v8" 4 ghashPre ghashPub ghashPost :=
  AesGcmCtGh.ghashV8
