-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOkAll_OPENSSL_malloc_free_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-09T15:35:28.066374+00:00
-- url     : https://prove2.me/submissions/e69009c0-9f5a-4672-8c08-d94254454fd0

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2
import Theorems.hex_a7.hex_60.Thm_AeadNoLeaksBoringssl_internalOkAll_ERR_put_error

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

/-- Two read-write singleton heaps are disjoint if and only if their addresses are distinct. -/
theorem disjoint_singleton_iff (a₁ a₂ : BitVec 64) (v₁ v₂ : BitVec 8) :
    (Heap.singleton a₁ v₁).Disjoint (Heap.singleton a₂ v₂) ↔ a₁ ≠ a₂ := by
  constructor
  · intro hd heq
    subst heq
    have ha := hd.1 a₁
    simp [Heap.singleton] at ha
  · intro hne
    refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ h => (by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> contradiction),
      fun _ => Or.inl rfl⟩
    by_cases hx1 : x = a₁ <;> simp [Heap.singleton, hx1, hne]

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

theorem Entails.of_eq {P Q : SepProp} (heq : P = Q := by ac_rfl) : P ⊢ Q :=
  heq ▸ Entails.refl P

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

theorem pure_sepConj_eq (φ : Prop) (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  ext h; rw [pure_sepConj_holds]; exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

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

namespace AeadNoLeaksFw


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

end AeadNoLeaksFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem v2_step_of_gate {cpu : V2.Cpu} {p : Program} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i) :
    V2.Step V2.isa cpu p s (p.evalInst i s) := by
  have hx : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, hq⟩

/-- Rewrite the current state (`mkS …`) into an equal one. -/
theorem Reach.congr {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop} (h : s' = s)
    (hr : Reach cpu p s' Q) : Reach cpu p s Q := h ▸ hr

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). The gate is discharged from the proof's `CpuHas` hypothesis (or, for an
instruction that needs no capability, from `cpuHas_nil`). -/
theorem Reach.mk {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg h

/-- One step, keeping track of the loaded code. -/
theorem Reach.mkC {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) :=
    Step.exec hrun hf
  exact Reach.exec hrun hf hg (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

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

end AeadNoLeaksFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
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

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  bsslAeadLib.program pl ex

abbrev T : CodeBlock := bsslAeadText

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_externs : bsslAeadText.externs =
    ["OPENSSL_memory_alloc", "OPENSSL_memory_free", "__errno_location", "abort", "calloc", "free",
      "malloc", "memmove", "memset", "pthread_getspecific", "pthread_key_create", "pthread_mutex_lock",
      "pthread_mutex_unlock", "pthread_once", "pthread_setspecific"] := by unfold bsslAeadText; rfl

theorem text_align : bsslAeadText.align = 64 := by unfold bsslAeadText; rfl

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
    (bsslAeadLib.text.patched pl).length = 28888 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = bsslAeadLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1
theorem linkOk (h : EnvOk cpu env ex) : Link.PlacedLib.LinkOk bsslAeadLib env.pl ex := h.2.2.1
theorem undefFree (h : EnvOk cpu env ex) : env.pl.undefWeak "OPENSSL_memory_free" = true :=
  h.2.2.2.2.1
theorem hooksOk (h : EnvOk cpu env ex) : HooksOk env ex := h.2.2.2.2.2.2.1

end

theorem textPlaceable {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    bsslAeadText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat + 28888 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : bsslAeadLib.Placeable pl) (e : String)
    (he : e ∈ bsslAeadText.externs) : 28888 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((bsslAeadText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (bsslAeadText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 28888) :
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

theorem externFns_eq : Link.PlacedLib.externFns bsslAeadLib =
    bsslAeadText.externs := by
  unfold Link.PlacedLib.externFns
  rw [lib_text, text_externs]
  unfold bsslAeadLib bsslAeadData
  decide

/-- Under `LinkOk`, the hook found at an external function's address is its own. -/
theorem hook_extern {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) (e : String)
    (he : e ∈ bsslAeadText.externs) :
    (P pl ex).externAt? (pl.ρ e) = ex e := by
  have h := findSome_stub hL.1 e (externFns_eq ▸ he) bsslAeadText.externs
    (fun x hx => externFns_eq ▸ hx)
  have hany : bsslAeadText.externs.any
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (bsslAeadLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 28888 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := bsslAeadLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((bsslAeadLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (bsslAeadText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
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
    (h : bsslAeadText.relocAt? off = none) :
    bsslAeadText.patchedWord pl off = bsslAeadText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (bsslAeadPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : bsslAeadText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AeadNoLeaksFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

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

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_str64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ha,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldr64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead (sp + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (sp + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## Flags of `cmp` -/

theorem al16_iff (x : BitVec 64) : (x &&& 0b1111#64 = 0#64) ↔ x.toNat % 16 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AeadNoLeaksFw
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

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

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

theorem reloc_range {pl : Placement} (hP : bsslAeadLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 28888 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = bsslAeadPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-- A relocation other than a direct branch is never an undefined weak branch. -/
theorem undefWeakBranch_nonbranch (pl : Placement) (r : RelocEntry)
    (h : (r.kind == .call26 || r.kind == .jump26) = false) : T.undefWeakBranch pl r = false := by
  unfold CodeBlock.undefWeakBranch; rw [h]; simp

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26 ∨ r.kind = .jump26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false) {w : BitVec 32}
    (hw : T.wordAt off = w) (hW : w &&& 0x7c000000#32 = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (if w.getLsbD 31 then .bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))
        else .b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht : T.relocTarget pl off r = T.target pl r := by
    unfold CodeBlock.relocTarget; rw [hb]; split <;> simp_all
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [hnw]; rfl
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
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false)
    (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hnw hw (by decide)]; rfl

/-- `b sym` (`jump26`), a tail call. -/
theorem fetch_b {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .jump26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false)
    (hw : T.wordAt off = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inr hk) hb hnw hw (by decide)]; rfl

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

/-- `adrp xN, sym; add xN, xN, :lo12:sym` (adjacent, relaxed by the linker or not) puts
`sym + addend` into `xN`. -/
theorem adrp_add {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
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
  have hnu1 : T.undefWeakBranch pl r1 = false := undefWeakBranch_nonbranch pl r1 (by rw [k1]; decide)
  have hnu2 : T.undefWeakBranch pl r2 = false := undefWeakBranch_nonbranch pl r2 (by rw [k2]; decide)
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
    simp only [hrx, hprev, g1, hnu1, ht1, hw1, Bool.false_and, Bool.false_eq_true, if_false]
    rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) = if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else lo12Word 0 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [hnr2, e4, d4, hrx, g2, hnu2, ht2, tt, hw2, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, if_false]
    rw [k2]; rfl
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  cases hx : pl.relax off
  · simp only [hx, Bool.false_eq_true, if_false] at f1 f2
    rw [ht1, k1] at hr1
    rw [decode_adrp cA hr1, hrd, fromZR_ne hn] at f1
    rw [decode_addLo12 cB, rd2, rn2, fromSP_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_add_imm _ _ hn hn, upd_upd, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl r1).extractLsb' 0 12).zeroExtend 64 = T.target pl r1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · simp only [hx, if_true] at f1 f2
    have hr2 : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      have := (textPlaceable hP).relaxed_ok off r2 (by rw [← hrx] at hx; exact hx) h2
      rwa [tt] at this
    rw [decode_nopWord] at f1
    rw [decode_adrRelaxed _ hr2, rd2, fromZR_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_nop, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + _), BitVec.sub_add_cancel]
    exact h

/-! ## GOT accesses -/

/-- The two relocated instructions of a GOT access, in the linker's three shapes. -/
theorem got_site {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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
  have hnu1 : T.undefWeakBranch pl r1 = false := undefWeakBranch_nonbranch pl r1 (by rw [k1]; decide)
  have hnu2 : T.undefWeakBranch pl r2 = false := undefWeakBranch_nonbranch pl r2 (by rw [k2]; decide)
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
    simp only [x1, hprev, g1, hnu1, ht1, hw1, hg, Bool.and_assoc, gprev, gprev', Bool.true_and,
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
    simp only [x2, e4, d4, x1, g2, hnu2, ht2, tt, hw2, hg, Bool.false_and, Bool.true_and,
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

/-- Under `pl`, the GOT access at `off` is relaxed by the linker, to `NOP` + `ADR`
(`pl.relax off`) or to `ADRP` + `ADD` (`pl.relax (off + 4)`). -/
def gotDirect (pl : Placement) (off : Nat) : Bool :=
  pl.relax off || pl.relax (off + 4)

/-- An unrelaxed GOT access puts the 8 bytes of the GOT slot (at `pl.ρ sym`) into `xN`. -/
theorem got_load {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) (hd : gotDirect pl off = false) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m) (hc : m.canRead (T.target pl r1) 8 = true)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (m.read64 (T.target pl r1))) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  obtain ⟨hn, _, s2, _, s4⟩ := got_site hP hCL h1 h2 hg hw1 hw2 hrd
  simp only [gotDirect, Bool.or_eq_false_iff] at hd
  obtain ⟨c1, c2⟩ := hd
  have e : pageOf (pl.base + BitVec.ofNat 64 off) +
      (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) = pageOf (T.target pl r1) := by
    rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
  have e2 : pageOf (T.target pl r1) + (T.target pl r1 &&& 0xfff#64) = T.target pl r1 :=
    pageOf_add_lo _
  refine Reach.mk hrun (s2 c1) ?_
  rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4, e]
  refine Reach.mk hrun (s4 c1 c2) ?_
  rw [ex_ldr64_gpr _ _ hn hn _ (by rw [upd_same, e2]; exact hc), upd_upd, upd_same, e2, pc4]
  exact h

end AeadNoLeaksFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

theorem memRegion_split (a : BitVec 64) (n k : Nat) (hnk : n + k < 2 ^ 64) :
    memRegion a (n + k) ⊢ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a (n + k) hnk h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  rw [pointsToBytes_split a bs n (by omega)] at hb
  have e1 : (bs.take n).length = n := by simp [hl]
  have e2 : (bs.drop n).length = k := by simp [hl]
  have m1 := bytes_entails_memRegion a (bs.take n)
  have m2 := bytes_entails_memRegion (a + BitVec.ofNat 64 n) (bs.drop n)
  rw [e1] at m1
  rw [e2] at m2
  exact sepConj_mono m1 m2 h hb

theorem memRegion_merge (a b : BitVec 64) (n k : Nat) (hb : b = a + BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    memRegion a n ∗ memRegion b k ⊢ memRegion a (n + k) := by
  subst hb
  intro h hh
  have h2 := sepConj_mono (memRegion_entails_bytes a n hn)
    (memRegion_entails_bytes (a + BitVec.ofNat 64 n) k hk) h hh
  rw [sepExists_sepConj] at h2
  obtain ⟨bs1, h2⟩ := h2
  dsimp only at h2
  rw [sepConj_comm, sepExists_sepConj] at h2
  obtain ⟨bs2, h2⟩ := h2
  dsimp only at h2
  have h3 : (⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2)).holds h := by
    have := Entails.of_eq (P := (⌜bs2.length = k⌝ ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs2)) ∗
      (⌜bs1.length = n⌝ ∗ (a ↦ₛ bs1)))
      (Q := ⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2))
    exact this h h2
  obtain ⟨hl1, h3⟩ := pure_sepConj_holds.mp h3
  obtain ⟨hl2, h3⟩ := pure_sepConj_holds.mp h3
  have := bytes_entails_memRegion a (bs1 ++ bs2)
  rw [pointsToBytes_append, hl1, List.length_append, hl1, hl2] at this
  exact this h h3

/-! ## Reading -/

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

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

end AeadNoLeaksFw
end

section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl
open VerifiedLibraries.Musl

/-! ## Judgments -/

/-- What the library lends every call beside the precondition: the read-only data objects and the
two weak GOT slots (`withData`). -/
def Lent (pl : Placement) : SepProp := roData pl ∗ weakGot pl

/-- The goal of a run: the final state of the subroutine entered at `s0` (a normal return). -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R)

/-- The general goal of a run: any outcome the spec (with the lent data) allows. -/
def Outcome {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  SubroutineOutcome (withData pl spec) x R s0 sf

theorem outcome_of_done {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} (h : Done pl spec x R s0 sf) : Outcome pl spec x R s0 sf :=
  Or.inl ⟨h.1, h.2.1, Satisfies.of_eq h.2.2 (by simp only [withData, Lent, sepConj_assoc])⟩

/-- The hypotheses of a run from the entry of a judgment: `EnvOk` unpacked by the caller (see
`Program`), the entry state running at `entry`, the precondition with `Lent` and the frame, the stack
aligned, the code loaded. -/
def EntryOk {α : Type} (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State))
    (entry : BitVec 64) (spec : Spec α) (x : α) (R : SepProp) (s0 : State) : Prop :=
  EnvOk cpu env ex ∧ s0.pc = entry ∧ s0.status = .Running ∧
    (s0.mem ⊨ spec.pre x s0 ∗ Lent env.pl ∗ R) ∧ (s0.sp &&& 0b1111#64) = 0#64 ∧
    (P env.pl ex).CodeLoaded s0.mem

/-- `codeOkAll` from runs reaching any allowed outcome. -/
theorem codeOkAll_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨sf, hst, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq hpre (by simp only [withData, Lent, sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩
  exact ⟨sf, hst, ho⟩

/-- The entry address of a symbol of the block. -/
theorem fnAddr_entry {name : String} {off : Nat} (hsym : lookup name bsslAeadText.symbols = some off) :
    (fun pl => bsslAeadLib.fnAddr pl name) = fun pl => pl.base + BitVec.ofNat 64 off := by
  funext pl; exact fnAddr_of hsym

theorem internalOkAll_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOkAll (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    internalOkAll name spec :=
  ⟨hmem, by rw [show (fun pl => lib.fnAddr pl name) = _ from fnAddr_entry hsym]; exact h⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ Lent pl ∗ R) :
    Done pl spec x R s0 (mkS s1 pc r sp ps m v) := by
  refine ⟨⟨?_, hsp, hrun⟩, ⟨hsp, ?_⟩, hpost⟩
  · rw [mkS_pc, hpc]; rfl
  · have g : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
        (mkS s1 pc r sp ps m v).readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
      intro k h1 h2
      have hk : k ≠ 31#5 := by intro e; subst e; simp at h2
      rw [mkS_readGpr, if_neg hk, readGpr_eq s0 k hk, hr k h1 h2]
    have w : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        ((mkS s1 pc r sp ps m v).vregs.read k).truncate 64 = (s0.vregs.read k).truncate 64 :=
      fun k h1 h2 => hv k h1 h2
    refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g 29#5 (by decide) (by decide), ?_⟩
    simp only [calleeSavedVRegs, VRegFile.calleeSaved]
    rw [w 8#5 (by decide) (by decide), w 9#5 (by decide) (by decide),
      w 10#5 (by decide) (by decide), w 11#5 (by decide) (by decide),
      w 12#5 (by decide) (by decide), w 13#5 (by decide) (by decide),
      w 14#5 (by decide) (by decide), w 15#5 (by decide) (by decide)]

/-! ## Calls -/

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

theorem kept_of_cs {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (h : CalleeSavedPreserved (mkS s0 pc r sp ps m v) sf) : KeptRegs sf r := by
  intro k hk1 hk2
  obtain ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := h
  have g : ∀ j : BitVec 5, j ≠ 31#5 → sf.readReg64 (.gpr j) =
      (mkS s0 pc r sp ps m v).readReg64 (.gpr j) → sf.regs.regs j = r j := by
    intro j hj e
    rw [readGpr_eq sf j hj, mkS_readGpr, if_neg hj] at e
    exact e
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j
  · exact g _ (by decide) a19
  · exact g _ (by decide) a20
  · exact g _ (by decide) a21
  · exact g _ (by decide) a22
  · exact g _ (by decide) a23
  · exact g _ (by decide) a24
  · exact g _ (by decide) a25
  · exact g _ (by decide) a26
  · exact g _ (by decide) a27
  · exact g _ (by decide) a28
  · exact g 29#5 (by decide) a29

/-- What a caller knows after a call from the registers `r`, `sp`, `v` with return address
`r 30`: the state `sf` is running at the return address with the callee-saved state restored,
the code still loaded. -/
structure Ret (p : Program) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (sf : State) : Prop where
  running : sf.status = .Running
  pc : sf.pc = r 30#5
  sp : sf.sp = sp
  kept : KeptRegs sf r
  vkept : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (sf.vregs.regs k).truncate 64 = (v k).truncate 64
  code : p.CodeLoaded sf.mem

theorem ret_of_outcome {p : Program} {α : Type} {spec : Spec α} {x : α} {F : SepProp}
    {sb : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    (hout : SubroutineOutcome spec x F (mkS sb pc r sp ps m v) sf)
    (hCL : p.CodeLoaded sf.mem) :
    Ret p r sp v sf ∧ (sf.mem ⊨ spec.post x (mkS sb pc r sp ps m v) sf ∗ F) := by
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  rotate_left
  · rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · rw [hexit] at hex; exact (sat_false hex).elim
  · rw [hoom] at hoomc; exact (sat_false hoomc).elim
  refine ⟨⟨hrunf, ?_, hspf, kept_of_cs hcs, ?_, hCL⟩, hpost⟩
  · rw [hpcf]
    show (mkS sb pc r sp ps m v).readReg64 (.gpr 30#5) = r 30#5
    rw [mkS_readGpr, if_neg (by decide)]
  · intro k h1 h2
    have hv := hcs.2.2.2.2.2.2.2.2.2.2.2
    simp only [calleeSavedVRegs, VRegFile.calleeSaved, Prod.mk.injEq] at hv
    obtain ⟨a8, a9, a10, a11, a12, a13, a14, a15⟩ := hv
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    interval_cases j
    · exact a8
    · exact a9
    · exact a10
    · exact a11
    · exact a12
    · exact a13
    · exact a14
    · exact a15

/-- The general call rule: as `call_entry`, for a callee whose contract allows outcomes other than
a normal return (`allowOomWhen`, panics, exits); `hother` says the caller's goal accepts each. -/
theorem call_entry_gen {α : Type} {cpu : V2.Cpu} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : V2.subroutine_ok V2.isa cpu p tgt spec)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu p (mkS sb tgt r sp ps m v) sf → p.CodeLoaded sf.mem)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q)
    (hother : ∀ sf : State, SubroutineOutcome spec x F (mkS sb tgt r sp ps m v) sf →
      sf.status ≠ .Running → Q sf) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre (by simpa [State.spAligned] using hal)
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨hs, ho⟩ | ⟨code, hs, ho⟩ | ⟨hs, ho⟩
  · have hn : SubroutineOutcome ({ pre := spec.pre, post := spec.post } : Spec α) x F
        (mkS sb tgt r sp ps m v) sf := Or.inl ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcs⟩, hpost⟩
    obtain ⟨h1, h2⟩ := ret_of_outcome (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hn
      (hpres sf hsteps)
    exact hcont sf h1 h2
  all_goals
    refine Reach.done (hother sf ?_ (by rw [hs]; simp))
  · exact Or.inr (Or.inl ⟨hs, ho⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨code, hs, ho⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs, ho⟩))

/-! ## Hooks -/

/-- At the address of the external function `e`, with the return address in `r 30`: the hook runs
and returns through its contract `spec`. -/
theorem hook_entry {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.ρ e)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨f, hf, hok⟩ := hs
  obtain ⟨hkf, hsym, hout⟩ := hok x F (mkS sb tgt r sp ps m v) hrun hpre
    (by simpa [State.spAligned] using hal)
  have hat : (P pl ex).externAt? (mkS sb tgt r sp ps m v).pc = some f := by
    rw [mkS_pc, htgt, hook_extern hL e he, hf]
  have hst1 : Steps (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    Steps.step (Step.externHook (by simpa using hrun) hat hkf hsym) (Steps.refl _)
  have hst : V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    V2.Steps.step (V2.Step.externHook (by simpa using hrun) hat hkf hsym) (V2.Steps.refl _)
  refine Reach.steps hst ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (codeLoaded_steps hst1 hCL)
  exact hcont _ h1 h2

section
variable {env : LibEnv} {ex : String → Option (State → State)}

theorem memset_hook (h : HooksOk env ex) : HookSat ex "memset" cryptoMemsetSpec.keepsTrace := h.1
theorem malloc_hook (h : HooksOk env ex) : HookSat ex "malloc" (Libc.AllocLog.mallocSpec env.A env.ea) := h.2.2.2.2.1
theorem free_hook (h : HooksOk env ex) : HookSat ex "free" (Libc.AllocLog.freeSpec env.A) := h.2.2.2.2.2.2.1

end

theorem extern_free : "free" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_malloc : "malloc" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_memset : "memset" ∈ bsslAeadText.externs := by rw [text_externs]; decide

end AeadNoLeaksFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AeadNoLeaksFw
end

section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P)

/-! ## Abstract states -/

/-- The abstract state: `s0` with `pc`, memory, flags and both register files replaced. -/
def mkS (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile) :
    State :=
  { s0 with pc := pc, mem := m, pstate := ps, regs := rf, vregs := vf }

section
variable (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile)

@[simp] theorem mkS_mem : (mkS s0 pc m ps rf vf).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc m ps rf vf).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc m ps rf vf).sp = s0.sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc m ps rf vf).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc m ps rf vf).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc m ps rf vf).vregs = vf := rfl
@[simp] theorem mkS_regs : (mkS s0 pc m ps rf vf).regs = rf := rfl

end

end ChachaPolyPort
end

section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

/-- Keeps the names that the `open … (…)` lines list reachable when a solution is pruned. -/
instance portKeep : Inhabited Unit :=
  have _ := (@AeadNoLeaksFw.lo, @AeadNoLeaksFw.hi, @AeadNoLeaksFw.pm, @AeadNoLeaksFw.revD)
  have _ := @AeadNoLeaksFw.trunc64_eq_lo
  have _ := @AeadNoLeaksFw.ext8_eq
  have _ := @AeadNoLeaksFw.lo_append
  have _ := @AeadNoLeaksFw.hi_append
  have _ := @AeadNoLeaksFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort
end

section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (lo hi revD lo_append hi_append)

end ChachaPolyPort
end

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AeadNoLeaksFw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
section
set_option autoImplicit false
namespace AeadNoLeaksMf2.Frozen
open Arm64

theorem write8_cells_ne (m : Memory) (b a : BitVec 64) (v : BitVec 8) (h : a ≠ b) :
    (m.write8 b v).cells a = m.cells a := by
  unfold Memory.write8; simp [h]

theorem perm_write8 (m : Memory) (b a : BitVec 64) (v : BitVec 8) :
    (m.write8 b v).perm a = m.perm a := by
  unfold Memory.write8 Memory.rawPerm Memory.perm
  by_cases h : a = b
  · subst h
    dsimp only
    simp only [↓reduceIte]
    rcases m.cells a with _ | ⟨_ | p, _⟩ <;> rfl
  · simp [h]

theorem allPerm_iff (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m.allPerm p a n = true ↔ ∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true := by
  induction n generalizing a with
  | zero => simp [Memory.allPerm]
  | succ n ih =>
    simp only [Memory.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      rcases i with _ | i
      · simpa using h0
      · have := hs i (by omega)
        have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [e] at this
        exact this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      exact this


/-- Keeping the cells of every read-execute byte. -/
def KeepRx (m m' : Memory) : Prop := ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a

theorem KeepRx.refl (m : Memory) : KeepRx m m := fun _ _ => rfl

theorem perm_eq_of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.perm a = m.perm a := by
  unfold Memory.perm; rw [h]

theorem KeepRx.trans {m₁ m₂ m₃ : Memory} (h₁ : KeepRx m₁ m₂) (h₂ : KeepRx m₂ m₃) : KeepRx m₁ m₃ := by
  intro a ha
  have e1 := h₁ a ha
  have hp : m₂.perm a = some Perm.rx := by rw [perm_eq_of_cells e1]; exact ha
  rw [h₂ a hp, e1]

theorem ne_of_writable {m : Memory} {a b : BitVec 64} (ha : m.perm a = some Perm.rx)
    (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true) : a ≠ b := by
  rintro rfl
  rw [ha] at hb
  simp [Option.w, Option.x, Perm.rx] at hb

theorem keep_write8 {m : Memory} {b : BitVec 64} (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true)
    (v : BitVec 8) : KeepRx m (m.write8 b v) :=
  fun a ha => write8_cells_ne m b a v (ne_of_writable ha hb)

abbrev Wr (m : Memory) (b : BitVec 64) : Prop :=
  ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true

theorem wr_at {m : Memory} {b : BitVec 64} {n : Nat} (h : m.canWrite b n = true) {i : Nat}
    (hi : i < n) : Wr m (b + BitVec.ofNat 64 i) := (allPerm_iff m _ b n).1 h i hi

theorem keep_write16 {m : Memory} {b : BitVec 64} (h : m.canWrite b 2 = true) (v : BitVec 16) :
    KeepRx m (m.write16 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  simp only [Memory.write16]
  refine (keep_write8 h0 _).trans (keep_write8 ?_ _)
  simp only [Wr, perm_write8] at h1 ⊢; exact h1

theorem keep_write32 {m : Memory} {b : BitVec 64} (h : m.canWrite b 4 = true) (v : BitVec 32) :
    KeepRx m (m.write32 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  simp only [Memory.write32]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem keep_write64 {m : Memory} {b : BitVec 64} (h : m.canWrite b 8 = true) (v : BitVec 64) :
    KeepRx m (m.write64 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  have h4 : Wr m (b + 4#64) := wr_at h (i := 4) (by omega)
  have h5 : Wr m (b + 5#64) := wr_at h (i := 5) (by omega)
  have h6 : Wr m (b + 6#64) := wr_at h (i := 6) (by omega)
  have h7 : Wr m (b + 7#64) := wr_at h (i := 7) (by omega)
  simp only [Memory.write64]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))))))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem perm_writeSized (m : Memory) (sz : MemWidth) (b v : BitVec 64) :
    (m.writeSized sz b v).perm = m.perm := by
  funext a
  cases sz <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, perm_write8]

theorem keep_writeSized {m : Memory} {sz : MemWidth} {b : BitVec 64} (h : m.canWrite b sz.bytes = true)
    (v : BitVec 64) : KeepRx m (m.writeSized sz b v) := by
  cases sz
  · exact keep_write8 (by simpa [Memory.canWrite, Memory.allPerm] using h) _
  · exact keep_write16 h _
  · exact keep_write32 h _
  · exact keep_write64 h _


theorem allPerm_congr {m m' : Memory} (h : m'.perm = m.perm) (p : Option Perm → Bool) (a : BitVec 64)
    (n : Nat) : m'.allPerm p a n = m.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, h, ih]

theorem foldl_write_keep (sz : MemWidth) (addr : Nat → BitVec 64) (val : Nat → BitVec 64) (l : List Nat) :
    ∀ (m : Memory), (∀ k ∈ l, m.canWrite (addr k) sz.bytes = true) →
      KeepRx m (l.foldl (fun m k => m.writeSized sz (addr k) (val k)) m) := by
  induction l with
  | nil => intro m _; exact KeepRx.refl _
  | cons k l ih =>
    intro m hl
    simp only [List.foldl_cons]
    refine (keep_writeSized (hl k (by simp)) _).trans (ih _ fun k' hk' => ?_)
    have e : (m.writeSized sz (addr k) (val k)).canWrite (addr k') sz.bytes = m.canWrite (addr k') sz.bytes :=
      allPerm_congr (perm_writeSized m sz _ _) _ _ _
    rw [e]; exact hl k' (by simp [hk'])

theorem canWrite_sub {m : Memory} {ea : BitVec 64} {e n : Nat} (h : m.canWrite ea (n * e) = true)
    {k : Nat} (hk : k < n) : m.canWrite (ea + BitVec.ofNat 64 (k * e)) e = true := by
  refine (allPerm_iff m _ _ e).2 fun i hi => ?_
  have := wr_at h (i := k * e + i) (by
    have : (k + 1) * e ≤ n * e := Nat.mul_le_mul_right e hk
    rw [Nat.add_mul] at this; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

theorem foldl_mem (F : State → Nat → State) (hF : ∀ acc k, (F acc k).mem = acc.mem) (l : List Nat) :
    ∀ s : State, (l.foldl F s).mem = s.mem := by
  induction l with
  | nil => intro s; rfl
  | cons k l ih => intro s; simp only [List.foldl_cons]; rw [ih, hF]

theorem advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl
theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl
theorem setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl

theorem lane_keep (i : V2.SimdLaneInstr) (s : State) : KeepRx s.mem (V2.execSimdLane i s).mem := by
  unfold V2.execSimdLane
  dsimp only
  repeat' split
  all_goals first | exact KeepRx.refl _ | skip
  all_goals
    first
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [foldl_mem _ ?_]
       · exact KeepRx.refl _
       · intro acc k; rfl)
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [setMem_mem]
       refine foldl_write_keep _ _ _ _ _ fun k hk => ?_
       exact canWrite_sub (by simpa using ‹¬(!s.mem.canWrite _ _) = true›) (List.mem_range.1 hk))
    | skip


/-! ## The other extension groups write no memory -/

theorem fin_mem (s : State) (rd : BitVec 5) (res : BitVec 128) (f : BitVec 32) :
    (V2.SimdScalar.finish s rd res f).mem = s.mem := rfl
theorem undef_mem (s : State) (w : String) : (V2.SimdScalar.undefinedFields s w).mem = s.mem := rfl
theorem finEx_mem (s : State) (rd : BitVec 5) (e : Nat) (r : Except String (BitVec 128))
    (f : Option (BitVec 32)) : (V2.SimdScalar.finishExcept s rd e r f).mem = s.mem := by
  unfold V2.SimdScalar.finishExcept; split <;> rfl

theorem shiftImm_mem (u : Bool) (immh : BitVec 4) (immb : BitVec 3) (op : BitVec 5) (rn rd : BitVec 5)
    (s : State) : (V2.SimdScalar.execShiftImm u immh immb op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execShiftImm
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeSame_mem (u : Bool) (size : BitVec 2) (rm op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeSame u size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeSame
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeDiff_mem (size : BitVec 2) (rm : BitVec 5) (op : BitVec 4) (rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeDiff size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeDiff
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem twoReg_mem (u : Bool) (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execTwoRegMisc u size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execTwoRegMisc
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem pairwise_mem (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execPairwise size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execPairwise
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem scalar_mem (i : V2.SimdScalar.Instr) (s : State) : (V2.SimdScalar.exec i s).mem = s.mem := by
  cases i <;> simp only [V2.SimdScalar.exec] <;> split
  all_goals first
    | exact shiftImm_mem _ _ _ _ _ _ _ | exact threeSame_mem _ _ _ _ _ _ _
    | exact threeDiff_mem _ _ _ _ _ _ | exact twoReg_mem _ _ _ _ _ _ | exact pairwise_mem _ _ _ _ _
    | rfl

theorem elem_mem (i : V2.SimdElem.Instr) (s : State) : (V2.SimdElem.exec i s).mem = s.mem := by
  unfold V2.SimdElem.exec
  dsimp only
  split <;> rfl

theorem sm_mem (i : V2.CryptoSm.Instr) (s : State) : (V2.CryptoSm.exec i s).mem = s.mem := by
  unfold V2.CryptoSm.exec
  cases i <;> rfl

theorem keep_of_eq {m m' : Memory} (h : m' = m) : KeepRx m m' := by subst h; exact KeepRx.refl _

theorem isa_keep (i : V2.isa.Instr) (s : State) : KeepRx s.mem (V2.isa.exec i s).mem := by
  rcases i with (i | i) | (i | i)
  · exact keep_of_eq (scalar_mem i s)
  · exact keep_of_eq (elem_mem i s)
  · exact lane_keep i s
  · exact keep_of_eq (sm_mem i s)


/-! ## One v2 step keeps the code loaded -/

theorem cl_of_keepRx {p : Program} {m m' : Memory} (h : p.CodeLoaded m) (hk : KeepRx m m') :
    p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hk _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

theorem cl_of_keepsFrozen {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hk : m.KeepsFrozen m') : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨hb, hp, hlf⟩ := h.2.2 i hi
  have hf : m.Frozen (p.base + BitVec.ofNat 64 i) := by
    unfold Memory.Frozen; rw [hp]; rfl
  obtain ⟨hb', hp', hlf', _⟩ := hk _ hf
  exact ⟨hb'.trans hb, hp'.trans hp, hlf'.trans hlf⟩

theorem fetch_base {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : V2.fetchMem V2.isa p m pc = some (.base i)) : p.fetchMem m pc = some i := by
  unfold V2.fetchMem at h
  unfold Program.fetchMem
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · unfold V2.decode at h
        rename_i h1 h2 h3
        simp only [h1, h2, h3, if_false, Bool.false_eq_true, Bool.not_eq_true] at *
        revert h
        cases hd : Arm64.decode (m.read32 pc) with
        | none => simp
        | some j => intro h; simp at h; simp [h]

theorem execBase_cases (cpu : V2.Cpu) (p : Program) (i : Instr) (s : State) :
    (V2.execBase cpu p i s).mem = s.mem ∨ V2.execBase cpu p i s = p.evalInst i s := by
  unfold V2.execBase
  split
  · split
    · split
      · left; show ((s.writeReg64 _ cpu.midr).advancePC).mem = s.mem
        rw [advancePC_mem, writeReg64_mem]
      · left; rfl
    · right; rfl
  · right; rfl

theorem step_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Step V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  cases h with
  | exec hr hf =>
    rename_i d
    unfold V2.execDecoded
    split
    · cases d with
      | base i =>
        have hst : Step p s (p.evalInst i s) := Step.exec hr (fetch_base hf)
        show p'.CodeLoaded (V2.execBase cpu p i s).mem
        rcases execBase_cases cpu p i s with h | h
        · rw [h]; exact hL
        · rw [h]; exact Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hL
      | ext i => exact cl_of_keepRx hL (isa_keep i s)
    · exact hL
  | halt_unmapped hr hf he => exact hL
  | externHook hr he hk hs => exact cl_of_keepsFrozen hL hk
  | extern_fault hr he hn => exact hL

theorem steps_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Steps V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  induction h with
  | refl _ => exact hL
  | step h1 _ ih => exact ih (step_cl h1 p' hL)

end AeadNoLeaksMf2.Frozen

end
end

section
section
/-! # Rules shared by the error and allocation layer proofs: 32-bit memory, `ldst32` and
non-adjacent GOT relocations, a few instructions, and calls to functions that may end the process
for lack of memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

variable {cpu : V2.Cpu}

theorem steps_cl {p : Program} {s sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := Frozen.steps_cl h p hL

/-! ## 32-bit points-to -/

def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

/-! ## Regions -/

theorem sat_region_bytes {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp} (hn : n < 2 ^ 64)
    (hs : m ⊨ memRegion a n ∗ F) : ∃ bs : List (BitVec 8), bs.length = n ∧ m ⊨ (a ↦ₛ bs) ∗ F := by
  have h := sat_sep_mono hs (memRegion_entails_bytes a n hn)
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨bs, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  exact ⟨bs, h.1, h.2⟩

theorem sat_bytes_region {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} (n : Nat)
    (hn : bs.length = n) (hs : m ⊨ (a ↦ₛ bs) ∗ F) : m ⊨ memRegion a n ∗ F :=
  hn ▸ sat_sep_mono hs (bytes_entails_memRegion a bs)

/-- Split `n + k` bytes of a region. -/
theorem sat_split {m : Memory} {a : BitVec 64} (n k : Nat) (hnk : n + k < 2 ^ 64) {F : SepProp}
    (hs : m ⊨ memRegion a (n + k) ∗ F) :
    m ⊨ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k ∗ F :=
  Satisfies.of_eq (sat_sep_mono hs (memRegion_split a n k hnk)) (by rw [sepConj_assoc])

/-- Join two adjacent regions. -/
theorem sat_merge {m : Memory} {a b : BitVec 64} {n k : Nat} {F : SepProp}
    (hb : b = a + BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hk : k < 2 ^ 64)
    (hs : m ⊨ memRegion a n ∗ memRegion b k ∗ F) : m ⊨ memRegion a (n + k) ∗ F :=
  sat_sep_mono (Satisfies.of_eq hs (by rw [sepConj_assoc])) (memRegion_merge a b n k hb hn hk)

/-- The first 8 bytes of a region as a 64-bit cell. -/
theorem sat_cell {m : Memory} {a : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion a 8 ∗ F) :
    ∃ v : BitVec 64, m ⊨ (a ↦₆₄ v) ∗ F := by
  obtain ⟨bs, hl, h⟩ := sat_region_bytes (by omega) hs
  have : ∃ v : BitVec 64, unpack64 v = bs := by
    match bs, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨v, rfl⟩ := this
  exact ⟨v, by rw [pointsTo64_eq_bytes]; exact h⟩

theorem sat_cell_region {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m ⊨ memRegion a 8 ∗ F := by
  rw [pointsTo64_eq_bytes] at hs
  exact sat_bytes_region 8 rfl hs

/-- Two 8-byte cells at `a` and `a + 8`. -/
theorem sat_cells2 {m : Memory} {a : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion a 16 ∗ F) :
    ∃ v0 v1 : BitVec 64, m ⊨ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F := by
  have h := sat_split (n := 8) (k := 8) (by omega) hs
  obtain ⟨v0, h⟩ := sat_cell h
  have h' : m ⊨ memRegion (a + 8#64) 8 ∗ ((a ↦₆₄ v0) ∗ F) := Satisfies.of_eq h (by
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl]; ac_rfl)
  obtain ⟨v1, h'⟩ := sat_cell h'
  exact ⟨v0, v1, Satisfies.of_eq h' (by ac_rfl)⟩

theorem sat_cells2_region {m : Memory} {a v0 v1 : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F) : m ⊨ memRegion a 16 ∗ F := by
  have h1 := sat_cell_region hs
  have h2 : m ⊨ ((a + 8#64) ↦₆₄ v1) ∗ (memRegion a 8 ∗ F) := Satisfies.of_eq h1 (by ac_rfl)
  have h3 := sat_cell_region h2
  exact sat_merge (n := 8) (k := 8) rfl (by omega) (by omega) (Satisfies.of_eq h3 (by ac_rfl))

/-! ## `ldr w` / `str w` against `:lo12:` -/

section reloc
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}

/-- The relocated word of a site that is no relaxed pair and no relaxed GOT access. -/
theorem fetch_plain_reloc (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26)
    (hnr : T.relaxableAt off = false) (hnp : (decide (4 ≤ off) && T.relaxableAt (off - 4)) = false)
    (hg : (r.kind.isGotOrTlsIe && (T.gotPairAt off || T.tlsieRelaxableAt off ||
      (decide (4 ≤ off) && T.gotPairAt (off - 4)))) = false) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
        decode (patchRelocWord r.kind (T.wordAt off) (pl.base + BitVec.ofNat 64 off) (T.target pl r)) ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r h1 h2
  have hnu : T.undefWeakBranch pl r = false := undefWeakBranch_nonbranch pl r (by
    revert h1 h2; cases r.kind <;> simp)
  have x1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [hnr]; rfl
  have x2 : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    unfold CodeBlock.relaxedAt; rw [← Bool.and_assoc, hnp]; rfl
  have x3 : (r.kind.isGotOrTlsIe && decide (4 ≤ off) &&
      (T.gotPairAt (off - 4) && pl.relax (off - 4))) = false := by
    revert hg
    cases r.kind.isGotOrTlsIe <;> cases decide (4 ≤ off) <;> cases T.gotPairAt (off - 4) <;> simp
  have x4 : (r.kind.isGotOrTlsIe && (T.gotPairAt off || T.tlsieRelaxableAt off ||
      (decide (4 ≤ off) && T.gotPairAt (off - 4))) && pl.relax off) = false := by
    rw [hg]; rfl
  have hpw : T.patchedWord pl off =
      patchRelocWord r.kind (T.wordAt off) (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [x1, x2, x3, x4, hnu, ht, Bool.false_eq_true, if_false]
  rw [ht] at hr
  exact ⟨by rw [fetch_word hP hCL hal hlen, hpw], hr⟩

end reloc

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Calls to hooks that may end the process for lack of memory -/

/-- As `hook_entry`, for a hook whose contract allows ending the process (`hother` says the caller's
goal accepts that). -/
theorem hook_entry_gen {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.ρ e)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu (P pl ex) sf Q)
    (hother : ∀ sf : State, SubroutineOutcome spec x F (mkS sb tgt r sp ps m v) sf →
      sf.status ≠ .Running → Q sf) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨f, hf, hok⟩ := hs
  obtain ⟨hkf, hsym, hout⟩ := hok x F (mkS sb tgt r sp ps m v) hrun hpre
    (by simpa [State.spAligned] using hal)
  have hat : (P pl ex).externAt? (mkS sb tgt r sp ps m v).pc = some f := by
    rw [mkS_pc, htgt, hook_extern hL e he, hf]
  have hst1 : Steps (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    Steps.step (Step.externHook (by simpa using hrun) hat hkf hsym) (Steps.refl _)
  have hst : V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    V2.Steps.step (V2.Step.externHook (by simpa using hrun) hat hkf hsym) (V2.Steps.refl _)
  refine Reach.steps hst ?_
  have hcl := codeLoaded_steps hst1 hCL
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨hs', ho⟩ | ⟨code, hs', ho⟩ | ⟨hs', ho⟩
  · have hn : SubroutineOutcome ({ pre := spec.pre, post := spec.post } : Spec α) x F
        (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
      Or.inl ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcs⟩, hpost⟩
    obtain ⟨h1, h2⟩ := ret_of_outcome (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hn hcl
    exact hcont _ h1 h2
  all_goals
    refine Reach.done (hother _ ?_ (by rw [hs']; simp))
  · exact Or.inr (Or.inl ⟨hs', ho⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨code, hs', ho⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs', ho⟩))

end AeadNoLeaksMf2

end
end

section
section
/-! # Log arithmetic and block facts for `OPENSSL_malloc` and `OPENSSL_free`

The trace round trip of one allocator event, the net-log relation for the three shapes of call
(nothing, one free, one malloc), and the facts that the library's blocks are distinct from each other
and from a block owned beside them. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

/-! ## Sizes of block lists -/

/-- Merge two live-maps, the first taking precedence. -/
def merge (f R : BitVec 64 → Option Nat) (q : BitVec 64) : Option Nat :=
  match f q with
  | some n => some n
  | none => R q

theorem sizeAt_append (A R : Blocks) : (A ++ R).sizeAt = merge A.sizeAt R.sizeAt := by
  funext q
  simp only [Blocks.sizeAt, merge, List.find?_append]
  cases h : A.find? (fun b => b.1 = q) <;> simp

theorem sizeAt_ne_none_iff (l : Blocks) (q : BitVec 64) :
    l.sizeAt q ≠ none ↔ q ∈ l.map Prod.fst := by
  unfold Blocks.sizeAt
  constructor
  · intro h
    cases hf : l.find? (fun b => b.1 = q) with
    | none => simp [hf] at h
    | some b =>
      have := List.find?_some hf
      have hm := List.mem_of_find?_eq_some hf
      simp at this
      exact List.mem_map.2 ⟨b, hm, this⟩
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    have : (l.find? (fun x => x.1 = b.1)).isSome := by
      rw [List.find?_isSome]; exact ⟨b, hb, by simp⟩
    cases hf : l.find? (fun x => x.1 = b.1) with
    | none => simp [hf] at this
    | some _ => simp

theorem sizeAt_single (q : BitVec 64) (k : Nat) (x : BitVec 64) :
    Blocks.sizeAt [(q, k)] x = if x = q then some k else none := by
  by_cases h : x = q <;> simp [Blocks.sizeAt, h, eq_comm]

/-- Appending one block at a fresh address. -/
theorem sizeAt_snoc (B : Blocks) (q : BitVec 64) (k : Nat) (hq : B.sizeAt q = none) :
    (B ++ [(q, k)]).sizeAt = fun x => if x = q then some k else B.sizeAt x := by
  rw [sizeAt_append]
  funext x
  simp only [merge, sizeAt_single]
  by_cases h : x = q
  · subst h; simp [hq]
  · cases hb : B.sizeAt x <;> simp [h]

theorem nodup_snoc (B : Blocks) (q : BitVec 64) (k : Nat) (hnd : (B.map Prod.fst).Nodup)
    (hq : B.sizeAt q = none) : ((B ++ [(q, k)]).map Prod.fst).Nodup := by
  have : q ∉ B.map Prod.fst := fun h => (sizeAt_ne_none_iff B q).2 h hq
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, by simp, ?_⟩
  intro a ha b hb
  simp at hb
  subst hb
  intro h; subst h; exact this ha

/-! ## The trace round trip -/

theorem le64_length (v : BitVec 64) : (le64 v).length = 8 := by simp [le64]

theorem ofLe64_le64 (v : BitVec 64) : ofLe64 (le64 v) = v := by
  have hr : List.range 8 = [0,1,2,3,4,5,6,7] := by simp [List.range, List.range.loop]
  unfold ofLe64 le64
  rw [hr]
  simp only [List.map_cons, List.map_nil]
  rw [List.take_of_length_le (by simp)]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons]
  rw [List.foldl_nil]
  have := v.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem ofLe64_append (v : BitVec 64) (r : List (BitVec 8)) : ofLe64 (le64 v ++ r) = v := by
  unfold ofLe64
  rw [List.take_append_of_le_length (by simp [le64_length])]
  have := ofLe64_le64 v
  unfold ofLe64 at this
  rw [List.take_of_length_le (by simp [le64_length])] at this ⊢
  exact this

theorem ofTrace_toTrace (e : AllocEv) (h : ∀ p n, e = AllocEv.malloc p n → n < 2 ^ 64) :
    AllocEv.ofTrace e.toTrace = some e := by
  cases e with
  | malloc p n =>
    have hn := h p n rfl
    simp only [AllocEv.toTrace, AllocEv.ofTrace]
    have hl : (le64 p ++ le64 (BitVec.ofNat 64 n)).length = 16 := by simp [le64_length]
    rw [if_pos ⟨trivial, hl⟩, ofLe64_append]
    have : (le64 p ++ le64 (BitVec.ofNat 64 n)).drop 8 = le64 (BitVec.ofNat 64 n) := by
      rw [List.drop_append_of_le_length (by simp [le64_length])] <;> simp [le64_length]
    rw [this, ofLe64_le64]
    simp [BitVec.toNat_ofNat]
    omega
  | free p bs =>
    simp only [AllocEv.toTrace, AllocEv.ofTrace]
    have hne : ¬ (freeTag = mallocTag ∧ (le64 p ++ bs).length = 16) := by
      intro h; exact absurd h.1 (by decide)
    rw [if_neg hne, if_pos ⟨trivial, by simp [le64_length]⟩, ofLe64_append]
    simp [le64_length]

/-- The log after one more event. -/
theorem allocLog_snoc (tr : List Arm64.TraceEvent) (e : AllocEv)
    (h : ∀ p n, e = AllocEv.malloc p n → n < 2 ^ 64) :
    allocLog (tr ++ [e.toTrace]) = allocLog tr ++ [e] := by
  unfold allocLog
  rw [List.filterMap_append]
  simp [ofTrace_toTrace e h]

/-! ## The net log of a call -/

/-- No event: the blocks are the same. -/
theorem logsNet_nil {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup)
    (h : sf.trace = s0.trace) : LogsNet s0 sf B B := by
  refine ⟨[], by simp [h], by simp, ?_, hnd, hnd, ?_⟩
  · intro i p n hi; simp at hi
  · simp [Replays]

/-- One `free` of a block of `k` bytes at `q`, the library's blocks `B` not including `q`. -/
theorem logsNet_free {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup) (q : BitVec 64)
    (bs : List (BitVec 8)) (hq : B.sizeAt q = none)
    (h : sf.trace = s0.trace ++ [(AllocEv.free q bs).toTrace]) :
    LogsNet s0 sf (B ++ [(q, bs.length)]) B := by
  refine ⟨[.free q bs], by simpa using h, by simp, ?_, nodup_snoc B q _ hnd hq, hnd, ?_⟩
  · intro i p n hi
    cases i <;> simp at hi
  · simp only [Replays]
    rw [sizeAt_snoc B q _ hq]
    refine ⟨by simp, ?_⟩
    funext x
    by_cases hx : x = q
    · subst hx; simp [hq]
    · simp [hx]

/-- One `malloc` of `k < 2^64` bytes at `q`, fresh in the log and not a block of `B`. -/
theorem logsNet_malloc {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup) (q : BitVec 64)
    (k : Nat) (hk : k < 2 ^ 64) (hq : B.sizeAt q = none)
    (hf : liveAfter (allocLog s0.trace) q = none)
    (h : sf.trace = s0.trace ++ [(AllocEv.malloc q k).toTrace]) :
    LogsNet s0 sf B (B ++ [(q, k)]) := by
  refine ⟨[.malloc q k], by simpa using h, ?_, ?_, hnd, nodup_snoc B q _ hnd hq, ?_⟩
  · intro p n hm
    simp at hm
    exact hm.2 ▸ hk
  · intro i p n hi
    cases i with
    | zero => simp at hi; simpa [hi.1] using hf
    | succ i => simp at hi
  · simp only [Replays]
    rw [sizeAt_snoc B q _ hq]
    exact ⟨hq, rfl⟩

/-! ## Owned bytes are at distinct addresses -/

theorem ne_of_sep_bytes {m : Memory} {a q : BitVec 64} {b c : BitVec 8} {bs cs : List (BitVec 8)}
    {F : SepProp} (h : m ⊨ (a ↦ₛ (b :: bs)) ∗ (q ↦ₛ (c :: cs)) ∗ F) : a ≠ q := by
  rw [pointsToBytes_cons, pointsToBytes_cons] at h
  obtain ⟨hh, hholds, _⟩ := h
  obtain ⟨h1, h2, hd, rfl, hP, hQ⟩ := SepProp.holds_sepConj_iff.1 hholds
  obtain ⟨h11, h12, hd1, rfl, hP1, hP2⟩ := SepProp.holds_sepConj_iff.1 hP
  obtain ⟨hq1, hq2, hdq, rfl, hQa, hQb⟩ := SepProp.holds_sepConj_iff.1 hQ
  obtain ⟨h21, h22, hd2, rfl, hQ1, hQ2⟩ := SepProp.holds_sepConj_iff.1 hQa
  rw [holds_pointsTo8_iff] at hP1 hQ1
  subst hP1; subst hQ1
  rw [Heap.disjoint_union_left hd1] at hd
  obtain ⟨hdl, _⟩ := hd
  rw [Heap.disjoint_union_right hdq] at hdl
  rw [Heap.disjoint_union_right hd2] at hdl
  exact (Heap.disjoint_singleton_iff _ _ _ _).1 hdl.1.1

end AeadNoLeaksMf2

end
end

section
section
/-! Writing a doubleword inside a block held under `UserSpace.within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2.W

open Arm64 ChachaPolyBoringssl AeadNoLeaksFw ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem heapOk_empty : UserSpace.HeapOk Heap.empty := by
  intro a h
  rcases h with h | h <;> simp [Heap.empty] at h

theorem heapOk_union {h₁ h₂ : Heap} :
    UserSpace.HeapOk (h₁.union h₂) ↔ UserSpace.HeapOk h₁ ∧ UserSpace.HeapOk h₂ := by
  unfold UserSpace.HeapOk
  constructor
  · intro h
    refine ⟨fun a ha => h a ?_, fun a ha => h a ?_⟩
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
  · rintro ⟨h1, h2⟩ a ha
    rcases ha with ha | ha
    · simp only [Heap.union] at ha
      rcases e : h₁.phys a with _ | b
      · rw [e] at ha; exact h2 a (Or.inl ha)
      · exact h1 a (Or.inl (by simp [e]))
    · simp only [Heap.union, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact h1 a (Or.inr ha)
      · exact h2 a (Or.inr ha)

theorem within_split (P Q : SepProp) :
    UserSpace.within (P ∗ Q) ⊢ UserSpace.within P ∗ UserSpace.within Q := by
  intro h ⟨hh, hok⟩
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨o1, o2⟩ := heapOk_union.mp hok
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩

theorem within_merge (P Q : SepProp) :
    UserSpace.within P ∗ UserSpace.within Q ⊢ UserSpace.within (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, hp, hq⟩, heapOk_union.mpr ⟨o1, o2⟩⟩

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1

def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact heapOk_empty

theorem Range_add_ofNat {a : BitVec 64} {n o k : Nat} (h : UserSpace.Range a n) (hk : o + k ≤ n) :
    UserSpace.Range (a + BitVec.ofNat 64 o) k := by
  unfold UserSpace.Range at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := a.isLt
  have : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Addr_of_range {a : BitVec 64} {n : Nat} (h : UserSpace.Range a n) (hn : 0 < n) :
    UserSpace.Addr a := by
  unfold UserSpace.Range at h; unfold UserSpace.Addr; omega

theorem heapOk_singleton (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singleton a b) := by
  intro x hx
  simp only [Heap.singleton] at hx
  by_cases e : x = a
  · rw [e]; exact h
  · simp [e] at hx

theorem Bnd_bytes : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytes
    refine Bnd_sep ?_ (Bnd_bytes bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singleton a b := hx
      rw [this]
      exact heapOk_singleton _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem bytes_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ₛ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytes at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singleton a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singleton]
    · have := bytes_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp

theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

end AeadNoLeaksMf2.W

end
end

section
section
/-! # The library's blocks are distinct from each other and from any block owned beside them -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

theorem ne_of_sep {m : Memory} {a q : BitVec 64} {bs cs : List (BitVec 8)} {F : SepProp}
    (hb : bs ≠ []) (hc : cs ≠ []) (h : m ⊨ (a ↦ₛ bs) ∗ (q ↦ₛ cs) ∗ F) : a ≠ q := by
  cases bs with
  | nil => exact absurd rfl hb
  | cons b bs =>
    cases cs with
    | nil => exact absurd rfl hc
    | cons c cs => exact ne_of_sep_bytes h

/-- The cells and the token of an allocator block. -/
theorem sat_blockWith_cells {m : Memory} {A : Libc.AllocLog.Allocator} {p : BitVec 64}
    {bs : List (BitVec 8)} {F : SepProp} (h : m ⊨ Libc.AllocLog.blockWith A p bs ∗ F) :
    m ⊨ (p ↦ₛ bs) ∗ A.live p bs.length ∗ F := by
  unfold Libc.AllocLog.blockWith at h
  rw [sepConj_assoc, sat_pure_sep] at h
  have h1 := sat_sep_mono h.2 (W.within_elim _)
  exact Satisfies.of_eq h1 (by ac_rfl)

theorem sat_errState_cells {m : Memory} {A : Libc.AllocLog.Allocator} {e : BitVec 64} {F : SepProp}
    (h : m ⊨ errState A e ∗ F) :
    ∃ bs : List (BitVec 8), bs ≠ [] ∧ m ⊨ (e ↦ₛ bs) ∗ A.live e bs.length ∗ F := by
  unfold errState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨bs, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  obtain ⟨⟨q, hq⟩, h⟩ := h
  refine ⟨bs, ?_, sat_blockWith_cells h⟩
  intro hn; have := hq.1; rw [hn] at this; simp at this

/-- The blocks of `tlRest`, apart from the rest. -/
def tlRestOther (env : LibEnv) (o : TlBlocks) (made : Bool) : SepProp :=
  (∃∗ d : BitVec 64, ⌜(d = 0#64 ∨ d = addr env.pl errFreeSym) ∧ (o.hasState = true → d = addr env.pl errFreeSym)⌝ ∗
      (env.pl.ρ destructorsSym ↦ₛ (leN 8 d.toNat ++ zeros 32))) ∗
  (∃∗ z : Bool, if z then env.pl.ρ lockSym ↦ₛ zeros 40 else env.T.mutexUnlocked (env.pl.ρ lockSym)) ∗
    ⌜made = true⌝ ∗ env.T.onceDone (env.pl.ρ onceSym)

theorem repC_array (env : LibEnv) (a : BitVec 64) (made : Bool) :
    repC env (.array a) made =
      Libc.AllocLog.blockWith env.A a (zeros arraySize) ∗ tlRestOther env (.array a) made := by
  unfold repC tlRest tlRestOther
  simp only
  ac_rfl

theorem repC_both (env : LibEnv) (a e : BitVec 64) (made : Bool) :
    repC env (.both a e) made =
      (Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗ errState env.A e) ∗
        tlRestOther env (.both a e) made := by
  unfold repC tlRest tlRestOther
  simp only
  ac_rfl

/-- The two blocks of an array and an error state are at different addresses. -/
theorem repC_both_ne {m : Memory} {env : LibEnv} {a e : BitVec 64} {made : Bool} {F : SepProp}
    (h : m ⊨ repC env (.both a e) made ∗ F) : a ≠ e := by
  rw [repC_both] at h
  have h1 : m ⊨ Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗
      (errState env.A e ∗ (tlRestOther env (.both a e) made ∗ F)) := Satisfies.of_eq h (by ac_rfl)
  have hb := sat_blockWith_cells h1
  have h2 : m ⊨ errState env.A e ∗ ((a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗
      env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗ tlRestOther env (.both a e) made ∗ F) :=
    Satisfies.of_eq hb (by ac_rfl)
  obtain ⟨bs, hbs, h3⟩ := sat_errState_cells h2
  have h4 : m ⊨ (a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗ (e ↦ₛ bs) ∗
      (env.A.live e bs.length ∗ env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗
        tlRestOther env (.both a e) made ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
  exact ne_of_sep (List.append_ne_nil_of_right_ne_nil _ (by simp [zeros])) hbs h4

/-- The distinctness of the library's blocks. -/
theorem repC_nodup {m : Memory} {env : LibEnv} {o : TlBlocks} {made : Bool} {F : SepProp}
    (h : m ⊨ repC env o made ∗ F) : (o.blocks.map Prod.fst).Nodup := by
  cases o with
  | none => simp [TlBlocks.blocks]
  | array a => simp [TlBlocks.blocks]
  | both a e => simp [TlBlocks.blocks, repC_both_ne h]

/-- A block owned beside the library's blocks is not one of them. -/
theorem repC_sizeAt_none {m : Memory} {env : LibEnv} {o : TlBlocks} {made : Bool} {F : SepProp}
    {q : BitVec 64} {cs : List (BitVec 8)} (hc : cs ≠ [])
    (h : m ⊨ repC env o made ∗ (q ↦ₛ cs) ∗ F) : o.blocks.sizeAt q = none := by
  cases o with
  | none => rfl
  | array a =>
    rw [repC_array] at h
    have h1 : m ⊨ Libc.AllocLog.blockWith env.A a (zeros arraySize) ∗ ((q ↦ₛ cs) ∗
        (tlRestOther env (.array a) made ∗ F)) := Satisfies.of_eq h (by ac_rfl)
    have hb := sat_blockWith_cells h1
    have h2 : m ⊨ (a ↦ₛ zeros arraySize) ∗ (q ↦ₛ cs) ∗ (env.A.live a (zeros arraySize).length ∗
        tlRestOther env (.array a) made ∗ F) := Satisfies.of_eq hb (by ac_rfl)
    have hne := ne_of_sep (by simp [zeros, arraySize]) hc h2
    simp [TlBlocks.blocks, Blocks.sizeAt, hne]
  | both a e =>
    have hne := repC_both_ne (F := (q ↦ₛ cs) ∗ F) h
    rw [repC_both] at h
    have h1 : m ⊨ Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗
        (errState env.A e ∗ ((q ↦ₛ cs) ∗ (tlRestOther env (.both a e) made ∗ F))) :=
      Satisfies.of_eq h (by ac_rfl)
    have hb := sat_blockWith_cells h1
    have h2 : m ⊨ errState env.A e ∗ ((a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗ (q ↦ₛ cs) ∗
        (env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗ tlRestOther env (.both a e) made ∗ F)) :=
      Satisfies.of_eq hb (by ac_rfl)
    obtain ⟨bs, hbs, h3⟩ := sat_errState_cells h2
    have h4 : m ⊨ (a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗ (q ↦ₛ cs) ∗ ((e ↦ₛ bs) ∗
        env.A.live e bs.length ∗ env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗
        tlRestOther env (.both a e) made ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
    have h5 : m ⊨ (e ↦ₛ bs) ∗ (q ↦ₛ cs) ∗ ((a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗
        env.A.live e bs.length ∗ env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗
        tlRestOther env (.both a e) made ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
    have n1 := ne_of_sep (List.append_ne_nil_of_right_ne_nil _ (by simp [zeros])) hc h4
    have n2 := ne_of_sep hbs hc h5
    simp [TlBlocks.blocks, Blocks.sizeAt, n1, n2]

end AeadNoLeaksMf2

end
end

section
section
/-! # The library's blocks are distinct from each other and from any block owned beside them -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

/-- The library state, opened. -/
theorem libState_elim {m : Memory} {env : LibEnv} {o : TlBlocks} {L : List AllocEv} {F : SepProp}
    (h : m ⊨ libState repC env o L ∗ F) :
    ∃ made : Bool, m ⊨ repC env o made ∗ tsdView env o made ∗ env.A.pool L ∗
      Libc.errnoAny env.ea ∗ F := by
  unfold libState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨made, h⟩ := h
  exact ⟨made, Satisfies.of_eq h (by ac_rfl)⟩

theorem libState_intro {m : Memory} {env : LibEnv} {o : TlBlocks} {L : List AllocEv} {F : SepProp}
    {made : Bool} (h : m ⊨ repC env o made ∗ tsdView env o made ∗ env.A.pool L ∗
      Libc.errnoAny env.ea ∗ F) : m ⊨ libState repC env o L ∗ F := by
  unfold libState
  rw [sepExists_sepConj, sat_sepExists]
  exact ⟨made, Satisfies.of_eq h (by ac_rfl)⟩

/-- The postcondition of a call that keeps the library's blocks. -/
theorem libAfter_keep_intro {m : Memory} {env : LibEnv} {o : TlBlocks} {lost gained : Blocks}
    {s0 sf : State} {made : Bool} {F : SepProp}
    (hl : LogsNet s0 sf (o.blocks ++ lost) (o.blocks ++ gained))
    (h : m ⊨ repC env o made ∗ tsdView env o made ∗ env.A.pool (allocLog sf.trace) ∗
      Libc.errnoAny env.ea ∗ F) : m ⊨ libAfter repC env .keep o lost gained s0 sf ∗ F := by
  unfold libAfter
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨o, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨⟨rfl, hl⟩, libState_intro h⟩

/-- What the library keeps of its state besides the allocator's pool. -/
def LS (env : LibEnv) (o : TlBlocks) (made : Bool) : SepProp :=
  repC env o made ∗ tsdView env o made ∗ Libc.errnoAny env.ea

theorem LS_nodup {m : Memory} {env : LibEnv} {o : TlBlocks} {made : Bool} {F : SepProp}
    (h : m ⊨ LS env o made ∗ F) : (o.blocks.map Prod.fst).Nodup :=
  repC_nodup (F := tsdView env o made ∗ Libc.errnoAny env.ea ∗ F)
    (Satisfies.of_eq h (by unfold LS; ac_rfl))

theorem LS_sizeAt_none {m : Memory} {env : LibEnv} {o : TlBlocks} {made : Bool} {F : SepProp}
    {q : BitVec 64} {cs : List (BitVec 8)} (hc : cs ≠ [])
    (h : m ⊨ LS env o made ∗ (q ↦ₛ cs) ∗ F) : o.blocks.sizeAt q = none :=
  repC_sizeAt_none hc (F := tsdView env o made ∗ Libc.errnoAny env.ea ∗ F)
    (Satisfies.of_eq h (by unfold LS; ac_rfl))

theorem libState_elim' {m : Memory} {env : LibEnv} {o : TlBlocks} {L : List AllocEv} {F : SepProp}
    (h : m ⊨ libState repC env o L ∗ F) :
    ∃ made : Bool, m ⊨ LS env o made ∗ env.A.pool L ∗ F := by
  obtain ⟨made, h⟩ := libState_elim h
  exact ⟨made, Satisfies.of_eq h (by unfold LS; ac_rfl)⟩

theorem libAfter_keep_intro' {m : Memory} {env : LibEnv} {o : TlBlocks} {lost gained : Blocks}
    {s0 sf : State} {made : Bool} {F : SepProp}
    (hl : LogsNet s0 sf (o.blocks ++ lost) (o.blocks ++ gained))
    (h : m ⊨ LS env o made ∗ env.A.pool (allocLog sf.trace) ∗ F) :
    m ⊨ libAfter repC env .keep o lost gained s0 sf ∗ F :=
  libAfter_keep_intro hl (made := made) (Satisfies.of_eq h (by unfold LS; ac_rfl))

end AeadNoLeaksMf2

end
end

section
section
/-! Instruction rules the shared library lacks, and calls with a maybe-reliable C library. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov32_xzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

theorem ex_mov_xzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd]

end exec

/-! ## A hook that is either the plain contract or the reliable one -/

theorem leN8 (x : BitVec 64) : leN 8 x.toNat = unpack64 x := by
  simp only [leN, unpack64, List.range_succ, List.range_zero, List.nil_append, List.map_append,
    List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

end AeadNoLeaksMf2

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem sl_mem : Slice 9892 [0xa9be7bfd#32, 0xf9000bf3#32, 0x90000008#32, 0xaa0003f3#32, 0xf9400108#32, 0x910003fd#32, 0xb40000c8#32, 0xaa1303e0#32, 0x94000000#32, 0xb4000253#32, 0xb4000120#32, 0x14000010#32, 0xb100267f#32, 0x540000c8#32, 0x91002260#32, 0x94000000#32, 0xb4000060#32, 0xf8008413#32, 0x14000009#32, 0x90000003#32, 0x91000063#32, 0x528001c0#32, 0x2a1f03e1#32, 0x52800822#32, 0x52801c44#32, 0x94000000#32, 0xaa1f03e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32, 0xa9be7bfd#32, 0xf9000bf3#32, 0x910003fd#32, 0xb40000a0#32, 0x90000008#32, 0xf9400108#32, 0xb40000a8#32, 0x94000000#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32, 0xf85f8c08#32, 0xb1002102#32, 0x540000a0#32, 0x2a1f03e1#32, 0xaa0003f3#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0x14000000#32] := by
  unfold Slice; decide +kernel

theorem word_of {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32}
    (hw : W[i]? = some w) (h : off = F + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [h, wordAt_of_slice S i hi, hw']

theorem lk_1 : lookup "free" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_6 : lookup "OPENSSL_memory_alloc" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_7 : lookup "malloc" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_8 : lookup "crypto_mem_cc:.rodata.str1.1+0x0" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_9 : lookup "ERR_put_error" bsslAeadText.symbols = some 5308 := by
  decide +kernel

theorem lk_10 : lookup "memset" bsslAeadText.symbols = none := by
  decide +kernel

theorem bb_5 (off : Nat) : T.b2bNext? ⟨off, .jump26, "free", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .jump26, "free", 0, false⟩ = none)

theorem wk_5 : T.weakRefs.contains "free" = false := by decide +kernel

theorem bb_6 (off : Nat) : T.b2bNext? ⟨off, .call26, "malloc", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "malloc", 0, false⟩ = none)

theorem wk_6 : T.weakRefs.contains "malloc" = false := by decide +kernel

theorem bb_7 (off : Nat) : T.b2bNext? ⟨off, .call26, "ERR_put_error", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "ERR_put_error", 0, false⟩ = none)

theorem wk_7 : T.weakRefs.contains "ERR_put_error" = false := by decide +kernel

theorem bb_8 (off : Nat) : T.b2bNext? ⟨off, .call26, "memset", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "memset", 0, false⟩ = none)

theorem wk_8 : T.weakRefs.contains "memset" = false := by decide +kernel

theorem seg_9892 : (bsslAeadText.relocs.all fun r => decide (r.off < 9892 ∨ 9892 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_9904 : (bsslAeadText.relocs.all fun r => decide (r.off < 9904 ∨ 9904 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_9912 : (bsslAeadText.relocs.all fun r => decide (r.off < 9912 ∨ 9912 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_9928 : (bsslAeadText.relocs.all fun r => decide (r.off < 9928 ∨ 9928 + 24 ≤ r.off)) = true := by
  decide +kernel

theorem seg_9956 : (bsslAeadText.relocs.all fun r => decide (r.off < 9956 ∨ 9956 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_9976 : (bsslAeadText.relocs.all fun r => decide (r.off < 9976 ∨ 9976 + 16 ≤ r.off)) = true := by
  decide +kernel

theorem seg_9996 : (bsslAeadText.relocs.all fun r => decide (r.off < 9996 ∨ 9996 + 32 ≤ r.off)) = true := by
  decide +kernel

theorem seg_10036 : (bsslAeadText.relocs.all fun r => decide (r.off < 10036 ∨ 10036 + 4 ≤ r.off)) = true := by
  decide +kernel

theorem seg_10044 : (bsslAeadText.relocs.all fun r => decide (r.off < 10044 ∨ 10044 + 32 ≤ r.off)) = true := by
  decide +kernel

theorem seg_10080 : (bsslAeadText.relocs.all fun r => decide (r.off < 10080 ∨ 10080 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem c_9892 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9892) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) := by
  exact fetch_slice hP hCL sl_mem 0 9892 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9892 (by decide) (by decide)) (by rfl)

theorem c_9896 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9896) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_mem 1 9896 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9892 (by decide) (by decide)) (by rfl)

theorem c_9900 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9900) =
      some (.adr true (.gpr 0x08#5) (pageOf (pl.ρ "OPENSSL_memory_alloc") - pageOf (pl.base + BitVec.ofNat 64 9900))) := by
  have h : T.relocAt? 9900 = some ⟨9900, .adrGotPage, "OPENSSL_memory_alloc", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨9900, .adrGotPage, "OPENSSL_memory_alloc", 0, false⟩ = (pl.ρ "OPENSSL_memory_alloc") :=
    target_extern rfl rfl lk_6
  have hw : T.wordAt 9900 = 0x90000008#32 := word_of sl_mem 2 9900 (by rfl) (by decide)
  have p := fetch_plain_reloc hP hCL h (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [hw, ht] at p
  obtain ⟨e, hr⟩ := p
  have hr' : AdrpInRange (pl.base + BitVec.ofNat 64 9900) (pl.ρ "OPENSSL_memory_alloc") := by
    have g : T.gotPairAt 9900 = false := by decide +kernel
    simpa only [CodeBlock.relocInRange, g, Bool.false_and, Bool.false_eq_true, if_false] using hr
  rw [e]
  exact (decode_adrp (by decide) hr').trans rfl

theorem c_9904 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9904) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_mem 3 9904 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9904 (by decide) (by decide)) (by rfl)

theorem c_9908 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9908) =
      some (.ldr .W64 .X64 false (.gpr 0x08#5) (.Offset (.gpr 0x08#5) ((pl.ρ "OPENSSL_memory_alloc") &&& 0xfff#64))) := by
  have h : T.relocAt? 9908 = some ⟨9908, .ld64GotLo12Nc, "OPENSSL_memory_alloc", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨9908, .ld64GotLo12Nc, "OPENSSL_memory_alloc", 0, false⟩ = (pl.ρ "OPENSSL_memory_alloc") :=
    target_extern rfl rfl lk_6
  have hw : T.wordAt 9908 = 0xf9400108#32 := word_of sl_mem 4 9908 (by rfl) (by decide)
  have p := fetch_plain_reloc hP hCL h (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [hw, ht] at p
  obtain ⟨e, hr⟩ := p
  have hr' : Lo12Aligned 3 (pl.ρ "OPENSSL_memory_alloc") := by
    have g : (decide (4 ≤ 9908) && T.gotPairAt (9908 - 4)) = false := by decide +kernel
    simpa only [CodeBlock.relocInRange, g, Bool.false_and, Bool.false_eq_true, if_false] using hr
  rw [e]
  exact (decode_ldrLo12 (by decide) _ hr').trans rfl

theorem c_9912 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9912) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by
  exact fetch_slice hP hCL sl_mem 5 9912 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9912 (by decide) (by decide)) (by rfl)

theorem c_9916 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9916) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x08#5) 0x0000000000000018#64) := by
  exact fetch_slice hP hCL sl_mem 6 9916 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9912 (by decide) (by decide)) (by rfl)

theorem c_9940 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9940) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) 0x009#12 false) := by
  exact fetch_slice hP hCL sl_mem 12 9940 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9928 (by decide) (by decide)) (by rfl)

theorem c_9944 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9944) =
      some (Arm64.Instr.bCond (Arm64.CondCode.HI) 0x0000000000000018#64) := by
  exact fetch_slice hP hCL sl_mem 13 9944 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9928 (by decide) (by decide)) (by rfl)

theorem c_9948 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9948) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x13#5) 0x008#12 false) := by
  exact fetch_slice hP hCL sl_mem 14 9948 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9928 (by decide) (by decide)) (by rfl)

theorem c_9952 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9952) =
      some (.bl ((pl.ρ "malloc") - (pl.base + BitVec.ofNat 64 9952))) := by
  have h : T.relocAt? 9952 = some ⟨9952, .call26, "malloc", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨9952, .call26, "malloc", 0, false⟩ = (pl.ρ "malloc") :=
    target_extern rfl rfl lk_7
  have hw : T.wordAt 9952 = 0x94000000#32 := word_of sl_mem 15 9952 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_6 _) (wk_6) hw, ht]

theorem c_9956 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9956) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x000000000000000c#64) := by
  exact fetch_slice hP hCL sl_mem 16 9956 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9956 (by decide) (by decide)) (by rfl)

theorem c_9960 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9960) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000008#64)) := by
  exact fetch_slice hP hCL sl_mem 17 9960 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9956 (by decide) (by decide)) (by rfl)

theorem c_9964 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9964) =
      some (Arm64.Instr.b 0x0000000000000024#64) := by
  exact fetch_slice hP hCL sl_mem 18 9964 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9956 (by decide) (by decide)) (by rfl)

theorem a_9968 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 9976) (upd r 0x03#5 (pl.ρ "crypto_mem_cc:.rodata.str1.1+0x0")) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 9968) r sp ps m v) Q := by
  have h1 : T.relocAt? 9968 = some ⟨9968, .adrpHi21, "crypto_mem_cc:.rodata.str1.1+0x0", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (9968 + 4) = some ⟨9972, .addLo12, "crypto_mem_cc:.rodata.str1.1+0x0", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨9968, .adrpHi21, "crypto_mem_cc:.rodata.str1.1+0x0", 0, false⟩ = (pl.ρ "crypto_mem_cc:.rodata.str1.1+0x0") :=
    target_extern rfl rfl lk_8
  refine adrp_add (n := 0x03#5) (w1 := 0x90000003#32) (w2 := 0x91000063#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem c_9976 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9976) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x000e#16 0) := by
  exact fetch_slice hP hCL sl_mem 21 9976 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9976 (by decide) (by decide)) (by rfl)

theorem c_9980 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9980) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_mem 22 9980 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9976 (by decide) (by decide)) (by rfl)

theorem c_9984 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9984) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x02#5) 0x0041#16 0) := by
  exact fetch_slice hP hCL sl_mem 23 9984 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9976 (by decide) (by decide)) (by rfl)

theorem c_9988 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9988) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x04#5) 0x00e2#16 0) := by
  exact fetch_slice hP hCL sl_mem 24 9988 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9976 (by decide) (by decide)) (by rfl)

theorem c_9992 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9992) =
      some (.bl ((pl.base + BitVec.ofNat 64 5308) - (pl.base + BitVec.ofNat 64 9992))) := by
  have h : T.relocAt? 9992 = some ⟨9992, .call26, "ERR_put_error", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨9992, .call26, "ERR_put_error", 0, false⟩ = (pl.base + BitVec.ofNat 64 5308) :=
    target_symbol (o := 5308) rfl rfl lk_9
  have hw : T.wordAt 9992 = 0x94000000#32 := word_of sl_mem 25 9992 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_7 _) (wk_7) hw, ht]

theorem c_9996 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 9996) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_mem 26 9996 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10000 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10000) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_mem 27 10000 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10004 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10004) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_mem 28 10004 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10008 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10008) =
      some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by
  exact fetch_slice hP hCL sl_mem 29 10008 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10012 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10012) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) := by
  exact fetch_slice hP hCL sl_mem 30 10012 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10016 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10016) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_mem 31 10016 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10020 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10020) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by
  exact fetch_slice hP hCL sl_mem 32 10020 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10024 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10024) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x0000000000000014#64) := by
  exact fetch_slice hP hCL sl_mem 33 10024 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_9996 (by decide) (by decide)) (by rfl)

theorem c_10036 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10036) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x08#5) 0x0000000000000014#64) := by
  exact fetch_slice hP hCL sl_mem 36 10036 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10036 (by decide) (by decide)) (by rfl)

theorem c_10044 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10044) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_mem 38 10044 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10048 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10048) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_mem 39 10048 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10052 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10052) =
      some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by
  exact fetch_slice hP hCL sl_mem 40 10052 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10056 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10056) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.gpr 0x00#5) 0xfffffffffffffff8#64)) := by
  exact fetch_slice hP hCL sl_mem 41 10056 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10060 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10060) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x08#5) 0x008#12 false) := by
  exact fetch_slice hP hCL sl_mem 42 10060 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10064 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10064) =
      some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000014#64) := by
  exact fetch_slice hP hCL sl_mem 43 10064 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10068 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10068) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_mem 44 10068 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10072 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10072) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_mem 45 10072 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10044 (by decide) (by decide)) (by rfl)

theorem c_10076 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10076) =
      some (.bl ((pl.ρ "memset") - (pl.base + BitVec.ofNat 64 10076))) := by
  have h : T.relocAt? 10076 = some ⟨10076, .call26, "memset", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨10076, .call26, "memset", 0, false⟩ = (pl.ρ "memset") :=
    target_extern rfl rfl lk_10
  have hw : T.wordAt 10076 = 0x94000000#32 := word_of sl_mem 46 10076 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_8 _) (wk_8) hw, ht]

theorem c_10080 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10080) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_mem 47 10080 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10080 (by decide) (by decide)) (by rfl)

theorem c_10084 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10084) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_mem 48 10084 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10080 (by decide) (by decide)) (by rfl)

theorem c_10088 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10088) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_mem 49 10088 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_10080 (by decide) (by decide)) (by rfl)

theorem c_10092 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10092) =
      some (.b ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 10092))) := by
  have h : T.relocAt? 10092 = some ⟨10092, .jump26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨10092, .jump26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 10092 = 0x14000000#32 := word_of sl_mem 50 10092 (by rfl) (by decide)
  rw [fetch_b hP hCL h rfl (bb_5 _) (wk_5) hw, ht]

end AeadNoLeaksMf2

end
end

section
section
/-! A `bl` to a hooked external function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- As `bl_hook`, for a hook that returns normally only. -/
theorem bl_hook' {α : Type} (hE : EnvOk cpu env ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : s0.status = .Running)
    (hf : (P env.pl ex).fetchMem m pc = some (.bl (env.pl.ρ e - pc)))
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS s0 (env.pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp → KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (P env.pl ex).CodeLoaded sf.mem →
      (sf.mem ⊨ spec.post x (mkS s0 (env.pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS s0 pc r sp ps m v) Q := by
  refine Reach.mk hrun hf ?_
  rw [ex_bl, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine hook_entry (linkOk hE) he spec x hs hpan hexit hoom rfl F hrun hal hCL hpre
    (fun sf hret hpost => ?_)
  refine hcont sf hret.running (by rw [hret.pc]; simp) hret.sp ?_ hret.vkept hret.code hpost
  intro k k1 k2
  rw [hret.kept k k1 k2, upd_apply, if_neg]
  intro e; subst e; simp at k2

end AeadNoLeaksMf2

end
end

section
section
/-! # `OPENSSL_free` (`crypto/mem.cc`, text offset 10012) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2


open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldr64_pre_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n)
    (off : BitVec 64) (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.PreIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn, htn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_adds_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADDS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (AddWithCarry64 (r n) (imm.zeroExtend 64) false).1) sp
        (AddWithCarry64 (r n) (imm.zeroExtend 64) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hd, hn]

end exec

theorem adds8_fst (x : BitVec 64) : (AddWithCarry64 x 8#64 false).1 = x + 8#64 := by
  simp only [AddWithCarry64]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem adds8_z (x : BitVec 64) :
    (AddWithCarry64 x 8#64 false).2.z = decide (x + 8#64 = 0#64) := by
  have h := adds8_fst x
  show ((AddWithCarry64 x 8#64 false).1 == 0#64) = decide (x + 8#64 = 0#64)
  rw [h, Bool.eq_iff_iff]
  simp

/-- A zero-filled read-only doubleword reads as 0. -/
theorem sat_ro8_zero {m : Memory} {a : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦ᵣ zeros 8) ∗ F) :
    m.canRead a 8 = true ∧ m.read64 a = 0#64 := by
  have b : ∀ i, (h : i < 8) → m.read8 (a + BitVec.ofNat 64 i) = 0#8 ∧
      (m.perm (a + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
    intro i h
    have := sat_bytesRO_read hs i (by simpa [zeros] using h)
    exact ⟨by rw [this.1]; exact List.getElem_replicate .., this.2⟩
  refine ⟨canRead_of (fun i hi => (b i hi).2), ?_⟩
  have h0 := (b 0 (by omega)).1
  have h1 := (b 1 (by omega)).1
  have h2 := (b 2 (by omega)).1
  have h3 := (b 3 (by omega)).1
  have h4 := (b 4 (by omega)).1
  have h5 := (b 5 (by omega)).1
  have h6 := (b 6 (by omega)).1
  have h7 := (b 7 (by omega)).1
  simp only [Memory.read64]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  rfl


variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem free_frame : fr "OPENSSL_free" = 4128 := by decide +kernel

/-- The saved registers of the 32-byte frame at `A`. -/
def Frm32 (A : BitVec 64) (r0 : BitVec 5 → BitVec 64) (c : BitVec 64) : SepProp :=
  (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗
    ((A + 24#64) ↦₆₄ c)

theorem frm32_region {m : Memory} {A c : BitVec 64} {r0 : BitVec 5 → BitVec 64} {F : SepProp}
    (h : m ⊨ Frm32 A r0 c ∗ F) : m ⊨ memRegion A 32 ∗ F := by
  have a : m ⊨ (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (((A + 16#64) ↦₆₄ r0 19#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ F) := Satisfies.of_eq h (by unfold Frm32; ac_rfl)
  have a1 := sat_cells2_region a
  have b : m ⊨ ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c) ∗ (memRegion A 16 ∗ F) := by
    rw [show A + 16#64 + 8#64 = A + 24#64 by bv_omega]
    exact Satisfies.of_eq a1 (by ac_rfl)
  have b1 := sat_cells2_region b
  have c1 : m ⊨ memRegion A 16 ∗ memRegion (A + 16#64) 16 ∗ F := Satisfies.of_eq b1 (by ac_rfl)
  exact sat_merge (n := 16) (k := 16) rfl (by omega) (by omega) c1


/-- The postcondition of a call that keeps the library's blocks, with the stack frame apart. -/
theorem finish_keep {m : Memory} {env : LibEnv} {o : TlBlocks} {lost gained : Blocks} {s0 sf : State}
    {made : Bool} {fr : Nat} {F : SepProp}
    (hl : LogsNet s0 sf (o.blocks ++ lost) (o.blocks ++ gained))
    (h : m ⊨ LS env o made ∗ env.A.pool (allocLog sf.trace) ∗ stackFrame s0 fr ∗ F) :
    m ⊨ (libAfter repC env .keep o lost gained s0 sf ∗ stackFrame s0 fr) ∗ F := by
  have h1 : m ⊨ LS env o made ∗ env.A.pool (allocLog sf.trace) ∗ (stackFrame s0 fr ∗ F) :=
    Satisfies.of_eq h (by ac_rfl)
  have h2 := libAfter_keep_intro' (lost := lost) (gained := gained) hl h1
  exact Satisfies.of_eq h2 (by ac_rfl)

/-- A call that leaves the trace alone. -/
theorem finish_keep0 {m : Memory} {env : LibEnv} {o : TlBlocks} {s0 sf : State}
    {made : Bool} {fr : Nat} {F : SepProp} (hnd : (o.blocks.map Prod.fst).Nodup)
    (htr : sf.trace = s0.trace)
    (h : m ⊨ LS env o made ∗ env.A.pool (allocLog s0.trace) ∗ stackFrame s0 fr ∗ F) :
    m ⊨ (libAfter repC env .keep o [] [] s0 sf ∗ stackFrame s0 fr) ∗ F := by
  refine finish_keep (made := made) ?_ ?_
  · rw [List.append_nil]; exact logsNet_nil o.blocks hnd htr
  · rw [htr]; exact h

/-- The return path at offset 10044 (`p = NULL`): restore and return. -/
theorem free_ret (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o : TlBlocks) (p0 : BitVec 64)
    (n0 : Nat) (made : Bool) (hp0 : p0 = 0#64) (hnd : (o.blocks.map Prod.fst).Nodup)
    (A c : BitVec 64) (hAal : A &&& 15#64 = 0#64) (eA : s0.sp = A + 32#64)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (htr : st.trace = s0.trace)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hK : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → r j = s0.regs.regs j)
    (hV : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (v j).truncate 64 = (s0.vregs.regs j).truncate 64)
    (hm : m ⊨ env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4096#64) 4096 ∗ Frm32 A s0.regs.regs c ∗
      Lent env.pl ∗ LS env o made ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 10044) r A ps m v)
      (Outcome env.pl (opensslFreeSpec 4128 repC cpu env) (o, p0, n0) R s0) := by
  have hP := placeable hE
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0] at hm hK
  have g19 : m ⊨ ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4096#64) 4096 ∗
      Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq hm (by unfold Frm32; ac_rfl)
  have g29 : m ⊨ (A ↦₆₄ r0 29#5) ∗ (((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4096#64) 4096 ∗
      Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq hm (by unfold Frm32; ac_rfl)
  have g30 : m ⊨ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4096#64) 4096 ∗
      Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq hm (by unfold Frm32; ac_rfl)
  refine Reach.mk hrun (c_10044 hP hCL) ?_
  rw [ex_ldr64_sp _ (by decide) _ hAal (sat64_read g19).2.1, (sat64_read g19).1, pc4]
  refine Reach.mk hrun (c_10048 hP hCL) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hAal (sat64_read g29).2.1
    (sat64_read g30).2.1, (sat64_read g29).1, (sat64_read g30).1, pc4]
  rw [show A + 0x20#64 = s0.sp by rw [eA]]
  refine Reach.mk hrun (c_10052 hP hCL) ?_
  rw [ex_ret]
  have f1 : m ⊨ Frm32 A r0 c ∗ (env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4096#64) 4096 ∗
      Lent env.pl ∗ LS env o made ∗ R) := Satisfies.of_eq hm (by ac_rfl)
  have f2 := frm32_region f1
  have f3 : m ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion A 32 ∗ (env.A.pool (allocLog s0.trace) ∗
      Lent env.pl ∗ LS env o made ∗ R) := Satisfies.of_eq f2 (by ac_rfl)
  have f4 := sat_merge (n := 4096) (k := 32) (by bv_omega) (by omega) (by omega) f3
  rw [show A - 4096#64 = s0.sp - 4128#64 by rw [eA]; bv_omega] at f4
  refine Reach.done (outcome_of_done (done_of_mkS hrun ?_ rfl ?_ hV ?_))
  · rw [upd_same, er0]
  · intro j j1 j2
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [upd_ne _ _ n30]
    by_cases n29 : j = 29#5
    · subst n29; rw [upd_same, er0]
    rw [upd_ne _ _ n29]
    by_cases n19 : j = 19#5
    · subst n19; rw [upd_same, er0]
    rw [upd_ne _ _ n19]
    have a1 : j.toNat ≠ 19 := fun h => n19 (BitVec.eq_of_toNat_eq (by simpa using h))
    have a2 : j.toNat ≠ 29 := fun h => n29 (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [hK j (by omega) (by omega), er0]
  · show m ⊨ (libAfter repC env .keep o (if p0 = 0#64 then [] else [(p0 - 8#64, n0 + 8)]) [] s0 _ ∗
      stackFrame s0 4128) ∗ Lent env.pl ∗ R
    rw [if_pos hp0]
    refine finish_keep0 (made := made) hnd htr ?_
    exact Satisfies.of_eq f4 (by ac_rfl)

/-- The epilogue of `OPENSSL_free` from offset 10084: restore, then tail-call `free(q)`. -/
theorem free_epilogue (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o : TlBlocks)
    (p0 : BitVec 64) (n0 : Nat) (made : Bool) (hp0 : p0 ≠ 0#64) (hnd : (o.blocks.map Prod.fst).Nodup)
    (A c : BitVec 64) (hAal : A &&& 15#64 = 0#64) (hal0 : s0.sp &&& 15#64 = 0#64)
    (eA : s0.sp = A + 32#64)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (q : BitVec 64) (bs : List (BitVec 8)) (hqe : q = p0 - 8#64)
    (hbl : bs.length = n0 + 8) (hqn : o.blocks.sizeAt q = none) (hrun : st.status = .Running)
    (htr : st.trace = s0.trace)
    (hCL : (P env.pl ex).CodeLoaded m)
    (h0 : r 0#5 = q)
    (hK : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → r j = s0.regs.regs j)
    (hV : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (v j).truncate 64 = (s0.vregs.regs j).truncate 64)
    (hq0 : q ≠ 0#64)
    (hm : m ⊨ env.A.pool (allocLog s0.trace) ∗ (env.A.live q bs.length ∗ (q ↦ₛ bs)) ∗
      memRegion (A - 4096#64) 4096 ∗ Frm32 A s0.regs.regs c ∗ Lent env.pl ∗ LS env o made ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 10084) r A ps m v)
      (Outcome env.pl (opensslFreeSpec 4128 repC cpu env) (o, p0, n0) R s0) := by
  have hP := placeable hE
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0] at hm hK
  have g19 : m ⊨ ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ env.A.pool (allocLog s0.trace) ∗
      (env.A.live q bs.length ∗ (q ↦ₛ bs)) ∗
      memRegion (A - 4096#64) 4096 ∗ Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq hm (by unfold Frm32; ac_rfl)
  have g29 : m ⊨ (A ↦₆₄ r0 29#5) ∗ (((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ env.A.pool (allocLog s0.trace) ∗
      (env.A.live q bs.length ∗ (q ↦ₛ bs)) ∗
      memRegion (A - 4096#64) 4096 ∗ Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq hm (by unfold Frm32; ac_rfl)
  have g30 : m ⊨ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ env.A.pool (allocLog s0.trace) ∗
      (env.A.live q bs.length ∗ (q ↦ₛ bs)) ∗
      memRegion (A - 4096#64) 4096 ∗ Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq hm (by unfold Frm32; ac_rfl)
  refine Reach.mk hrun (c_10084 hP hCL) ?_
  rw [ex_ldr64_sp _ (by decide) _ hAal (sat64_read g19).2.1, (sat64_read g19).1, pc4]
  refine Reach.mk hrun (c_10088 hP hCL) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hAal (sat64_read g29).2.1
    (sat64_read g30).2.1, (sat64_read g29).1, (sat64_read g30).1, pc4]
  rw [show A + 0x20#64 = s0.sp by rw [eA]]
  refine Reach.mk hrun (c_10092 hP hCL) ?_
  rw [ex_b, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  -- reassemble the frame
  have f1 : m ⊨ Frm32 A r0 c ∗ (env.A.pool (allocLog s0.trace) ∗
      (env.A.live q bs.length ∗ (q ↦ₛ bs)) ∗
      memRegion (A - 4096#64) 4096 ∗ Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have f2 := frm32_region f1
  have f3 : m ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion A 32 ∗ (env.A.pool (allocLog s0.trace) ∗
      (env.A.live q bs.length ∗ (q ↦ₛ bs)) ∗ Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq f2 (by ac_rfl)
  have f4 := sat_merge (n := 4096) (k := 32) (by bv_omega) (by omega) (by omega) f3
  have f5 := sat_split (n := 32) (k := 4096) (by omega) (a := A - 4096#64) f4
  rw [show A - 4096#64 + BitVec.ofNat 64 32 = s0.sp - 4096#64 by rw [eA]; bv_omega] at f5
  have estk0 : stackAt s0.sp externStack = memRegion (s0.sp - 4096#64) 4096 := rfl
  obtain ⟨r', er'⟩ : ∃ r' : BitVec 5 → BitVec 64,
      r' = upd (upd (upd r 19#5 (r0 19#5)) 29#5 (r0 29#5)) 30#5 (r0 30#5) := ⟨_, rfl⟩
  rw [← er']
  refine hook_entry (linkOk hE) extern_free (Libc.AllocLog.freeSpec env.A) (q, bs, st.trace)
    (free_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (memRegion (A - 4096#64) 32 ∗ Lent env.pl ∗ LS env o made ∗ R) hrun hal0 hCL ?_ fun sf hret hpost => ?_
  · show m ⊨ (⌜_⌝ ∗ (env.A.pool (allocLog st.trace) ∗ (if q = 0#64 then emp
        else env.A.live q bs.length ∗ (q ↦ₛ bs))) ∗ stackAt s0.sp externStack) ∗ _
    rw [estk0, sepConj_assoc, sat_pure_sep, if_neg hq0, htr]
    refine ⟨⟨?_, htr⟩, Satisfies.of_eq f5 (by ac_rfl)⟩
    rw [er']; simp (disch := decide) [Reg.x0, upd_ne, h0]
  have hpost0 : sf.mem ⊨ ((if q = 0#64 then ⌜sf.trace = st.trace⌝ ∗ env.A.pool (allocLog st.trace)
      else ⌜sf.trace = st.trace ++ [(AllocEv.free q bs).toTrace]⌝ ∗
        env.A.pool (allocLog st.trace ++ [.free q bs])) ∗ stackAt s0.sp externStack) ∗
      (memRegion (A - 4096#64) 32 ∗ Lent env.pl ∗ LS env o made ∗ R) := hpost
  rw [if_neg hq0, estk0] at hpost0
  have hpost' := hpost0
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost'
  obtain ⟨htr', hpost''⟩ := hpost'
  have hlog : allocLog sf.trace = allocLog st.trace ++ [.free q bs] := by
    rw [htr']; exact allocLog_snoc _ _ (by intro p n h; cases h)
  have p1 : sf.mem ⊨ memRegion (A - 4096#64) 32 ∗ memRegion (s0.sp - 4096#64) 4096 ∗
      (env.A.pool (allocLog sf.trace) ∗ Lent env.pl ∗ LS env o made ∗ R) := by
    rw [hlog]; exact Satisfies.of_eq hpost'' (by ac_rfl)
  have p2 := sat_merge (n := 32) (k := 4096) (by rw [eA]; bv_omega) (by omega) (by omega) p1
  rw [show A - 4096#64 = s0.sp - 4128#64 by rw [eA]; bv_omega] at p2
  refine Reach.congr (mkS_self sf) (Reach.done (outcome_of_done
    (done_of_mkS hret.running ?_ hret.sp ?_ ?_ ?_)))
  · rw [hret.pc, er', upd_same, er0]
  · intro j j1 j2
    show sf.regs.regs j = s0.regs.regs j
    rw [hret.kept j j1 (by omega), er']
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [upd_ne _ _ n30]
    by_cases n29 : j = 29#5
    · subst n29; rw [upd_same, er0]
    rw [upd_ne _ _ n29]
    by_cases n19 : j = 19#5
    · subst n19; rw [upd_same, er0]
    rw [upd_ne _ _ n19]
    have a1 : j.toNat ≠ 19 := fun h => n19 (BitVec.eq_of_toNat_eq (by simpa using h))
    have a2 : j.toNat ≠ 29 := fun h => n29 (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [hK j (by omega) (by omega), er0]
  · intro j j1 j2
    show (sf.vregs.regs j).truncate 64 = _
    rw [hret.vkept j j1 j2]; exact hV j j1 j2
  · show sf.mem ⊨ (libAfter repC env .keep o (if p0 = 0#64 then [] else [(p0 - 8#64, n0 + 8)]) [] s0 _ ∗
      stackFrame s0 4128) ∗ Lent env.pl ∗ R
    rw [if_neg hp0]
    have hl : LogsNet s0 sf (o.blocks ++ [(p0 - 8#64, n0 + 8)]) (o.blocks ++ []) := by
      rw [List.append_nil, ← hqe, ← hbl]
      exact logsNet_free o.blocks hnd q bs hqn (by rw [htr', htr])
    refine finish_keep (made := made) hl ?_
    show sf.mem ⊨ LS env o made ∗ env.A.pool (allocLog sf.trace) ∗ stackFrame s0 4128 ∗
      Lent env.pl ∗ R
    have p3 : sf.mem ⊨ memRegion (s0.sp - 4128#64) 4128 ∗ (env.A.pool (allocLog sf.trace) ∗
        Lent env.pl ∗ LS env o made ∗ R) := p2
    unfold stackFrame
    exact Satisfies.of_eq p3 (by ac_rfl)

/-- Offsets 10056..10080: read the size, zero the block, then `free_epilogue`. -/
theorem free_block (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o : TlBlocks) (made : Bool)
    (hnd : (o.blocks.map Prod.fst).Nodup)
    (A c : BitVec 64) (hAal : A &&& 15#64 = 0#64) (hal0 : s0.sp &&& 15#64 = 0#64)
    (eA : s0.sp = A + 32#64)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (p : BitVec 64) (n : Nat) (hrun : st.status = .Running)
    (htr : st.trace = s0.trace)
    (hCL : (P env.pl ex).CodeLoaded m)
    (h0 : r 0#5 = p)
    (hK : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → r j = s0.regs.regs j)
    (hV : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (v j).truncate 64 = (s0.vregs.regs j).truncate 64)
    (hm : m ⊨ opensslBlock env.A p n ∗ memRegion p n ∗ env.A.pool (allocLog s0.trace) ∗
      memRegion (A - 4096#64) 4096 ∗ Frm32 A s0.regs.regs c ∗ Lent env.pl ∗ LS env o made ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 10056) r A ps m v)
      (Outcome env.pl (opensslFreeSpec 4128 repC cpu env) (o, p, n) R s0) := by
  have hP := placeable hE
  unfold opensslBlock at hm
  rw [sepConj_assoc, sat_pure_sep] at hm
  obtain ⟨hpure, hm⟩ := hm
  obtain ⟨q, eq⟩ : ∃ q, q = p - 8#64 := ⟨_, rfl⟩
  rw [← eq] at hm hpure
  have epq : p = q + 8#64 := by rw [eq]; bv_omega
  have eoff : p + 0xfffffffffffffff8#64 = q := by rw [eq]; bv_omega
  have hm1 : m ⊨ env.A.live q (n + 8) ∗ ((q ↦ₛ leN 8 n) ∗ (memRegion p n ∗
      env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4096#64) 4096 ∗ Frm32 A s0.regs.regs c ∗
      Lent env.pl ∗ LS env o made ∗ R)) := by
    have := sat_sep_mono hm (W.within_elim _)
    exact Satisfies.of_eq this (by rw [sepConj_assoc])
  have hnw := sat_sep_mono hm1 (env.A.noWrap q (n + 8))
  rw [sepConj_assoc, sat_pure_sep] at hnw
  obtain ⟨hnw, _⟩ := hnw
  have hn64 : n < 2 ^ 64 := by omega
  have eln : leN 8 n = unpack64 (BitVec.ofNat 64 n) := by
    rw [← leN8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hlne : leN 8 n ≠ [] := by
    rw [eln]; intro h; have := congrArg List.length h; simp at this
  have hqn : o.blocks.sizeAt q = none := by
    refine LS_sizeAt_none (m := m) (env := env) (made := made) hlne (F := env.A.live q (n + 8) ∗ memRegion p n ∗
      env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4096#64) 4096 ∗ Frm32 A s0.regs.regs c ∗
      Lent env.pl ∗ R) ?_
    exact Satisfies.of_eq hm1 (by ac_rfl)
  have hq0 : q ≠ 0#64 := by
    intro h; apply hpure.1; rw [epq, h]; rfl
  have hp0 : p ≠ 0#64 := by
    intro h; have h2 := hpure.2; rw [eq, h] at h2; revert h2; decide
  have hc : m ⊨ (q ↦₆₄ BitVec.ofNat 64 n) ∗ (env.A.live q (n + 8) ∗ memRegion p n ∗
      env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4096#64) 4096 ∗ Frm32 A s0.regs.regs c ∗
      Lent env.pl ∗ LS env o made ∗ R) := by
    rw [pointsTo64_eq_bytes, ← eln]
    exact Satisfies.of_eq hm1 (by ac_rfl)
  refine Reach.mk hrun (c_10056 hP hCL) ?_
  rw [ex_ldr64_pre_gpr _ _ (by decide) (by decide) (by decide) _
    (by rw [h0, eoff]; exact (sat64_read hc).2.1), h0, eoff, (sat64_read hc).1, pc4]
  refine Reach.mk hrun (c_10060 hP hCL) ?_
  rw [ex_adds_imm _ _ (by decide) (by decide), upd_same, pc4,
    show (0x008#12 : BitVec 12).zeroExtend 64 = 8#64 from rfl]
  refine Reach.mk hrun (c_10064 hP hCL) ?_
  rw [ex_bcond]
  have hz : ConditionHolds .EQ (AddWithCarry64 (BitVec.ofNat 64 n) 8#64 false).2 =
      (AddWithCarry64 (BitVec.ofNat 64 n) 8#64 false).2.z := by
    simp [ConditionHolds]
  rw [hz, adds8_z]
  have hx2 : (BitVec.ofNat 64 n + 8#64).toNat = (n + 8) % 2 ^ 64 := by
    simp [BitVec.toNat_add]
  have hlt : n + 8 < 2 ^ 64 := by
    have hq1 : 16 ≤ q.toNat := by
      have h1 : q.toNat % 16 = 0 := hpure.2
      have h2 : q.toNat ≠ 0 := fun h => hq0 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    omega
  have hzero : ¬ BitVec.ofNat 64 n + 8#64 = 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [hx2, Nat.mod_eq_of_lt hlt] at this
    simp at this
  rw [if_neg (by simpa using hzero), pc4]
  refine Reach.mk hrun (c_10068 hP hCL) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  refine Reach.mk hrun (c_10072 hP hCL) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- the whole block as one region
  have f1 : m ⊨ memRegion q 8 ∗ memRegion p n ∗ (env.A.live q (n + 8) ∗ env.A.pool (allocLog s0.trace) ∗
      memRegion (A - 4096#64) 4096 ∗ Frm32 A s0.regs.regs c ∗ Lent env.pl ∗ LS env o made ∗ R) := by
    rw [pointsTo64_eq_bytes] at hc
    have := sat_bytes_region 8 (by simp) hc
    exact Satisfies.of_eq this (by ac_rfl)
  have f2 := sat_merge (n := 8) (k := n) epq (by omega) hn64 f1
  rw [show 8 + n = n + 8 by omega] at f2
  have hpre : m ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion q (n + 8) ∗ (env.A.live q (n + 8) ∗
      env.A.pool (allocLog s0.trace) ∗ Frm32 A s0.regs.regs c ∗ Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq f2 (by ac_rfl)
  have estk : stackAt A externStack = memRegion (A - 4096#64) 4096 := rfl
  refine bl_hook' hE extern_memset VerifiedLibraries.Musl.cryptoMemsetSpec.keepsTrace
    (q, 0#8, n + 8) (memset_hook (hooksOk hE))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (env.A.live q (n + 8) ∗ env.A.pool (allocLog s0.trace) ∗ Frm32 A s0.regs.regs c ∗ Lent env.pl ∗
      LS env o made ∗ R)
    hrun (c_10076 hP hCL) hAal hCL ?_ fun sf r1 r2 r3 r4 r5 r6 hq => ?_
  · show m ⊨ (⌜_⌝ ∗ memRegion q (n + 8) ∗ stackAt A externStack) ∗ _
    rw [estk, sepConj_assoc, sat_pure_sep]
    refine ⟨?_, Satisfies.of_eq hpre (by ac_rfl)⟩
    refine ⟨?_, ?_, ?_⟩
    · simp (disch := decide) [Reg.x0, mkS_readGpr, upd_apply]
    · simp (disch := decide) [Reg.x1, State.readReg32, mkS_readGpr, upd_apply]
    · have e : ((mkS st (env.pl.ρ "memset") (upd (upd (upd (upd (upd (upd r 0#5 q) 8#5
          (BitVec.ofNat 64 n)) 2#5 (AddWithCarry64 (BitVec.ofNat 64 n) 8#64 false).1) 1#5 0#64)
          19#5 q) 30#5 (env.pl.base + BitVec.ofNat 64 10076 + 4#64)) A
          (AddWithCarry64 (BitVec.ofNat 64 n) 8#64 false).2 m v).readReg64 Reg.x2) =
          (AddWithCarry64 (BitVec.ofNat 64 n) 8#64 false).1 := by
        simp (disch := decide) [Reg.x2, mkS_readGpr, upd_apply]
      rw [adds8_fst] at e
      rw [adds8_fst]
      refine (congrArg BitVec.toNat e).trans ?_
      rw [hx2, Nat.mod_eq_of_lt hlt]
  have hq' : sf.mem ⊨ (⌜sf.trace = st.trace⌝ ∗ ((⌜sf.readReg64 .x0 = q⌝ ∗
      (q ↦ₛ List.replicate (n + 8) 0#8)) ∗ stackAt A externStack)) ∗
      (env.A.live q (n + 8) ∗ env.A.pool (allocLog s0.trace) ∗ Frm32 A s0.regs.regs c ∗ Lent env.pl ∗
        LS env o made ∗ R) := hq
  rw [estk, sepConj_assoc, sat_pure_sep] at hq'
  obtain ⟨htr1, hq'⟩ := hq'
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hq'
  obtain ⟨_, hq'⟩ := hq'
  rw [← mkS_self sf, r2, r3, show env.pl.base + BitVec.ofNat 64 (10076) + 4#64 =
    env.pl.base + BitVec.ofNat 64 10080 from pc4 _ _]
  have h19 : sf.regs.regs 19#5 = q := by
    rw [r4 19#5 (by decide) (by decide)]
    simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk r1 (c_10080 hP r6) ?_
  rw [ex_mov _ _ (by decide) (by decide), h19, pc4]
  refine free_epilogue hE s0 R o p n made hp0 hnd A c hAal hal0 eA sf _ _ sf.mem _ q
    (List.replicate (n + 8) 0#8) eq (by simp) hqn r1 (by rw [htr1, htr]) r6
    (upd_same _ _ _) ?_ ?_ hq0 ?_
  · intro j j1 j2
    have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
    have n1 : j ≠ 1#5 := by intro h; subst h; simp at j1
    have n2 : j ≠ 2#5 := by intro h; subst h; simp at j1
    have n8 : j ≠ 8#5 := by intro h; subst h; simp at j1
    have n19 : j ≠ 19#5 := by intro h; subst h; simp at j1
    rw [upd_ne _ _ n0, r4 j (by omega) (by omega), upd_ne _ _ n19, upd_ne _ _ n1,
      upd_ne _ _ n2, upd_ne _ _ n8, upd_ne _ _ n0]
    exact hK j j1 j2
  · intro j j1 j2; rw [r5 j j1 j2]; exact hV j j1 j2
  · have hlen : (List.replicate (n + 8) 0#8).length = n + 8 := by simp
    rw [hlen]
    exact Satisfies.of_eq hq' (by ac_rfl)

/-- Under `EnvOkV2` the GOT pair of `OPENSSL_free` at 10028 is not relaxed. -/
theorem gotDirect_free {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (h : EnvOkV2 cpu env ex) : gotDirect env.pl 10028 = false := by
  have := h.2 10028 { off := 10028, kind := .adrGotPage, sym := "OPENSSL_memory_free" }
    (by decide +kernel) (by decide +kernel) (undefFree h.1)
  unfold gotDirect
  rw [this.1, show 10028 + 4 = 10032 from rfl, this.2]
  rfl

/-- `codeOkAllV2` from runs reaching any allowed outcome (as `codeOkAll_of'`). -/
theorem codeOkAllV2_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EnvOkV2 cpu env ex → EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOkAllV2 entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨sf, hst, ho⟩ := h cpu env ex x R s0 hE ⟨hE.1, hpc, hrun,
    Satisfies.of_eq hpre (by simp only [withData, Lent, sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩
  exact ⟨sf, hst, ho⟩

theorem internalOkAllV2_of' {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOkAllV2 (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    internalOkAllV2 name spec :=
  ⟨hmem, by rw [show (fun pl => lib.fnAddr pl name) = _ from fnAddr_entry hsym]; exact h⟩

/-- `OPENSSL_free` under `EnvOkV2`: the linker did not relax the GOT access to the weak reference
`OPENSSL_memory_free` (without that the contract is false: see `FALSE.md`). -/
theorem free_dev :
    internalOkAllV2 "OPENSSL_free" (opensslFreeSpec (fr "OPENSSL_free") repC) := by
  refine internalOkAllV2_of' 10012 (by decide +kernel) (by decide +kernel) (codeOkAllV2_of' ?_)
  intro cpu env ex g R s0 hV2 ⟨hE, hpc, hrun, hpre, hal, hCL⟩
  obtain ⟨o, p, n⟩ := g
  have hP := placeable hE
  refine Reach.congr (mkS_self s0) ?_
  rw [hpc, free_frame] at *
  obtain ⟨sp, esp⟩ : ∃ sp, sp = s0.sp := ⟨_, rfl⟩
  rw [← esp] at hal ⊢
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0]
  replace hpre : s0.mem ⊨ (⌜s0.readReg64 .x0 = p⌝ ∗ libState repC env o (allocLog s0.trace) ∗
        (if p = 0#64 then emp else opensslBlock env.A p n ∗ memRegion p n) ∗
        memRegion (sp - 4128#64) 4128) ∗ Lent env.pl ∗ R := by
    rw [esp]; exact hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hx, hpre⟩ := hpre
  have h0 : r0 0#5 = p := by rw [← hx, er0]; simp [Reg.x0, readGpr_eq]
  obtain ⟨B, eB⟩ : ∃ B : SepProp,
      B = (if p = 0#64 then emp else opensslBlock env.A p n ∗ memRegion p n) := ⟨_, rfl⟩
  rw [← eB] at hpre
  have hls : s0.mem ⊨ libState repC env o (allocLog s0.trace) ∗ (B ∗ memRegion (sp - 4128#64) 4128 ∗
      Lent env.pl ∗ R) := Satisfies.of_eq hpre (by ac_rfl)
  obtain ⟨made, hls⟩ := libState_elim' hls
  have hnd : (o.blocks.map Prod.fst).Nodup := LS_nodup hls
  have h1 : s0.mem ⊨ memRegion (sp - 4128#64) (4096 + 32) ∗
      (env.A.pool (allocLog s0.trace) ∗ B ∗ Lent env.pl ∗ LS env o made ∗ R) :=
    Satisfies.of_eq hls (by ac_rfl)
  have h2 := sat_split (n := 4096) (k := 32) (by omega) h1
  obtain ⟨A, eA⟩ : ∃ A, A = sp + 0xffffffffffffffe0#64 := ⟨_, rfl⟩
  have eA1 : sp - 4128#64 + BitVec.ofNat 64 4096 = A := by rw [eA]; bv_omega
  have eA2 : sp - 4128#64 = A - 4096#64 := by rw [eA]; bv_omega
  rw [eA1, eA2] at h2
  have hAal : A &&& 15#64 = 0#64 := by rw [al16_iff] at hal ⊢; bv_omega
  have esA : s0.sp = A + 32#64 := by rw [eA, ← esp]; bv_omega
  have hal0 : s0.sp &&& 15#64 = 0#64 := by rw [← esp]; exact hal
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (memRegion (A - 4096#64) 4096 ∗ env.A.pool (allocLog s0.trace) ∗
      B ∗ Lent env.pl ∗ LS env o made ∗ R) := ⟨_, rfl⟩
  have h3 : s0.mem ⊨ memRegion A (16 + 16) ∗ G := by
    rw [eG]; exact Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_split (n := 16) (k := 16) (by omega) h3
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at h4
  obtain ⟨c0, c1, h5⟩ := sat_cells2 h4
  have h6 : s0.mem ⊨ memRegion (A + 16#64) 16 ∗ ((A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) :=
    Satisfies.of_eq h5 (by ac_rfl)
  obtain ⟨c2, c3, h7⟩ := sat_cells2 h6
  rw [show A + 16#64 + 8#64 = A + 24#64 by bv_omega] at h7
  have s29 : s0.mem ⊨ (A ↦₆₄ c0) ∗ (((A + 8#64) ↦₆₄ c1) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h7 (by ac_rfl)
  have s30 : s0.mem ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ c0) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h7 (by ac_rfl)
  have w29 := sat64_write s29 (r0 29#5)
  have w30a : s0.mem.write64 A (r0 29#5) ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w29 (by ac_rfl)
  have w30 := sat64_write w30a (r0 30#5)
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = (s0.mem.write64 A (r0 29#5)).write64 (A + 8#64) (r0 30#5) :=
    ⟨_, rfl⟩
  rw [← em1] at w30
  have s19 : m1 ⊨ ((A + 16#64) ↦₆₄ c2) ∗ (((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w30 (by ac_rfl)
  have w19 := sat64_write s19 (r0 19#5)
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = m1.write64 (A + 16#64) (r0 19#5) := ⟨_, rfl⟩
  rw [← em2] at w19
  have hm2 : m2 ⊨ env.A.pool (allocLog s0.trace) ∗ B ∗ memRegion (A - 4096#64) 4096 ∗
      Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ LS env o made ∗ R := by
    refine Satisfies.of_eq w19 ?_
    rw [eG, ← er0]; unfold Frm32; ac_rfl
  -- stp x29, x30, [sp, #-32]!
  refine Reach.mkC hrun hCL (c_10012 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal
    (by rw [← eA]; exact (sat64_read s29).2.2) (by rw [← eA]; exact (sat64_read s30).2.2)] at hCL1 ⊢
  rw [mkS_mem] at hCL1
  rw [← eA] at hCL1
  rw [← em1] at hCL1
  rw [← eA, ← em1, pc4]
  -- str x19, [sp, #16]
  refine Reach.mkC hrun hCL1 (c_10016 hP hCL1) fun hCL2 => ?_
  rw [ex_str64_sp _ (by decide) _ hAal (sat64_read s19).2.2] at hCL2 ⊢
  rw [mkS_mem, ← em2] at hCL2
  rw [← em2, pc4]
  refine Reach.mk hrun (c_10020 hP hCL2) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  have hK : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 →
      upd r0 29#5 (A + (0x000#12 : BitVec 12).zeroExtend 64) j = s0.regs.regs j := by
    intro j _ j2
    have n29 : j ≠ 29#5 := by intro h; subst h; simp at j2
    rw [upd_ne _ _ n29, er0]
  have hV : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (s0.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := fun _ _ _ => rfl
  have h0' : upd r0 29#5 (A + (0x000#12 : BitVec 12).zeroExtend 64) 0#5 = p := by
    rw [upd_ne _ _ (by decide), h0]
  refine Reach.mk hrun (c_10024 hP hCL2) ?_
  rw [ex_cbz _ (by decide), h0']
  by_cases hg : p = 0#64
  · rw [if_pos hg, show env.pl.base + BitVec.ofNat 64 (10024) + 0x14#64 =
      env.pl.base + BitVec.ofNat 64 10044 from pc_add _ _ 20]
    have hB : B = emp := by rw [eB, if_pos hg]
    rw [hB, emp_sepConj] at hm2
    exact free_ret hE s0 R o p n made hg hnd A c3 hAal esA s0 _ _ m2 _ hrun rfl hCL2 hK hV hm2
  · rw [if_neg hg, pc4]
    have hB : B = (opensslBlock env.A p n ∗ memRegion p n) := by rw [eB, if_neg hg]
    have h1r : T.relocAt? 10028 =
        some ⟨10028, .adrGotPage, "OPENSSL_memory_free", 0, false⟩ := by decide +kernel
    have h2r : T.relocAt? (10028 + 4) =
        some ⟨10032, .ld64GotLo12Nc, "OPENSSL_memory_free", 0, false⟩ := by decide +kernel
    have hgp : T.gotPairAt 10028 = true := by decide +kernel
    have hw1 : T.wordAt 10028 = 0x90000008#32 := wordAt_of_slice sl_mem 34 (by decide)
    have hw2 : T.wordAt (10028 + 4) = 0xf9400108#32 := wordAt_of_slice sl_mem 35 (by decide)
    have ht : T.target env.pl ⟨10028, .adrGotPage, "OPENSSL_memory_free", 0, false⟩ =
        env.pl.ρ "OPENSSL_memory_free" := target_extern rfl rfl (by decide +kernel)
    have hslot : m2 ⊨ (env.pl.ρ "OPENSSL_memory_free" ↦ᵣ zeros 8) ∗
        ((env.pl.ρ "OPENSSL_memory_alloc" ↦ᵣ zeros 8) ∗ roData env.pl ∗
          env.A.pool (allocLog s0.trace) ∗ B ∗ memRegion (A - 4096#64) 4096 ∗
          Frm32 A s0.regs.regs c3 ∗ LS env o made ∗ R) :=
      Satisfies.of_eq hm2 (by unfold Lent weakGot; ac_rfl)
    have hd : gotDirect env.pl 10028 = false := gotDirect_free hV2
    refine got_load hP h1r h2r hgp hd (n := 8#5) hw1 hw2 (by decide) hrun hCL2
      (by rw [ht]; exact (sat_ro8_zero hslot).1) ?_
    rw [ht, (sat_ro8_zero hslot).2]
    refine Reach.mk hrun (c_10036 hP hCL2) ?_
    rw [ex_cbz _ (by decide), upd_same, if_pos rfl,
      show env.pl.base + BitVec.ofNat 64 (10036) + 0x14#64 =
        env.pl.base + BitVec.ofNat 64 10056 from pc_add _ _ 20]
    refine free_block hE s0 R o made hnd A c3 hAal hal0 esA s0 _ _ m2 _ p n hrun rfl hCL2 ?_ ?_ hV ?_
    · rw [upd_ne _ _ (by decide), h0']
    · intro j j1 j2
      have n8 : j ≠ 8#5 := by intro h; subst h; simp at j1
      rw [upd_ne _ _ n8]; exact hK j j1 j2
    · rw [hB] at hm2
      exact Satisfies.of_eq hm2 (by ac_rfl)

end AeadNoLeaksMf2

end
end

section
section
/-! # `OPENSSL_malloc` (`crypto/mem.cc`, text offset 9892) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksMf2

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cmn_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADDS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (imm.zeroExtend 64) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_str64_post_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n)
    (off : BitVec 64) (hw : m.canWrite (r n) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr t) (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + off)) sp ps (m.write64 (r n) (r t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn, htn,
    Memory.writeSized, AddrMode.baseReg, State.writeReg]

end exec

theorem within_mono {P Q : SepProp} (h : P ⊢ Q) : UserSpace.within P ⊢ UserSpace.within Q :=
  fun x hx => ⟨h x hx.1, hx.2⟩

theorem adrp_val (a b : BitVec 64) : pageOf a + (pageOf b - pageOf a) = pageOf b := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem cmn9_hi (x : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x 9#64 false).2 = true ↔ 2 ^ 64 ≤ x.toNat + 8 := by
  have hx := x.isLt
  simp only [ConditionHolds, AddWithCarry64]
  simp
  have e : (9#65 + BitVec.setWidth 65 x).toNat = x.toNat + 9 := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 65 by omega)]
    simp
    omega
  have e2 : (BitVec.setWidth 64 (9#65 + BitVec.setWidth 65 x) = 0#64) ↔
      (x.toNat + 9) % 2 ^ 64 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, e]
    rfl
  rw [BitVec.msb_eq_decide, decide_eq_true_eq, e, e2]
  omega

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem addr_put (pl : Placement) : lib.fnAddr pl "ERR_put_error" = pl.base + BitVec.ofNat 64 5308 :=
  fnAddr_of (by decide +kernel)

theorem malloc_frame : fr "OPENSSL_malloc" = 4288 := by decide +kernel
theorem fr_put : fr "ERR_put_error" = 4256 := by decide +kernel

/-- `libAfter` depends on the first state only through its trace. -/
theorem libAfter_congr_s0 {Rep : LibRep} {env : LibEnv} {gr : Growth} {o : TlBlocks} {lost gained : Blocks}
    {s0 s0' sf : State} (h : s0'.trace = s0.trace) :
    libAfter Rep env gr o lost gained s0' sf = libAfter Rep env gr o lost gained s0 sf := by
  unfold libAfter LogsNet
  rw [h]

theorem sat_drop_right {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨h1, h2, hd, rfl, a, _⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, a, Heap.Matches.of_union_left hm⟩

/-- The post of `OPENSSL_malloc(n)` returning `p`, the stack apart. -/
def MPost (env : LibEnv) (o : TlBlocks) (s0 st : State) (p : BitVec 64) : SepProp :=
  if p = 0#64 then
    ⌜2 ^ 64 ≤ (s0.readReg64 .x0).toNat + 8 ∨ ¬ env.A.fits (allocLog s0.trace) ((s0.readReg64 .x0).toNat + 8)⌝ ∗
      libAfter repC env .create o [] [] s0 st
  else
    UserSpace.within (opensslBlock env.A p (s0.readReg64 .x0).toNat ∗ memRegion p (s0.readReg64 .x0).toNat) ∗
      libAfter repC env .keep o [] [(p - 8#64, (s0.readReg64 .x0).toNat + 8)] s0 st

/-- The epilogue at offset 10000. -/
theorem malloc_epi (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o : TlBlocks) (A c : BitVec 64)
    (hAal : A &&& 15#64 = 0#64) (eA : s0.sp = A + 32#64)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (p : BitVec 64) (hrun : st.status = .Running)
    (hCL : (P env.pl ex).CodeLoaded m) (h0 : r 0#5 = p)
    (hK : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → r j = s0.regs.regs j)
    (hV : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (v j).truncate 64 = (s0.vregs.regs j).truncate 64)
    (hm : m ⊨ MPost env o s0 st p ∗ memRegion (A - 4256#64) 4256 ∗
      Frm32 A s0.regs.regs c ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 10000) r A ps m v)
      (Outcome env.pl (opensslMallocSpec 4288 repC cpu env) o R s0) := by
  have hP := placeable hE
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0] at hm hK
  obtain ⟨M, eM⟩ : ∃ M : SepProp, M = MPost env o s0 st p := ⟨_, rfl⟩
  rw [← eM] at hm
  have g19 : m ⊨ ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ M ∗ memRegion (A - 4256#64) 4256 ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm (by unfold Frm32; ac_rfl)
  have g29 : m ⊨ (A ↦₆₄ r0 29#5) ∗ (((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ M ∗ memRegion (A - 4256#64) 4256 ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm (by unfold Frm32; ac_rfl)
  have g30 : m ⊨ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗
      ((A + 24#64) ↦₆₄ c) ∗ M ∗ memRegion (A - 4256#64) 4256 ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm (by unfold Frm32; ac_rfl)
  refine Reach.mk hrun (c_10000 hP hCL) ?_
  rw [ex_ldr64_sp _ (by decide) _ hAal (sat64_read g19).2.1, (sat64_read g19).1, pc4]
  refine Reach.mk hrun (c_10004 hP hCL) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hAal (sat64_read g29).2.1
    (sat64_read g30).2.1, (sat64_read g29).1, (sat64_read g30).1, pc4]
  rw [show A + 0x20#64 = s0.sp by rw [eA]]
  refine Reach.mk hrun (c_10008 hP hCL) ?_
  rw [ex_ret]
  have f1 : m ⊨ Frm32 A r0 c ∗ (M ∗ memRegion (A - 4256#64) 4256 ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have f2 := frm32_region f1
  have f3 : m ⊨ memRegion (A - 4256#64) 4256 ∗ memRegion A 32 ∗ (M ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq f2 (by ac_rfl)
  have f4 := sat_merge (n := 4256) (k := 32) (by bv_omega) (by omega) (by omega) f3
  rw [show A - 4256#64 = s0.sp - 4288#64 by rw [eA]; bv_omega] at f4
  have hx0 : ∀ (sx : State) (pcx : BitVec 64) (rx : BitVec 5 → BitVec 64) (spx : BitVec 64)
      (psx : PState) (mx : Memory) (vx : BitVec 5 → BitVec 128), rx 0#5 = p →
      (mkS sx pcx rx spx psx mx vx).readReg64 .x0 = p := by
    intro sx pcx rx spx psx mx vx h
    simp [Reg.x0, mkS_readGpr, h]
  refine Reach.done (outcome_of_done (done_of_mkS hrun ?_ rfl ?_ hV ?_))
  · rw [upd_same, er0]
  · intro j j1 j2
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [upd_ne _ _ n30]
    by_cases n29 : j = 29#5
    · subst n29; rw [upd_same, er0]
    rw [upd_ne _ _ n29]
    by_cases n19 : j = 19#5
    · subst n19; rw [upd_same, er0]
    rw [upd_ne _ _ n19]
    have a1 : j.toNat ≠ 19 := fun h => n19 (BitVec.eq_of_toNat_eq (by simpa using h))
    have a2 : j.toNat ≠ 29 := fun h => n29 (BitVec.eq_of_toNat_eq (by simpa using h))
    rw [hK j (by omega) (by omega), er0]
  · show m ⊨ (MPost env o s0 (mkS st _ _ _ _ _ _) ((mkS st _ _ _ _ _ _).readReg64 .x0) ∗
      memRegion (s0.sp - 4288#64) 4288) ∗ Lent env.pl ∗ R
    rw [hx0]
    · change m ⊨ (MPost env o s0 st p ∗ memRegion (s0.sp - 4288#64) 4288) ∗ Lent env.pl ∗ R
      rw [← eM]
      exact Satisfies.of_eq f4 (by ac_rfl)
    · simp (disch := decide) only [upd_ne, h0]


/-- The failure path at 9968: push `ERR_R_MALLOC_FAILURE` and return `NULL`. -/
theorem malloc_fail
    (hPut : internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC))
    (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o : TlBlocks) (A c : BitVec 64)
    (hAal : A &&& 15#64 = 0#64) (eA : s0.sp = A + 32#64)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (htr : st.trace = s0.trace)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hrel : 2 ^ 64 ≤ (s0.readReg64 .x0).toNat + 8 ∨
      ((s0.readReg64 .x0).toNat + 8 < 2 ^ 64 ∧
        ¬ env.A.fits (allocLog s0.trace) ((s0.readReg64 .x0).toNat + 8)))
    (hK : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → r j = s0.regs.regs j)
    (hV : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (v j).truncate 64 = (s0.vregs.regs j).truncate 64)
    (hm : m ⊨ libState repC env o (allocLog s0.trace) ∗ memRegion (A - 4256#64) 4256 ∗
      Frm32 A s0.regs.regs c ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 9968) r A ps m v)
      (Outcome env.pl (opensslMallocSpec 4288 repC cpu env) o R s0) := by
  have hP := placeable hE
  refine a_9968 hP hrun hCL ?_
  refine Reach.mk hrun (c_9976 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_9980 hP hCL) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  refine Reach.mk hrun (c_9984 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_9988 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_9992 hP hCL) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  have hOk := hPut.2 cpu env ex hE
  simp only [addr_put] at hOk
  obtain ⟨F, eF⟩ : ∃ F : SepProp, F = (Frm32 A s0.regs.regs c ∗ R) := ⟨_, rfl⟩
  refine call_entry_gen (cpu := cpu) _ o hOk F hrun hAal hCL
    (fun sf h => steps_cl h (by simpa only [mkS_mem] using hCL)) ?_ (fun sg hret hq => ?_)
    (fun sf ho hn => ?_)
  · rw [fr_put]
    simp only [withData]
    show m ⊨ ((libState repC env o (allocLog st.trace) ∗ memRegion (A - 4256#64) 4256) ∗ Lent env.pl) ∗ _
    rw [htr, eF]
    exact Satisfies.of_eq hm (by ac_rfl)
  case refine_3 =>
    rcases ho with ⟨hr, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hs', h⟩
    · exact absurd hr.2.2 hn
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · refine Or.inr (Or.inr (Or.inr ⟨hs', ?_⟩))
      show sf.mem ⊨ ⌜((s0.readReg64 .x0).toNat + 8 < 2 ^ 64 ∧
          NoRoom env s0 [(s0.readReg64 .x0).toNat + 8]) ∨
        (2 ^ 64 ≤ (s0.readReg64 .x0).toNat + 8 ∧ NoRoom env s0 o.missing)⌝ ∗ R
      have h' := sat_pure_sep.mp (show sf.mem ⊨ ⌜NoRoom env _ o.missing⌝ ∗ _ from h)
      rw [sat_pure_sep]
      refine ⟨?_, ?_⟩
      · rcases hrel with h1 | ⟨h1, h2⟩
        · refine Or.inr ⟨h1, ?_⟩
          have h3 := h'.1
          unfold NoRoom at h3 ⊢
          change ¬ FitsSeq env.A (allocLog st.trace) o.missing at h3
          rw [htr] at h3
          exact h3
        · exact Or.inl ⟨h1, fun hf => h2 hf.1⟩
      · have a : sf.mem ⊨ R ∗ Frm32 A s0.regs.regs c := by
          have h2 := h'.2
          rw [eF] at h2; exact Satisfies.of_eq h2 (by ac_rfl)
        exact sat_drop_right a
  have g1 := hret.running
  have g6 := hret.code
  have g2 : sg.pc = env.pl.base + BitVec.ofNat 64 9996 := by
    rw [hret.pc]; simp
  rw [← mkS_self sg, g2, hret.sp]
  simp only [withData, fr_put] at hq
  have hq' : sg.mem ⊨ ((libAfter repC env .create o [] [] s0 sg ∗ memRegion (A - 4256#64) 4256) ∗
      Lent env.pl) ∗ F := by
    have hq0 : sg.mem ⊨ ((libAfter repC env .create o [] [] _ sg ∗ memRegion (A - 4256#64) 4256) ∗
      Lent env.pl) ∗ F := hq
    rw [libAfter_congr_s0 (s0 := s0) (by exact htr)] at hq0
    exact hq0
  refine Reach.mk g1 (c_9996 hP g6) ?_
  rw [ex_mov_xzr _ (by decide), pc4]
  refine malloc_epi hE s0 R o A c hAal eA sg _ _ sg.mem _ 0#64 g1 g6 (upd_same _ _ _) ?_ ?_ ?_
  · intro j j1 j2
    have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
    have n1 : j ≠ 1#5 := by intro h; subst h; simp at j1
    have n2 : j ≠ 2#5 := by intro h; subst h; simp at j1
    have n3 : j ≠ 3#5 := by intro h; subst h; simp at j1
    have n4 : j ≠ 4#5 := by intro h; subst h; simp at j1
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [upd_ne _ _ n0, hret.kept j (by omega) (by omega), upd_ne _ _ n30, upd_ne _ _ n4,
      upd_ne _ _ n2, upd_ne _ _ n1, upd_ne _ _ n0, upd_ne _ _ n3]
    exact hK j j1 j2
  · intro j j1 j2; rw [hret.vkept j j1 j2]; exact hV j j1 j2
  · unfold MPost
    rw [if_pos rfl, sepConj_assoc, sat_pure_sep]
    refine ⟨?_, ?_⟩
    · rcases hrel with h1 | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · rw [eF] at hq'
      exact Satisfies.of_eq hq' (by ac_rfl)


theorem malloc_dev
    (hPut : internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC)) :
    internalOkAll "OPENSSL_malloc" (opensslMallocSpec (fr "OPENSSL_malloc") repC) := by
  refine internalOkAll_of 9892 (by decide +kernel) (by decide +kernel) (codeOkAll_of' ?_)
  intro cpu env ex o R s0 ⟨hE, hpc, hrun, hpre, hal, hCL⟩
  have hP := placeable hE
  refine Reach.congr (mkS_self s0) ?_
  rw [hpc, malloc_frame] at *
  obtain ⟨sp, esp⟩ : ∃ sp, sp = s0.sp := ⟨_, rfl⟩
  rw [← esp] at hal ⊢
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0]
  replace hpre : s0.mem ⊨ (libState repC env o (allocLog s0.trace) ∗ memRegion (sp - 4288#64) 4288) ∗
      Lent env.pl ∗ R := by
    rw [esp]; exact hpre
  have h1 : s0.mem ⊨ memRegion (sp - 4288#64) (4256 + 32) ∗
      (libState repC env o (allocLog s0.trace) ∗ Lent env.pl ∗ R) := Satisfies.of_eq hpre (by ac_rfl)
  have h2 := sat_split (n := 4256) (k := 32) (by omega) h1
  obtain ⟨A, eA⟩ : ∃ A, A = sp + 0xffffffffffffffe0#64 := ⟨_, rfl⟩
  have eA1 : sp - 4288#64 + BitVec.ofNat 64 4256 = A := by rw [eA]; bv_omega
  have eA2 : sp - 4288#64 = A - 4256#64 := by rw [eA]; bv_omega
  rw [eA1, eA2] at h2
  have hAal : A &&& 15#64 = 0#64 := by rw [al16_iff] at hal ⊢; bv_omega
  have esA : s0.sp = A + 32#64 := by rw [eA, ← esp]; bv_omega
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (memRegion (A - 4256#64) 4256 ∗
      libState repC env o (allocLog s0.trace) ∗ Lent env.pl ∗ R) := ⟨_, rfl⟩
  have h3 : s0.mem ⊨ memRegion A (16 + 16) ∗ G := by
    rw [eG]; exact Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_split (n := 16) (k := 16) (by omega) h3
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at h4
  obtain ⟨c0, c1, h5⟩ := sat_cells2 h4
  have h6 : s0.mem ⊨ memRegion (A + 16#64) 16 ∗ ((A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) :=
    Satisfies.of_eq h5 (by ac_rfl)
  obtain ⟨c2, c3, h7⟩ := sat_cells2 h6
  rw [show A + 16#64 + 8#64 = A + 24#64 by bv_omega] at h7
  have s29 : s0.mem ⊨ (A ↦₆₄ c0) ∗ (((A + 8#64) ↦₆₄ c1) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h7 (by ac_rfl)
  have s30 : s0.mem ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ c0) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h7 (by ac_rfl)
  have w29 := sat64_write s29 (r0 29#5)
  have w30a : s0.mem.write64 A (r0 29#5) ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w29 (by ac_rfl)
  have w30 := sat64_write w30a (r0 30#5)
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = (s0.mem.write64 A (r0 29#5)).write64 (A + 8#64) (r0 30#5) :=
    ⟨_, rfl⟩
  rw [← em1] at w30
  have s19 : m1 ⊨ ((A + 16#64) ↦₆₄ c2) ∗ (((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w30 (by ac_rfl)
  have w19 := sat64_write s19 (r0 19#5)
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = m1.write64 (A + 16#64) (r0 19#5) := ⟨_, rfl⟩
  rw [← em2] at w19
  have hm2 : m2 ⊨ libState repC env o (allocLog s0.trace) ∗ memRegion (A - 4256#64) 4256 ∗
      Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R := by
    refine Satisfies.of_eq w19 ?_
    rw [eG, ← er0]; unfold Frm32; ac_rfl
  -- stp x29, x30, [sp, #-32]!
  refine Reach.mkC hrun hCL (c_9892 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal
    (by rw [← eA]; exact (sat64_read s29).2.2) (by rw [← eA]; exact (sat64_read s30).2.2)] at hCL1 ⊢
  rw [mkS_mem] at hCL1
  rw [← eA] at hCL1
  rw [← em1] at hCL1
  rw [← eA, ← em1, pc4]
  -- str x19, [sp, #16]
  refine Reach.mkC hrun hCL1 (c_9896 hP hCL1) fun hCL2 => ?_
  rw [ex_str64_sp _ (by decide) _ hAal (sat64_read s19).2.2] at hCL2 ⊢
  rw [mkS_mem, ← em2] at hCL2
  rw [← em2, pc4]
  -- the weak `OPENSSL_memory_alloc` slot holds 0
  have hslot : m2 ⊨ (env.pl.ρ "OPENSSL_memory_alloc" ↦ᵣ zeros 8) ∗
      ((env.pl.ρ "OPENSSL_memory_free" ↦ᵣ zeros 8) ∗ roData env.pl ∗ libState repC env o (allocLog s0.trace) ∗
        memRegion (A - 4256#64) 4256 ∗ Frm32 A s0.regs.regs c3 ∗ R) :=
    Satisfies.of_eq hm2 (by unfold Lent weakGot; ac_rfl)
  have eslot : pageOf (env.pl.ρ "OPENSSL_memory_alloc") +
      (env.pl.ρ "OPENSSL_memory_alloc" &&& 0xfff#64) = env.pl.ρ "OPENSSL_memory_alloc" :=
    pageOf_add_lo _
  refine Reach.mk hrun (c_9900 hP hCL2) ?_
  rw [ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, pc4]
  simp only [Nat.reduceAdd]
  rw [adrp_val]
  refine Reach.mk hrun (c_9904 hP hCL2) ?_
  rw [ex_mov _ _ (by decide) (by decide), upd_ne _ _ (by decide), pc4]
  refine Reach.mk hrun (c_9908 hP hCL2) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    rw [upd_ne _ _ (by decide), upd_same, eslot]; exact (sat_ro8_zero hslot).1)]
  rw [upd_ne (r := upd r0 8#5 (pageOf (env.pl.ρ "OPENSSL_memory_alloc"))) _ (show (8#5 : BitVec 5) ≠ 19#5 by decide),
    upd_same, eslot, (sat_ro8_zero hslot).2, pc4]
  refine Reach.mk hrun (c_9912 hP hCL2) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  refine Reach.mk hrun (c_9916 hP hCL2) ?_
  rw [ex_cbz _ (by decide), upd_ne _ _ (by decide), upd_same, if_pos rfl,
    show env.pl.base + BitVec.ofNat 64 (9916) + 0x18#64 =
      env.pl.base + BitVec.ofNat 64 9940 from pc_add _ _ 24]
  obtain ⟨rr, err⟩ : ∃ rr : BitVec 5 → BitVec 64, rr = upd (upd (upd (upd r0 8#5
      (pageOf (env.pl.ρ "OPENSSL_memory_alloc"))) 19#5 (r0 0#5)) 8#5 0#64) 29#5
      (A + (0x000#12 : BitVec 12).zeroExtend 64) := ⟨_, rfl⟩
  rw [← err]
  have e19 : rr 19#5 = r0 0#5 := by rw [err]; simp (disch := decide) only [upd_ne, upd_same]
  have hKr : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → rr j = s0.regs.regs j := by
    intro j j1 j2
    have n8 : j ≠ 8#5 := by intro h; subst h; simp at j1
    have n19 : j ≠ 19#5 := by intro h; subst h; simp at j1
    have n29 : j ≠ 29#5 := by intro h; subst h; simp at j2
    rw [err, upd_ne _ _ n29, upd_ne _ _ n8, upd_ne _ _ n19, upd_ne _ _ n8, er0]
  have hV : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (s0.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := fun _ _ _ => rfl
  have hn : (s0.readReg64 .x0).toNat = (r0 0#5).toNat := by
    rw [er0]; simp [Reg.x0, readGpr_eq]
  refine Reach.mk hrun (c_9940 hP hCL2) ?_
  rw [ex_cmn_imm _ (by decide), e19, pc4,
    show (0x009#12 : BitVec 12).zeroExtend 64 = 9#64 from rfl]
  refine Reach.mk hrun (c_9944 hP hCL2) ?_
  rw [ex_bcond]
  by_cases hov : 2 ^ 64 ≤ (r0 0#5).toNat + 8
  · rw [if_pos ((cmn9_hi _).mpr hov), show env.pl.base + BitVec.ofNat 64 (9944) + 0x18#64 =
      env.pl.base + BitVec.ofNat 64 9968 from pc_add _ _ 24]
    exact malloc_fail hPut hE s0 R o A c3 hAal esA s0 rr _ m2 _ hrun rfl hCL2
      (Or.inl (by rw [hn]; exact hov)) hKr hV hm2
  rw [if_neg (fun h => hov ((cmn9_hi _).mp h)), pc4]
  have hlt : (r0 0#5).toNat + 8 < 2 ^ 64 := by omega
  refine Reach.mk hrun (c_9948 hP hCL2) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), e19, pc4,
    show (0x008#12 : BitVec 12).zeroExtend 64 = 8#64 from rfl]
  have hsz : (r0 0#5 + 8#64).toNat = (r0 0#5).toNat + 8 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simpa using hlt)
  obtain ⟨made, hm3⟩ := libState_elim (F := memRegion (A - 4256#64) 4256 ∗
    Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R) hm2
  unfold Libc.errnoAny at hm3
  have hm4 : m2 ⊨ (∃∗ e : BitVec 32, Glibc.errnoAt env.ea e) ∗ (repC env o made ∗ tsdView env o made ∗
      env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4256#64) 4256 ∗ Frm32 A s0.regs.regs c3 ∗
      Lent env.pl ∗ R) := Satisfies.of_eq hm3 (by ac_rfl)
  rw [sepExists_sepConj, sat_sepExists] at hm4
  obtain ⟨e0, hm5⟩ := hm4
  have hnd : (o.blocks.map Prod.fst).Nodup := repC_nodup (F := tsdView env o made ∗ env.A.pool (allocLog s0.trace) ∗
      Glibc.errnoAt env.ea e0 ∗ memRegion (A - 4256#64) 4256 ∗ Frm32 A s0.regs.regs c3 ∗
      Lent env.pl ∗ R) (Satisfies.of_eq hm5 (by ac_rfl))
  have hF1 : m2 ⊨ (env.A.pool (allocLog s0.trace) ∗ Glibc.errnoAt env.ea e0) ∗ memRegion (A - 4096#64) 4096 ∗
      (repC env o made ∗ tsdView env o made ∗ memRegion (A - 4256#64) 160 ∗ Frm32 A s0.regs.regs c3 ∗
        Lent env.pl ∗ R) := by
    have h1 : m2 ⊨ memRegion (A - 4256#64) (160 + 4096) ∗ (env.A.pool (allocLog s0.trace) ∗
        Glibc.errnoAt env.ea e0 ∗ repC env o made ∗ tsdView env o made ∗ Frm32 A s0.regs.regs c3 ∗
        Lent env.pl ∗ R) :=
      Satisfies.of_eq hm5 (by ac_rfl)
    have h' := sat_split (n := 160) (k := 4096) (by omega) h1
    rw [show A - 4256#64 + BitVec.ofNat 64 160 = A - 4096#64 by bv_omega] at h'
    exact Satisfies.of_eq h' (by ac_rfl)
  refine Reach.mk hrun (c_9952 hP hCL2) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine hook_entry_gen (linkOk hE) extern_malloc (Libc.AllocLog.mallocSpec env.A env.ea)
    ((r0 0#5).toNat + 8, e0, s0.trace) (malloc_hook (hooksOk hE)) rfl
    (repC env o made ∗ tsdView env o made ∗ memRegion (A - 4256#64) 160 ∗ Frm32 A s0.regs.regs c3 ∗
      Lent env.pl ∗ R)
    hrun hAal hCL2 ?_ (fun sg hret hq => ?_) (fun sf ho hn' => ?_)
  · show m2 ⊨ (⌜_ ∧ _⌝ ∗ (env.A.pool (allocLog s0.trace) ∗ Glibc.errnoAt env.ea e0) ∗
      stackAt A externStack) ∗ _
    rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
      sat_pure_sep]
    refine ⟨⟨?_, rfl⟩, Satisfies.of_eq hF1 (by ac_rfl)⟩
    refine Eq.trans ?_ hsz
    congr 1
  case refine_3 =>
    rcases ho with ⟨hr, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hs', h⟩
    · exact absurd hr.2.2 hn'
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · refine Or.inr (Or.inr (Or.inr ⟨hs', ?_⟩))
      show sf.mem ⊨ ⌜((s0.readReg64 .x0).toNat + 8 < 2 ^ 64 ∧
          NoRoom env s0 [(s0.readReg64 .x0).toNat + 8]) ∨
        (2 ^ 64 ≤ (s0.readReg64 .x0).toNat + 8 ∧ NoRoom env s0 o.missing)⌝ ∗ R
      have h' := sat_pure_sep.mp (show sf.mem ⊨ ⌜¬ env.A.fits (allocLog s0.trace)
        ((r0 0#5).toNat + 8)⌝ ∗ _ from h)
      rw [sat_pure_sep]
      refine ⟨Or.inl ⟨by rw [hn]; exact hlt, fun hf => h'.1 ?_⟩, ?_⟩
      · rw [← hn]; exact hf.1
      · have a : sf.mem ⊨ R ∗ (repC env o made ∗ tsdView env o made ∗ memRegion (A - 4256#64) 160 ∗
            Frm32 A s0.regs.regs c3 ∗ Lent env.pl) := Satisfies.of_eq h'.2 (by ac_rfl)
        exact sat_drop_right a
  have g1 := hret.running
  have g6 := hret.code
  have g2 : sg.pc = env.pl.base + BitVec.ofNat 64 9956 := by
    rw [hret.pc]; simp
  rw [← mkS_self sg, g2, hret.sp]
  have hKg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = rr j := by
    intro j j1 j2
    have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [hret.kept j (by omega) (by omega), upd_ne _ _ n30, upd_ne _ _ n0]
  have hg19 : sg.regs.regs 19#5 = r0 0#5 := by
    rw [hKg _ (by decide) (by decide), e19]
  have hKg' : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = s0.regs.regs j := by
    intro j j1 j2; rw [hKg j (by omega) j2, hKr j j1 j2]
  have hVg : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [hret.vkept j j1 j2]
  obtain ⟨q, eq⟩ : ∃ q, q = sg.readReg64 .x0 := ⟨_, rfl⟩
  have e0r : sg.regs.regs 0#5 = q := by rw [eq]; simp [Reg.x0, readGpr_eq]
  have hq' : sg.mem ⊨ ((if sg.readReg64 .x0 = 0#64 then
        ⌜sg.trace = s0.trace ∧ ((r0 0#5).toNat + 8 = 0 ∨ ¬ env.A.fits (allocLog s0.trace) ((r0 0#5).toNat + 8))⌝ ∗
          env.A.pool (allocLog s0.trace) ∗
          ∃∗ e' : BitVec 32, ⌜(r0 0#5).toNat + 8 ≠ 0 → e' ≠ 0#32⌝ ∗ Glibc.errnoAt env.ea e'
      else
        ⌜sg.trace = s0.trace ++ [(AllocEv.malloc (sg.readReg64 .x0) ((r0 0#5).toNat + 8)).toTrace] ∧
          liveAfter (allocLog s0.trace) (sg.readReg64 .x0) = none⌝ ∗
        env.A.pool (allocLog s0.trace ++ [.malloc (sg.readReg64 .x0) ((r0 0#5).toNat + 8)]) ∗
        Libc.AllocLog.block env.A (sg.readReg64 .x0) ((r0 0#5).toNat + 8) ∗ Libc.errnoAny env.ea) ∗
      stackAt A externStack) ∗
      (repC env o made ∗ tsdView env o made ∗ memRegion (A - 4256#64) 160 ∗ Frm32 A s0.regs.regs c3 ∗
        Lent env.pl ∗ R) := hq
  rw [← eq] at hq'
  have hmerge : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4096#64) 4096 ∗
      memRegion (A - 4256#64) 160 ∗ F) → mm ⊨ memRegion (A - 4256#64) 4256 ∗ F := by
    intro mm F h
    have h' : mm ⊨ memRegion (A - 4256#64) 160 ∗ memRegion (A - 4096#64) 4096 ∗ F :=
      Satisfies.of_eq h (by ac_rfl)
    exact sat_merge (n := 160) (k := 4096) (by bv_omega) (by omega) (by omega) h'
  have estk : stackAt A externStack = memRegion (A - 4096#64) 4096 := rfl
  refine Reach.mk g1 (c_9956 hP g6) ?_
  rw [ex_cbz _ (by decide), e0r]
  by_cases hq0 : q = 0#64
  · rw [if_pos hq0, show env.pl.base + BitVec.ofNat 64 (9956) + 0xc#64 =
      env.pl.base + BitVec.ofNat 64 9968 from pc_add _ _ 12]
    rw [if_pos hq0, estk] at hq'
    have a : sg.mem ⊨ ⌜sg.trace = s0.trace ∧ ((r0 0#5).toNat + 8 = 0 ∨
        ¬ env.A.fits (allocLog s0.trace) ((r0 0#5).toNat + 8))⌝ ∗
        ((∃∗ e' : BitVec 32, ⌜(r0 0#5).toNat + 8 ≠ 0 → e' ≠ 0#32⌝ ∗ Glibc.errnoAt env.ea e') ∗
        (env.A.pool (allocLog s0.trace) ∗ memRegion (A - 4096#64) 4096 ∗ repC env o made ∗
        tsdView env o made ∗ memRegion (A - 4256#64) 160 ∗ Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R)) :=
      Satisfies.of_eq hq' (by ac_rfl)
    rw [sat_pure_sep] at a
    obtain ⟨⟨htg, hnf⟩, a⟩ := a
    rw [sepExists_sepConj, sat_sepExists] at a
    obtain ⟨e', a⟩ := a
    rw [sepConj_assoc, sat_pure_sep] at a
    obtain ⟨_, a⟩ := a
    have b : sg.mem ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4256#64) 160 ∗
        (Glibc.errnoAt env.ea e' ∗ env.A.pool (allocLog s0.trace) ∗ repC env o made ∗
          tsdView env o made ∗ Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq a (by ac_rfl)
    have b' := hmerge _ _ b
    have c : sg.mem ⊨ (Glibc.errnoAt env.ea e') ∗ (memRegion (A - 4256#64) 4256 ∗ env.A.pool (allocLog s0.trace) ∗
        repC env o made ∗ tsdView env o made ∗ Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq b' (by ac_rfl)
    have d : sg.mem ⊨ Libc.errnoAny env.ea ∗ (memRegion (A - 4256#64) 4256 ∗ env.A.pool (allocLog s0.trace) ∗
        repC env o made ∗ tsdView env o made ∗ Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R) := by
      unfold Libc.errnoAny
      rw [sepExists_sepConj, sat_sepExists]
      exact ⟨e', c⟩
    have hnf' : ¬ env.A.fits (allocLog s0.trace) ((r0 0#5).toNat + 8) := by
      rcases hnf with h | h
      · omega
      · exact h
    refine malloc_fail hPut hE s0 R o A c3 hAal esA sg _ _ sg.mem _ g1 (htg.trans rfl) g6
      (Or.inr ⟨by rw [hn]; exact hlt, by rw [hn]; exact hnf'⟩)
      hKg' hVg ?_
    have d' : sg.mem ⊨ libState repC env o (allocLog s0.trace) ∗ (memRegion (A - 4256#64) 4256 ∗
        Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R) := by
      refine libState_intro (made := made) ?_
      exact Satisfies.of_eq d (by ac_rfl)
    exact Satisfies.of_eq d' (by ac_rfl)
  rw [if_neg hq0, pc4]
  rw [if_neg hq0, estk] at hq'
  unfold Libc.AllocLog.block Libc.AllocLog.blockWith at hq'
  have a : sg.mem ⊨ ⌜sg.trace = s0.trace ++ [(AllocEv.malloc q ((r0 0#5).toNat + 8)).toTrace] ∧
        liveAfter (allocLog s0.trace) q = none⌝ ∗
      ((∃∗ bs : List (BitVec 8), ⌜bs.length = (r0 0#5).toNat + 8⌝ ∗
        ⌜q ≠ 0#64 ∧ q.toNat % Libc.mallocAlign = 0⌝ ∗
        UserSpace.within (env.A.live q bs.length ∗ (q ↦ₛ bs))) ∗
      (env.A.pool (allocLog s0.trace ++ [.malloc q ((r0 0#5).toNat + 8)]) ∗ Libc.errnoAny env.ea ∗
        memRegion (A - 4096#64) 4096 ∗ repC env o made ∗ tsdView env o made ∗
        memRegion (A - 4256#64) 160 ∗ Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R)) :=
    Satisfies.of_eq hq' (by ac_rfl)
  rw [sat_pure_sep] at a
  obtain ⟨⟨htg, hlive⟩, a⟩ := a
  rw [sepExists_sepConj, sat_sepExists] at a
  obtain ⟨bs, a⟩ := a
  rw [sepConj_assoc, sat_pure_sep] at a
  obtain ⟨hlen, a⟩ := a
  rw [sepConj_assoc, sat_pure_sep] at a
  obtain ⟨⟨_, halign⟩, a⟩ := a
  have hbne : bs ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  obtain ⟨F, eF⟩ : ∃ F : SepProp, F = (env.A.pool (allocLog s0.trace ++ [.malloc q ((r0 0#5).toNat + 8)]) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ repC env o made ∗ tsdView env o made ∗
      memRegion (A - 4256#64) 160 ∗ Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R) := ⟨_, rfl⟩
  rw [← eF] at a
  have a1 := sat_sep_mono a (W.within_split _ _)
  have a2 : sg.mem ⊨ UserSpace.within (q ↦ₛ bs) ∗ (UserSpace.within (env.A.live q bs.length) ∗ F) :=
    Satisfies.of_eq a1 (by ac_rfl)
  have hrng := W.rng_bytes a2 (by omega)
  have a3 := sat_sep_mono a2 (W.within_elim _)
  have hqn : o.blocks.sizeAt q = none := by
    refine repC_sizeAt_none (m := sg.mem) (env := env) (made := made) hbne
      (F := UserSpace.within (env.A.live q bs.length) ∗ env.A.pool (allocLog s0.trace ++
        [.malloc q ((r0 0#5).toNat + 8)]) ∗ Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗
        tsdView env o made ∗ memRegion (A - 4256#64) 160 ∗ Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R) ?_
    exact Satisfies.of_eq a3 (by rw [eF]; ac_rfl)
  have wr := sat_write64' a3 0 (by omega) (r0 0#5)
  rw [show q + BitVec.ofNat 64 0 = q by simp] at wr
  have esp8 : splice bs 0 (unpack64 (r0 0#5)) = unpack64 (r0 0#5) ++ bs.drop 8 := by
    simp [splice]
  rw [esp8] at wr
  have hrng' : UserSpace.Range q (unpack64 (r0 0#5) ++ bs.drop 8).length := by
    have : (unpack64 (r0 0#5) ++ bs.drop 8).length = bs.length := by simp; omega
    rw [this]; exact hrng
  have a4 := W.within_pre (W.Bnd_bytes _ _ hrng') wr.2
  rw [pointsToBytes_append, unpack64_length] at a4
  have a5 := sat_sep_mono a4 (W.within_split _ _)
  -- str x19, [x0], #8
  refine Reach.mkC g1 g6 (c_9960 hP g6) fun hC1 => ?_
  rw [ex_str64_post_gpr _ _ (by decide) (by decide) (by decide) _ (by rw [e0r]; exact wr.1),
    e0r, hg19] at hC1 ⊢
  rw [mkS_mem] at hC1
  rw [pc4]
  obtain ⟨m5, em5⟩ : ∃ m5, m5 = sg.mem.write64 q (r0 0#5) := ⟨_, rfl⟩
  rw [← em5] at a5 hC1 ⊢
  refine Reach.mk g1 (c_9964 hP hC1) ?_
  rw [ex_b, show env.pl.base + BitVec.ofNat 64 (9964) + 0x24#64 =
    env.pl.base + BitVec.ofNat 64 10000 from pc_add _ _ 36]
  obtain ⟨p, ep⟩ : ∃ p, p = q + 8#64 := ⟨_, rfl⟩
  rw [← ep]
  have hq8 : q.toNat + ((r0 0#5).toNat + 8) ≤ 2 ^ 48 := by
    have h := hrng
    unfold UserSpace.Range at h
    omega
  have hpn : p.toNat = q.toNat + 8 := by
    rw [ep, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by simp; omega)
  have hp0 : p ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [hpn] at this
    simp at this
  have hpq : p - 8#64 = q := by rw [ep]; bv_omega
  have hp8 : p ≠ 8#64 := by
    intro h
    apply hq0
    rw [← hpq, h]; rfl
  have hlog : allocLog sg.trace = allocLog s0.trace ++ [.malloc q ((r0 0#5).toNat + 8)] := by
    rw [htg]; exact allocLog_snoc _ _ (by intro p' n h; cases h; exact hlt)
  have hl : LogsNet s0 sg (o.blocks ++ []) (o.blocks ++ [(p - 8#64, (r0 0#5).toNat + 8)]) := by
    rw [List.append_nil, hpq]
    exact logsNet_malloc o.blocks hnd q _ hlt hqn hlive htg
  refine malloc_epi hE s0 R o A c3 hAal esA sg _ _ m5 _ p g1 hC1 (upd_same _ _ _) ?_ hVg ?_
  · intro j j1 j2
    have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
    rw [upd_ne _ _ n0]; exact hKg' j j1 j2
  · have hn0 : (s0.readReg64 .x0).toNat = (r0 0#5).toNat := hn
    have eln : leN 8 (r0 0#5).toNat = unpack64 (r0 0#5) := leN8 _
    have b : m5 ⊨ UserSpace.within (env.A.live q bs.length) ∗
        UserSpace.within (q ↦ₛ unpack64 (r0 0#5)) ∗
        UserSpace.within ((q + BitVec.ofNat 64 8) ↦ₛ bs.drop 8) ∗ F :=
      Satisfies.of_eq a5 (by ac_rfl)
    have b1 : m5 ⊨ (UserSpace.within (env.A.live q bs.length) ∗
          UserSpace.within (q ↦ₛ unpack64 (r0 0#5))) ∗
        (UserSpace.within ((q + BitVec.ofNat 64 8) ↦ₛ bs.drop 8) ∗ F) :=
      Satisfies.of_eq b (by ac_rfl)
    have b2 := sat_sep_mono b1 (W.within_merge _ _)
    have b3 : m5 ⊨ UserSpace.within ((q + BitVec.ofNat 64 8) ↦ₛ bs.drop 8) ∗
        (UserSpace.within (env.A.live q bs.length ∗ (q ↦ₛ unpack64 (r0 0#5))) ∗ F) :=
      Satisfies.of_eq b2 (by ac_rfl)
    have hdl : (bs.drop 8).length = (r0 0#5).toNat := by rw [List.length_drop]; omega
    have hent : ((q + BitVec.ofNat 64 8) ↦ₛ bs.drop 8) ⊢ memRegion p (r0 0#5).toNat := by
      rw [show q + BitVec.ofNat 64 8 = p by rw [ep], ← hdl]
      exact bytes_entails_memRegion _ _
    have b4 := sat_sep_mono b3 (within_mono hent)
    rw [hlen, ← eln] at b4
    have wrap : UserSpace.within (env.A.live q ((r0 0#5).toNat + 8) ∗
          (q ↦ₛ leN 8 (r0 0#5).toNat)) ⊢
        UserSpace.within (opensslBlock env.A p (r0 0#5).toNat) := by
      intro x hx
      refine ⟨?_, hx.2⟩
      unfold opensslBlock
      rw [pure_sepConj_eq _ (show p ≠ 8#64 ∧ (p - 8#64).toNat % Libc.mallocAlign = 0 by
        exact ⟨hp8, by rw [hpq]; exact halign⟩), hpq]
      exact hx
    have b5 : m5 ⊨ UserSpace.within (env.A.live q ((r0 0#5).toNat + 8) ∗
          (q ↦ₛ leN 8 (r0 0#5).toNat)) ∗
        (UserSpace.within (memRegion p (r0 0#5).toNat) ∗ F) := Satisfies.of_eq b4 (by ac_rfl)
    have b6 := sat_sep_mono b5 wrap
    have b7 : m5 ⊨ (UserSpace.within (memRegion p (r0 0#5).toNat) ∗
        UserSpace.within (opensslBlock env.A p (r0 0#5).toNat)) ∗ F := Satisfies.of_eq b6 (by ac_rfl)
    have b8 := sat_sep_mono b7 (W.within_merge _ _)
    rw [eF, ← hlog] at b8
    have b9 : m5 ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4256#64) 160 ∗
        (UserSpace.within (opensslBlock env.A p (r0 0#5).toNat ∗ memRegion p (r0 0#5).toNat) ∗
          env.A.pool (allocLog sg.trace) ∗ Libc.errnoAny env.ea ∗ repC env o made ∗ tsdView env o made ∗
          Frm32 A s0.regs.regs c3 ∗ Lent env.pl ∗ R) := Satisfies.of_eq b8 (by ac_rfl)
    have b10 := hmerge _ _ b9
    have b11 : m5 ⊨ repC env o made ∗ tsdView env o made ∗ env.A.pool (allocLog sg.trace) ∗
        Libc.errnoAny env.ea ∗ (UserSpace.within (opensslBlock env.A p (r0 0#5).toNat ∗
          memRegion p (r0 0#5).toNat) ∗ memRegion (A - 4256#64) 4256 ∗ Frm32 A s0.regs.regs c3 ∗
          Lent env.pl ∗ R) := Satisfies.of_eq b10 (by ac_rfl)
    have b12 := libAfter_keep_intro hl b11
    unfold MPost
    rw [if_neg hp0, hn0]
    exact Satisfies.of_eq b12 (by ac_rfl)


end AeadNoLeaksMf2

end
end

section
/-! `OPENSSL_malloc` and `OPENSSL_free` under `EnvOkV2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksMf2

open AeadNoLeaksBoringssl Arm64

/-- Under `EnvOkV2` the hypothesis of the first edition's judgment holds. -/
theorem internalOkAllV2_of {α : Type} {f : String} {s : V2.Cpu → LibEnv → Spec α}
    (h : internalOkAll f s) : internalOkAllV2 f s := ⟨h.1, fun c e x hx => h.2 c e x hx.1⟩

end AeadNoLeaksMf2

end

open AeadNoLeaksBoringssl in
theorem solution :
    internalOkAllV2 "OPENSSL_malloc" (opensslMallocSpec (fr "OPENSSL_malloc") repC) ∧
      internalOkAllV2 "OPENSSL_free" (opensslFreeSpec (fr "OPENSSL_free") repC) :=
  ⟨AeadNoLeaksMf2.internalOkAllV2_of (AeadNoLeaksMf2.malloc_dev AeadNoLeaksBoringssl.internalOkAll_ERR_put_error),
    AeadNoLeaksMf2.free_dev⟩
