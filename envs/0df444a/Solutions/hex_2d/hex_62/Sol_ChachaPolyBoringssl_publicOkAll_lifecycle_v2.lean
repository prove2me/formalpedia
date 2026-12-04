-- Prove2me | solution 1 for ChachaPolyBoringssl.publicOkAll_lifecycle_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T16:40:17.514435+00:00
-- url     : https://prove2.me/submissions/b85a7101-002d-41ad-a96e-118e56f21312

import Definitions.hex_81.hex_20.Def_ChachaPolyBoringssl_AeadPlacedObj
import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_b3.hex_69.Thm_ChachaPolyBoringssl_internalOkAll_ERR_put_error_v2
import Theorems.hex_ed.hex_38.Thm_ChachaPolyBoringssl_internalOkAll_OPENSSL_malloc_free_v2

section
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

theorem Entails.trans {P Q R : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  SepProp.entails_iff.mpr fun h hp => SepProp.entails_iff.mp h2 h (SepProp.entails_iff.mp h1 h hp)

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
end

section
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
end

section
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
end

section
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
end

section
section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace ChachaPolyFw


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

end ChachaPolyFw

end
end

section
section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace ChachaPolyFw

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

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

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

/-- One instruction whose result is already stated as an equation. -/
theorem Reach.step {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg (he ▸ h)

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

end ChachaPolyFw

end
end

section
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

namespace ChachaPolyFw

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2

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

theorem cpuOk (h : EnvOk cpu env ex) : CpuOk cpu := h.1
theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1
theorem linkOk (h : EnvOk cpu env ex) : Link.PlacedLib.LinkOk bsslAeadLib env.pl ex := h.2.2.1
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

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end ChachaPolyFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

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

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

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

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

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

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end ChachaPolyFw

end
end

section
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

namespace ChachaPolyFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2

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

end ChachaPolyFw

end
end

section
section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

open Arm64 Arm64.Obj

/-- The `n` little-endian bytes of `v`. -/
def leBytes {w : Nat} (n : Nat) (v : BitVec w) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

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
    {F : SepProp} (hs : m ⊨ ChachaPolyBoringsslV2.bytesIn ro a bs ∗ F) : Readable m a bs := by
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

theorem read8_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (j : Nat) (hj : j < bs.length) : m.read8 (a + BitVec.ofNat 64 j) = bs[j] := (h j hj).1

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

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

end ChachaPolyFw

end
end

section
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

namespace ChachaPolyFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 VerifiedLibraries.Musl

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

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

/-- `codeOkAll` from runs reaching a normal return. -/
theorem codeOkAll_of {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec :=
  codeOkAll_of' fun cpu env ex x R s0 he =>
    Reach.mono (h cpu env ex x R s0 he) fun _ hd => outcome_of_done hd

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

theorem publicOkAll_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hexp : name ∈ bsslAeadLib.exports)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOkAll (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    publicOkAll name spec :=
  ⟨hexp, internalOkAll_of off hsym hmem h⟩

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

theorem memset_hook (h : HooksOk env ex) : HookSat ex "memset" cryptoMemsetSpec := h.1

end

theorem extern_memset : "memset" ∈ bsslAeadText.externs := by rw [text_externs]; decide

end ChachaPolyFw

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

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

end ChachaPolyFw

end
end

section
section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open ChachaPolyFw (P)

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
end

section
section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open ChachaPolyFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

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
  have _ := (@ChachaPolyFw.lo, @ChachaPolyFw.hi, @ChachaPolyFw.pm, @ChachaPolyFw.revD)
  have _ := @ChachaPolyFw.trunc64_eq_lo
  have _ := @ChachaPolyFw.ext8_eq
  have _ := @ChachaPolyFw.lo_append
  have _ := @ChachaPolyFw.hi_append
  have _ := @ChachaPolyFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort

end
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open ChachaPolyFw (lo hi revD lo_append hi_append)

/-- Byte `j` (little-endian) of `v`. -/
abbrev byte {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

theorem eq_of_bytes {w : Nat} {v u : BitVec w} (h : ∀ j, 8 * j < w → byte v j = byte u j) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byte, BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

end ChachaPolyPort

end
end

section
section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `ChachaPolyFw` (heap and separation-logic lemmas are in `Arm64`). -/

end
end

section
section
set_option autoImplicit false
namespace ChachaPolyApiFrozen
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

end ChachaPolyApiFrozen

end
end

section
section
/-! Shared pieces of the `aead.h` queries and life-cycle proofs. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

/-! ## Code -/

/-- The address of block offset `off`. -/
def A (pl : Placement) (off : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 off

theorem A4 (pl : Placement) (off : Nat) : A pl off + 4#64 = A pl (off + 4) := by
  unfold A; exact pc4 _ _

/-- A branch inside the block. -/
theorem Abr (pl : Placement) (off off' : Nat) (d : BitVec 64)
    (h : BitVec.ofNat 64 off + d = BitVec.ofNat 64 off') : A pl off + d = A pl off' := by
  unfold A; rw [BitVec.add_assoc, h]

/-- The state at block offset `off`. -/
abbrev St (pl : Placement) (s0 : State) (off : Nat) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  mkS s0 (A pl off) r sp ps m v

variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- One unrelocated instruction of the function whose code is the slice `W` at `F`. -/
theorem go (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  cases hw : W[i]? with
  | none => rw [hw] at hd; cases hd
  | some w =>
    rw [hw] at hd
    exact Reach.step hrun (fetch_slice hP hC S i off hw hoff hr hd) he h hg

/-- `bl`/`b` to a relocated target in the block or an external function. -/
theorem go_bl (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {re : RelocEntry} {tgt : BitVec 64}
    (hre : bsslAeadText.relocAt? off = some re) (hk : re.kind = .call26)
    (hb : bsslAeadText.b2bNext? re = none) (hnw : bsslAeadText.weakRefs.contains re.sym = false)
    (htg : bsslAeadText.target pl re = tgt)
    (h : Reach cpu (P pl ex) (mkS s0 tgt (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  have hwa : bsslAeadText.wordAt off = 0x94000000#32 := by
    rw [hoff, wordAt_of_slice S i hi]
    exact (List.getElem?_eq_some_iff.mp hw).2
  have hf := fetch_bl (ex := ex) hP hC hre hk hb hnw hwa
  rw [htg] at hf
  refine Reach.step hrun hf (ex_bl _) ?_
    (Gate.of_has (cpuHas_nil cpu) (by intro b hb; simp [Arm64.V2.baseReqs] at hb) (fun rt h => by cases h))
  have e : pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)) = tgt := by
    bv_omega
  have e2 : pl.base + BitVec.ofNat 64 off + 4#64 = A pl (off + 4) := A4 pl off
  show Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)))
    (upd r 30#5 (pl.base + BitVec.ofNat 64 off + 4#64)) sp ps m v) Q
  rw [e, e2]; exact h

theorem go_b (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {re : RelocEntry} {tgt : BitVec 64}
    (hre : bsslAeadText.relocAt? off = some re) (hk : re.kind = .jump26)
    (hb : bsslAeadText.b2bNext? re = none) (hnw : bsslAeadText.weakRefs.contains re.sym = false)
    (htg : bsslAeadText.target pl re = tgt)
    (h : Reach cpu (P pl ex) (mkS s0 tgt r sp ps m v) Q)
    (hw : W[i]? = some 0x14000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  have hwa : bsslAeadText.wordAt off = 0x14000000#32 := by
    rw [hoff, wordAt_of_slice S i hi]
    exact (List.getElem?_eq_some_iff.mp hw).2
  have hf := fetch_b (ex := ex) hP hC hre hk hb hnw hwa
  rw [htg] at hf
  refine Reach.step hrun hf (ex_b _) ?_
    (Gate.of_has (cpuHas_nil cpu) (by intro b hb; simp [Arm64.V2.baseReqs] at hb) (fun rt h => by cases h))
  have e : pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)) = tgt := by
    bv_omega
  show Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)))
    r sp ps m v) Q
  rw [e]; exact h

/-! ## Separation logic -/

theorem sat_left {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨h1, h2, hd, rfl, a, _⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, a, Heap.Matches.of_union_left hm⟩

theorem sat_right {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ Q :=
  sat_left (Satisfies.of_eq h (sepConj_comm _ _))

/-! ## Reading words -/

theorem leN_length (n v : Nat) : (leN n v).length = n := by simp [leN]

/-- Byte `j` of `leN 8 v`. -/
theorem leN8_byte (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (leN 8 v.toNat)[j]'(by rw [leN_length]; exact hj) = v.extractLsb' (8 * j) 8 := by
  simp only [leN, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

/-- Eight readable bytes spelling `v` give `read64 = v`. -/
theorem read64_leN {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (v : BitVec 64)
    (hb : (bs.drop off).take 8 = leN 8 v.toNat) :
    m.read64 (a + BitVec.ofNat 64 off) = v := by
  apply ChachaPolyPort.eq_of_bytes
  intro j hj
  have hj' : j < 8 := by omega
  show (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8
  rw [read64_of h off hn j hj', ← leN8_byte v j hj']
  have h1 : ((bs.drop off).take 8)[j]? = some (bs[off + j]'(by omega)) := by
    rw [List.getElem?_take, if_pos hj', List.getElem?_drop, List.getElem?_eq_getElem]
  rw [hb, List.getElem?_eq_getElem (by rw [leN_length]; exact hj')] at h1
  exact (Option.some.inj h1).symm

theorem canRead_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true :=
  canRead_slice h off n hn

/-! ## The method tables -/

def tableData : Kind → SymDataInfo
  | .chacha => bsslAeadData[0]'(by decide)
  | .xchacha => bsslAeadData[1]'(by decide)

/-- The bytes of `k`'s table under `pl`. -/
def tbytes (k : Kind) (pl : Placement) : List (BitVec 8) := bsslAeadLib.patchedData pl (tableData k)

theorem tableData_mem (k : Kind) : tableData k ∈ bsslAeadLib.data.filter (·.readOnly) := by
  cases k <;> simp [tableData, bsslAeadLib, bsslAeadData]

theorem tableData_addr (k : Kind) (pl : Placement) : pl.ρ (tableData k).sym = k.table pl := by
  cases k <;> rfl

theorem sat_sepAll_mem {α : Type} (f : α → SepProp) : ∀ (L : List α) (x : α), x ∈ L →
    ∀ (m : Memory) (R : SepProp), m ⊨ sepAll (L.map f) ∗ R → m ⊨ f x
  | [], _, h, _, _, _ => by cases h
  | [a], x, h, m, R, hm => by
    have : x = a := by simpa using h
    subst this
    exact sat_left hm
  | a :: b :: L, x, h, m, R, hm => by
    have hm' : m ⊨ f a ∗ (sepAll ((b :: L).map f) ∗ R) :=
      Satisfies.of_eq hm (by simp only [List.map_cons, sepAll, sepConj_assoc])
    rcases List.mem_cons.mp h with rfl | h
    · exact sat_left hm'
    · exact sat_sepAll_mem f (b :: L) x h m R (sat_right hm')

theorem table_readable {m : Memory} {pl : Placement} {R : SepProp} (k : Kind)
    (h : m ⊨ Lent pl ∗ R) : Readable m (k.table pl) (tbytes k pl) := by
  have h1 : m ⊨ roData pl ∗ (weakGot pl ∗ R) := Satisfies.of_eq h (by simp only [Lent, sepConj_assoc])
  unfold roData at h1
  have h2 := sat_sepAll_mem (fun d => pl.ρ d.sym ↦ᵣ bsslAeadLib.patchedData pl d) _ _
    (tableData_mem k) m _ h1
  rw [tableData_addr] at h2
  exact readable_of_ro (F := SepProp.emp) (Satisfies.of_eq h2 (sepConj_emp _).symm)

def initSym : String :=
  "_ZL27aead_chacha20_poly1305_initP15evp_aead_ctx_stPKhmm [crypto_cipher_e_chacha20poly1305_cc]"
def cleanupSym : String :=
  "_ZL30aead_chacha20_poly1305_cleanupP15evp_aead_ctx_st [crypto_cipher_e_chacha20poly1305_cc]"

theorem look_init : lookup initSym bsslAeadText.symbols = some 0x18 := by
  unfold bsslAeadText initSym; decide +kernel
theorem look_cleanup : lookup cleanupSym bsslAeadText.symbols = some 0x84 := by
  unfold bsslAeadText cleanupSym; decide +kernel

theorem resolve_init (pl : Placement) : bsslAeadLib.text.resolve pl initSym = A pl 0x18 := by
  rw [lib_text]; unfold CodeBlock.resolve; rw [look_init]; rfl
theorem resolve_cleanup (pl : Placement) : bsslAeadLib.text.resolve pl cleanupSym = A pl 0x84 := by
  rw [lib_text]; unfold CodeBlock.resolve; rw [look_cleanup]; rfl

/-- The facts about a table's bytes that the code reads. -/
structure TableFacts (k : Kind) (pl : Placement) (T : List (BitVec 8)) : Prop where
  len : T.length = 72
  b0 : T[0]? = some 32#8
  b1 : T[1]? = some (BitVec.ofNat 8 k.nonceLen)
  b2 : T[2]? = some 16#8
  b3 : T[3]? = some 16#8
  init : (T.drop 8).take 8 = leN 8 (A pl 0x18).toNat
  cleanup : (T.drop 24).take 8 = leN 8 (A pl 0x84).toNat
  initDir : (T.drop 16).take 8 = leN 8 (0#64).toNat
  getIv : (T.drop 56).take 8 = leN 8 (0#64).toNat
  tagLen : (T.drop 64).take 8 = leN 8 (0#64).toNat

theorem bytesLE8_eq_leN (v : BitVec 64) : bytesLE 8 v = leN 8 v.toNat := by
  apply List.ext_getElem
  · simp [bytesLE, leN]
  · intro i h1 h2
    have hi : i < 8 := by simpa [bytesLE] using h1
    rw [leN8_byte v i hi]
    simp only [bytesLE, List.getElem_map, List.getElem_range]

theorem put8 (p x q new : List (BitVec 8)) (n k : Nat) (hp : p.length = n) (hx : x.length = 8)
    (hk : k = n + 8) : (p ++ (x ++ q)).take n ++ new ++ (p ++ (x ++ q)).drop k = p ++ (new ++ q) := by
  subst hk hp
  rw [List.take_left, ← List.drop_drop, List.drop_left, List.drop_left' hx, List.append_assoc]

/-- The four `abs64` relocations of a method table. -/
theorem patched4 (pl : Placement) (d : SymDataInfo) (s1 s2 s3 s4 : String) (h z1 z2 : List (BitVec 8))
    (x1 x2 x3 x4 tl : List (BitVec 8))
    (hr : d.relocs = [{ off := 8, kind := .abs64, sym := s1 }, { off := 24, kind := .abs64, sym := s2 },
      { off := 40, kind := .abs64, sym := s3 }, { off := 48, kind := .abs64, sym := s4 }])
    (hz : d.zeroTail = 0)
    (hb : d.bytes = h ++ (x1 ++ (z1 ++ (x2 ++ (z2 ++ (x3 ++ (x4 ++ tl)))))))
    (l0 : h.length = 8) (l1 : x1.length = 8) (l2 : z1.length = 8) (l3 : x2.length = 8)
    (l4 : z2.length = 8) (l5 : x3.length = 8) (l6 : x4.length = 8) :
    bsslAeadLib.patchedData pl d =
      h ++ (bytesLE 8 (bsslAeadLib.text.resolve pl s1) ++ (z1 ++
        (bytesLE 8 (bsslAeadLib.text.resolve pl s2) ++ (z2 ++
        (bytesLE 8 (bsslAeadLib.text.resolve pl s3) ++
        (bytesLE 8 (bsslAeadLib.text.resolve pl s4) ++ tl)))))) := by
  have lb : ∀ v : BitVec 64, (bytesLE 8 v).length = 8 := fun v => by simp [bytesLE]
  have a0 : ∀ v : BitVec 64, addSignedAddr v 0 = v := fun v => by
    simp [addSignedAddr]
  simp only [PlacedLib.patchedData, hr, hz, hb, List.foldl_cons, List.foldl_nil,
    PlacedLib.patchDataReloc, a0, List.replicate_zero, List.append_nil]
  generalize e1 : bytesLE 8 (bsslAeadLib.text.resolve pl s1) = n1
  generalize e2 : bytesLE 8 (bsslAeadLib.text.resolve pl s2) = n2
  generalize e3 : bytesLE 8 (bsslAeadLib.text.resolve pl s3) = n3
  generalize e4 : bytesLE 8 (bsslAeadLib.text.resolve pl s4) = n4
  have m1 : n1.length = 8 := by rw [← e1]; exact lb _
  have m2 : n2.length = 8 := by rw [← e2]; exact lb _
  have m3 : n3.length = 8 := by rw [← e3]; exact lb _
  rw [put8 h x1 _ n1 8 16 l0 l1 rfl]
  have q2 := put8 (h ++ (n1 ++ z1)) x2 (z2 ++ (x3 ++ (x4 ++ tl))) n2 24 32 (by simp [l0, m1, l2]) l3 rfl
  simp only [List.append_assoc] at q2 ⊢
  rw [q2]
  have q3 := put8 (h ++ (n1 ++ (z1 ++ (n2 ++ z2)))) x3 (x4 ++ tl) n3 40 48 (by simp [l0, m1, l2, m2, l4]) l5 rfl
  simp only [List.append_assoc] at q3 ⊢
  rw [q3]
  have q4 := put8 (h ++ (n1 ++ (z1 ++ (n2 ++ (z2 ++ n3))))) x4 tl n4 48 56 (by simp [l0, m1, l2, m2, l4, m3]) l6 rfl
  simp only [List.append_assoc] at q4 ⊢
  rw [q4]

theorem tbytes_eq (k : Kind) (pl : Placement) : ∃ s o : BitVec 64,
    tbytes k pl = [32#8, BitVec.ofNat 8 k.nonceLen, 16#8, 16#8, 0#8, 0#8, 0#8, 0#8] ++
      leN 8 (A pl 0x18).toNat ++ zeros 8 ++ leN 8 (A pl 0x84).toNat ++ zeros 8 ++ leN 8 s.toNat ++
      leN 8 o.toNat ++ zeros 16 := by
  rw [← resolve_init, ← resolve_cleanup]
  simp only [← bytesLE8_eq_leN]
  cases k
  all_goals
    refine ⟨_, _, patched4 pl _ initSym cleanupSym _ _
      [_, _, _, _, 0#8, 0#8, 0#8, 0#8] (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16)
      rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl⟩
    rfl

theorem tableFacts (k : Kind) (pl : Placement) : TableFacts k pl (tbytes k pl) := by
  obtain ⟨s, o, e⟩ := tbytes_eq k pl
  rw [e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `ERR_put_error` -/

/-- A call of `ERR_put_error` (at `0x14bc`) with `w0 = 30`: the error `30:code` is pushed, or, on a
thread without an error state, the process may end for lack of memory. -/
theorem call_put {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) (e : BitVec 32)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (h0 : (r 0#5).truncate 32 = 30#32) (h2 : (r 2#5).truncate 32 ≠ 0#32)
    (he : (((r 0#5).truncate 32 <<< 24) ||| ((r 2#5).truncate 32 &&& 0xfff#32)) = e)
    (hm : m ⊨ libState repC env q ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ libPushed repC env q e ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x14bc) r sp ps m v) Q := by
  have hok := ChachaPolyBoringssl.internalOkAll_ERR_put_error_v2.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "ERR_put_error" = A env.pl 0x14bc := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hok : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x14bc)
      (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) := by
    rw [← hfn]; exact hok
  have hr0 : (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x0 = 30#32 := h0
  have hr2 : (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x2 = (r 2#5).truncate 32 := rfl
  have hfr : fr "ERR_put_error" = 4256 := rfl
  refine call_entry_gen (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) q hok
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => ChachaPolyApiFrozen.steps_cl h _ hC) ?_ ?_ ?_
  · refine Satisfies.of_eq (P := ⌜(mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x0 ≠ 2#32 ∨
        (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x2 ≠ 0#32⌝ ∗
        (libState repC env q ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)) ?_ ?_
    · rw [sat_pure_sep]
      exact ⟨Or.inl (by rw [hr0]; decide), hm⟩
    · simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
        sepConj_assoc, emp_sepConj]
  · intro sf hret hpost
    refine hcont sf hret (Satisfies.of_eq hpost ?_)
    have hp : packOf (mkS sb (A env.pl 0x14bc) r sp ps m v) = e := by
      unfold packOf; rw [hr0, hr2, ← he, h0]
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, hp, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · have ho' : sf.mem ⊨ ⌜q = none⌝ ∗ (SepProp.emp ∗ F) := ho
      rw [sat_pure_sep, emp_sepConj] at ho'
      exact hoom ho'.1 sf hs ho'.2

end ChachaPolyApi

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-! ## More instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

theorem ex_mov_wzr {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

/-! ## Relocations -/

theorem reloc_some {off : Nat} (h : (bsslAeadText.relocAt? off).isSome = true) :
    ∃ r, bsslAeadText.relocAt? off = some r := Option.isSome_iff_exists.mp h

/-- An `adrp xN; add xN, :lo12:` pair whose value is not used. -/
theorem go_adrp (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off : Nat) (n : BitVec 5) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {w1 w2 : BitVec 32}
    (h1 : (bsslAeadText.relocAt? off).isSome = true)
    (h2 : (bsslAeadText.relocAt? (off + 4)).isSome = true)
    (hg : bsslAeadText.relaxableAt off = true)
    (h : ∀ t : BitVec 64, Reach cpu (P pl ex) (St pl s0 (off + 8) (upd r n t) sp ps m v) Q)
    (hw1 : W[i]? = some w1 := by rfl) (hw2 : W[i + 1]? = some w2 := by rfl)
    (hrd : w1.extractLsb' 0 5 = n := by decide)
    (hoff : off = F + 4 * i := by omega) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨r1, e1⟩ := reloc_some h1
  obtain ⟨r2, e2⟩ := reloc_some h2
  obtain ⟨hi1, hv1⟩ := List.getElem?_eq_some_iff.mp hw1
  obtain ⟨hi2, hv2⟩ := List.getElem?_eq_some_iff.mp hw2
  have a1 : bsslAeadText.wordAt off = w1 := by rw [hoff, wordAt_of_slice S i hi1, hv1]
  have a2 : bsslAeadText.wordAt (off + 4) = w2 := by
    rw [show off + 4 = F + 4 * (i + 1) by omega, wordAt_of_slice S (i + 1) hi2, hv2]
  exact adrp_add hP e1 e2 hg a1 a2 hrd hrun hC (h _)

/-! ## Entry and return -/

theorem start {s0 : State} {off : Nat} (h : s0.pc = pl.base + BitVec.ofNat 64 off) :
    s0 = St pl s0 off s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs := by
  unfold St A
  rw [← h]; exact (mkS_self s0).symm

/-! ## Words and stack -/

theorem leN_leVal8 (l : List (BitVec 8)) (h : l.length = 8) : leVal l < 2 ^ 64 ∧ leN 8 (leVal l) = l := by
  match l, h with
  | [a, b, c, d, e, f, g, k], _ =>
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
    have he := e.isLt; have hf := f.isLt; have hg := g.isLt; have hk := k.isLt
    have hv : leVal [a, b, c, d, e, f, g, k] = a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 *
        (d.toNat + 256 * (e.toNat + 256 * (f.toNat + 256 * (g.toNat + 256 * k.toNat)))))) := by
      simp [leVal]
    refine ⟨by omega, ?_⟩
    have : ∀ n : Nat, leN 8 n = [BitVec.ofNat 8 n, BitVec.ofNat 8 (n / 256), BitVec.ofNat 8 (n / 65536),
        BitVec.ofNat 8 (n / 16777216), BitVec.ofNat 8 (n / 4294967296), BitVec.ofNat 8 (n / 1099511627776),
        BitVec.ofNat 8 (n / 281474976710656), BitVec.ofNat 8 (n / 72057594037927936)] := by
      intro n; simp [leN, List.range_succ]
    rw [this, hv]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega)

/-- Sixteen owned bytes as two 8-byte words. -/
theorem region16 (a : BitVec 64) :
    memRegion a 16 ⊢ ∃∗ u : BitVec 64, ∃∗ w : BitVec 64, (a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ w) := by
  have one : ∀ b : BitVec 64, memRegion b 8 ⊢ ∃∗ u : BitVec 64, (b ↦₆₄ u) := by
    intro b
    refine Entails.trans (memRegion_entails_bytes b 8 (by omega)) ?_
    refine SepProp.entails_iff.mpr fun h hh => ?_
    obtain ⟨bs, hh⟩ := SepProp.holds_sepExists_iff.mp hh
    rw [pure_sepConj_holds] at hh
    obtain ⟨hl, hh⟩ := hh
    obtain ⟨hlt, he⟩ := leN_leVal8 _ hl
    refine SepProp.holds_sepExists_iff.mpr ⟨BitVec.ofNat 64 (leVal bs), ?_⟩
    have hv : (BitVec.ofNat 64 (leVal bs)).toNat = leVal bs := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have : unpack64 (BitVec.ofNat 64 (leVal bs)) = bs := by
      rw [unpack64_eq_leBytes]
      refine Eq.trans ?_ he
      apply List.ext_getElem
      · rw [leBytes_length, leN_length]
      · intro i h1 h2
        have hi : i < 8 := by rwa [leBytes_length] at h1
        rw [leBytes_getElem]
        have := leN8_byte (BitVec.ofNat 64 (leVal bs)) i hi
        simp only [hv] at this ⊢
        exact this.symm
    rw [pointsTo64_eq_bytes, this]; exact hh
  refine Entails.trans (memRegion_split a 8 8 (by omega)) ?_
  refine Entails.trans (sepConj_mono (one _) (one _)) ?_
  refine SepProp.entails_iff.mpr fun h hh => ?_
  rw [sepExists_sepConj] at hh
  obtain ⟨u, hh⟩ := SepProp.holds_sepExists_iff.mp hh
  rw [sepConj_comm, sepExists_sepConj] at hh
  obtain ⟨w, hh⟩ := SepProp.holds_sepExists_iff.mp hh
  rw [sepConj_comm] at hh
  exact SepProp.holds_sepExists_iff.mpr ⟨u, SepProp.holds_sepExists_iff.mpr ⟨w, hh⟩⟩

theorem words16 (a u w : BitVec 64) : (a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ w) ⊢ memRegion a 16 := by
  rw [pointsTo64_eq_bytes, pointsTo64_eq_bytes,
    show a + 8#64 = a + BitVec.ofNat 64 (unpack64 u).length by simp,
    ← pointsToBytes_append]
  simpa using bytes_entails_memRegion a (unpack64 u ++ unpack64 w)

theorem sat_region16 {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 16 ∗ F) :
    ∃ u w : BitVec 64, m ⊨ (a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ w) ∗ F := by
  have h1 := sat_sep_mono h (region16 a)
  rw [sepExists_sepConj] at h1
  obtain ⟨u, h1⟩ := sat_sepExists.mp h1
  rw [sepExists_sepConj] at h1
  obtain ⟨w, h1⟩ := sat_sepExists.mp h1
  exact ⟨u, w, Satisfies.of_eq h1 (by simp only [sepConj_assoc])⟩

end ChachaPolyApi

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- A step that writes memory, keeping the code loaded. -/
theorem goC (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {pc' : BitVec 64} {r' : BitVec 5 → BitVec 64}
    {sp' : BitVec 64} {ps' : PState} {m' : Memory} {v' : BitVec 5 → BitVec 128}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) =
      mkS s0 pc' r' sp' ps' m' v')
    (h : (P pl ex).CodeLoaded m' → Reach cpu (P pl ex) (mkS s0 pc' r' sp' ps' m' v') Q)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  cases hw : W[i]? with
  | none => rw [hw] at hd; cases hd
  | some w =>
    rw [hw] at hd
    have hf := fetch_slice hP hC S i off hw hoff hr hd
    refine Reach.mkC hrun hC hf (fun hc => ?_) hg
    unfold St at he
    rw [he] at hc ⊢
    exact h hc

theorem align_sub (x : BitVec 64) (k : Nat) (hk : 16 ∣ k) (hk2 : k < 2 ^ 64) (h : x &&& 0b1111#64 = 0#64) :
    (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  have e : ∀ y : BitVec 64, y &&& 0b1111#64 = 0#64 ↔ y.toNat % 16 = 0 := by
    intro y
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    simp
  rw [e] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

end ChachaPolyApi

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- What the relocation at `off` is: its kind, symbol, addend and that it is not retargeted. -/
def relInfo (off : Nat) (k : RelocKind) : Option (Bool × String × Int × Bool) :=
  (bsslAeadText.relocAt? off).map fun r =>
    (decide (r.kind = k), r.sym, r.addend, (bsslAeadText.b2bNext? r).isNone)

theorem relInfo_elim {off : Nat} {k : RelocKind} {sym : String}
    (h : relInfo off k = some (true, sym, 0, true)) :
    ∃ r, bsslAeadText.relocAt? off = some r ∧ r.kind = k ∧ r.sym = sym ∧ r.addend = 0 ∧
      bsslAeadText.b2bNext? r = none := by
  unfold relInfo at h
  cases e : bsslAeadText.relocAt? off with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq,
      Option.isNone_iff_eq_none] at h
    exact ⟨r, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- `bl` to a function of the block at offset `o`. -/
theorem go_call (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off o : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .call26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = some o)
    (h : Reach cpu (P pl ex) (mkS s0 (A pl o) (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_bl hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_symbol hs ha hx) h hw hoff hi

/-- `bl` to an external function. -/
theorem go_hook (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .call26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = none)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.ρ sym) (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_bl hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_extern hs ha hx) h hw hoff hi

theorem go_tail (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off o : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .jump26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = some o)
    (h : Reach cpu (P pl ex) (mkS s0 (A pl o) r sp ps m v) Q)
    (hw : W[i]? = some 0x14000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_b hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_symbol hs ha hx) h hw hoff hi

theorem go_tail_hook (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .jump26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = none)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.ρ sym) r sp ps m v) Q)
    (hw : W[i]? = some 0x14000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_b hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_extern hs ha hx) h hw hoff hi

end ChachaPolyApi

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

/-- Writing two words into sixteen owned bytes (a `stp`). -/
theorem push2 {m : Memory} {a : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion a 16 ∗ F)
    (v w : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      ((m.write64 a v).write64 (a + 8#64) w) ⊨ ((a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) ∗ F) := by
  obtain ⟨u, u', h⟩ := sat_region16 hm
  have h' : m ⊨ ((a + 8#64) ↦₆₄ u') ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat64_read h).2.2, (sat64_read h').2.2, ?_⟩
  have h1 := sat64_write h v
  have h2 : (m.write64 a v) ⊨ ((a + 8#64) ↦₆₄ u') ∗ ((a ↦₆₄ v) ∗ F) := Satisfies.of_eq h1 (by ac_rfl)
  exact Satisfies.of_eq (sat64_write h2 w) (by ac_rfl)

/-- Reading two words back (an `ldp`). -/
theorem pop2 {m : Memory} {a v w : BitVec 64} {F : SepProp}
    (hm : m ⊨ (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.read64 (a + 8#64) = w ∧
      m.canRead (a + 8#64) 8 = true := by
  have h' : m ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ v) ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  exact ⟨(sat64_read hm).1, (sat64_read hm).2.1, (sat64_read h').1, (sat64_read h').2.1⟩

theorem upd_low {r : BitVec 5 → BitVec 64} (i : BitVec 5) (x : BitVec 64) (k : BitVec 5)
    (h1 : 19 ≤ k.toNat) (hi : i.toNat < 19 := by decide) : upd r i x k = r k := by
  have : k ≠ i := by rintro rfl; omega
  exact upd_ne r x this

theorem unpack64_leN (v : BitVec 64) : unpack64 v = leN 8 v.toNat := by
  apply List.ext_getElem
  · rw [unpack64_length, leN_length]
  · intro i h1 h2
    have hi : i < 8 := by simpa using h1
    rw [unpack64_getElem v i hi, leN8_byte v i hi]

theorem mkS_of_ret {p : Program} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} {sf : State} (h : Ret p r sp v sf) {pc : BitVec 64}
    (hpc : r 30#5 = pc) : mkS sf pc sf.regs.regs sp sf.pstate sf.mem sf.vregs.regs = sf := by
  conv => rhs; rw [← mkS_self sf]
  rw [h.pc, h.sp, hpc]

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov_xzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd]

end exec

end ChachaPolyApi

end
end

section
section
/-! `include/openssl/aead.h`, the queries. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

/-! ## The getters -/

/-! ## The length queries -/

/-! ## `EVP_AEAD_CTX_aead` -/

end ChachaPolyApi

end
end

section
section
/-! `EVP_AEAD_CTX_get_iv` and `EVP_AEAD_CTX_tag_len`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

/-! ## `EVP_AEAD_CTX_get_iv` -/

/-! ## `EVP_AEAD_CTX_tag_len` -/

end ChachaPolyApi

end
end

section
section
/-! The ChaCha20-Poly1305 `init` method (`aead_chacha20_poly1305_init`, shared by both AEADs). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldpq_gpr (a b n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canRead (r n + off) 16 = true) (h2 : m.canRead (r n + off + 16#64) 16 = true) :
    execInstWithSvc svc (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd v a (m.read128 (r n + off))) b (m.read128 (r n + off + 16#64))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, h1, h2]

theorem ex_sturq (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canWrite (r n + off) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.UnscaledOffset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write128 (r n + off) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hn, hc]

theorem ex_cbz32 (z : Bool) (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 z (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (decide ((r t).truncate 32 = 0#32)) != z then pc + off else pc + 4#64) r sp ps m v := by
  have e : BitVec.setWidth 64 (BitVec.setWidth 32 (r t)) = 0#64 ↔ BitVec.setWidth 32 (r t) = 0#32 := by
    generalize BitVec.setWidth 32 (r t) = w
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; have := w.isLt; omega)
    · rintro rfl; rfl
  by_cases h : (r t).truncate 32 = 0#32 <;> cases z <;>
    simp_all [execInstWithSvc, State.readReg, State.readReg32, BitVec.truncate_eq_setWidth]

end exec

/-- The context bytes the method leaves: the key and the tag length set. -/
def ctxKeyed (c kb : List (BitVec 8)) (tl : Nat) : List (BitVec 8) :=
  c.take 8 ++ kb ++ (c.drop 40).take 528 ++ [BitVec.ofNat 8 tl] ++ c.drop 569

theorem splice_keyed (c kb : List (BitVec 8)) (tl : Nat) (b : BitVec 8) (hc : c.length = 576)
    (hk : kb.length = 32) (hb : b = BitVec.ofNat 8 tl) :
    splice (splice (c.set 568 b) 24 (kb.drop 16)) 8 (kb.take 16) = ctxKeyed c kb tl := by
  subst hb
  apply List.ext_getElem
  · simp [splice, ctxKeyed, hc, hk]
  · intro i h1 h2
    have hi : i < 576 := by
      simp [ctxKeyed, hc, hk] at h2; omega
    simp only [splice, ctxKeyed, List.getElem_append, List.getElem_take, List.getElem_drop,
      List.getElem_set, List.length_append, List.length_take, List.length_drop, List.length_set,
      List.length_singleton, List.getElem_singleton, hc, hk]
    split_ifs <;> (try omega) <;> (try rfl) <;> (try (congr 1; omega))

theorem leBytes16_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    leBytes 16 (m.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  apply List.ext_getElem
  · rw [leBytes_length]; simp; omega
  · intro j h1 h2
    rw [leBytes_length] at h1
    rw [leBytes_getElem, read128_of h off hn j h1, List.getElem_take, List.getElem_drop]

theorem zext_trunc8 (n : Nat) : (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

def wMethod : List (BitVec 32) :=
  [0xf100007f#32, 0x52800208#32, 0x9a830108#32, 0xf100451f#32, 0x540001a3#32, 0xa9bf7bfd#32,
   0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800ea2#32, 0x528006e4#32,
   0x910003fd#32, 0x94000000#32, 0x2a1f03e0#32, 0xa8c17bfd#32, 0xd65f03c0#32, 0xf100805f#32,
   0x540000e1#32, 0xad400021#32, 0x3908e008#32, 0x3c818000#32, 0x3c808001#32, 0x52800020#32,
   0xd65f03c0#32, 0x2a1f03e0#32, 0xd65f03c0#32]

theorem sl_method : Slice 0x18 wMethod := by unfold Slice wMethod; decide +kernel

/-- The `init` method on a 32-byte key. -/
theorem init_method {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex) (q : ErrQ) {sb : State} (hrun : sb.status = .Running)
    {m : Memory} (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64)
    {ctx key : BitVec 64} {c kb : List (BitVec 8)} {ro : Bool} {tag : Nat} {F : SepProp}
    (r0 : r 0#5 = ctx) (r1 : r 1#5 = key) (r2 : r 2#5 = 32#64) (r3 : (r 3#5).toNat = tag)
    (hc : c.length = 576) (hk : kb.length = 32)
    (hm : m ⊨ (ctx ↦ₛ c) ∗ bytesIn ro key kb ∗ libState repC env q ∗
      memRegion (sp - 4272#64) 4272 ∗ Lent env.pl ∗ F)
    (hok : tag ≤ 16 → ∀ sf : State, Ret (P env.pl ex) r sp v sf → sf.regs.regs 0#5 = 1#64 →
      (sf.mem ⊨ (ctx ↦ₛ ctxKeyed c kb (effTagLen tag)) ∗ bytesIn ro key kb ∗ libState repC env q ∗
        memRegion (sp - 4272#64) 4272 ∗ Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q)
    (herr : 16 < tag → ∀ sf : State, Ret (P env.pl ex) r sp v sf → sf.regs.regs 0#5 = 0#64 →
      (sf.mem ⊨ (ctx ↦ₛ c) ∗ bytesIn ro key kb ∗ libPushed repC env q eTooLarge ∗
        memRegion (sp - 4272#64) 4272 ∗ Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q)
    (hoom : q = none → 16 < tag → ∀ sf : State, sf.status = .OutOfMemory →
      (sf.mem ⊨ (ctx ↦ₛ c) ∗ bytesIn ro key kb ∗ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x18) r sp ps m v) Q := by
  have hP := placeable hE
  have hfp : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (cpuOk hE).1
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact (cpuOk hE).2
      · cases hb
  have S := sl_method
  have h3 : r 3#5 = BitVec.ofNat 64 tag := by rw [← r3]; simp
  have htag : tag < 2 ^ 64 := r3 ▸ (r 3#5).isLt
  show Reach cpu (P env.pl ex) (St env.pl sb 0x18 r sp ps m v) Q
  refine go hP hrun hC S 0 _ (by rfl) (ex_cmp_imm 3#5 (by decide) 0#12) ?_
  rw [A4]
  refine go hP hrun hC S 1 _ (by rfl) (ex_movz32 8#5 (by decide) 16#16) ?_
  rw [A4]
  refine go hP hrun hC S 2 _ (by rfl)
    (ex_csel .EQ 8#5 8#5 3#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  have h8 : (if ConditionHolds .EQ (AddWithCarry64 (r 3#5) (~~~(BitVec.zeroExtend 64 0#12)) true).2 = true
      then BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 16#16)) else r 3#5) =
      BitVec.ofNat 64 (effTagLen tag) := by
    show (if ((AddWithCarry64 (r 3#5) (~~~(BitVec.zeroExtend 64 0#12)) true).2).z = true then _ else _) = _
    rw [res_eq]
    unfold effTagLen
    by_cases h0 : tag = 0
    · rw [if_pos h0, if_pos (by rw [h3, h0]; rfl)]; rfl
    · rw [if_neg h0, if_neg (by
        rw [h3, decide_eq_true_eq]
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth] at this
        omega), h3]
  simp only [upd_same, upd_ne _ _ (show (3#5 : BitVec 5) ≠ 8#5 by decide)]
  rw [h8]
  have htl : effTagLen tag < 2 ^ 64 := by unfold effTagLen; split <;> omega
  have htl16 : effTagLen tag < 17 ↔ tag ≤ 16 := by unfold effTagLen; split <;> omega
  refine go hP hrun hC S 3 _ (by rfl) (ex_cmp_imm 8#5 (by decide) 17#12) ?_
  rw [A4]
  simp only [upd_same]
  refine go hP hrun hC S 4 _ (by rfl) (ex_bcond .CC 0x34#64) ?_
  have hcc : ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 (effTagLen tag))
      (~~~(BitVec.zeroExtend 64 17#12)) true).2 = decide (tag ≤ 16) := by
    show (!((AddWithCarry64 _ _ true).2.c)) = _
    rw [c_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl,
      show (BitVec.zeroExtend 64 17#12).toNat = 17 from rfl, ← decide_not]
    exact decide_eq_decide.mpr (by rw [← htl16]; omega)
  rw [hcc]
  by_cases ht : tag ≤ 16
  · rw [if_pos (by simpa using ht), Abr env.pl (0x18 + 4 + 4 + 4 + 4) 0x5c 0x34#64 (by decide)]
    refine go hP hrun hC S 17 _ (by rfl) (ex_cmp_imm 2#5 (by decide) 32#12) ?_
    rw [A4]
    refine go hP hrun hC S 18 _ (by rfl) (ex_bcond .NE 0x1c#64) ?_
    rw [if_neg (by
      have e2 : ∀ x y : BitVec 64, upd (upd r 8#5 x) 8#5 y 2#5 = 32#64 := by
        intro x y; simp [upd, r2]
      rw [e2]; decide)]
    rw [A4]
    have hR : Readable m key kb := readable_of_bytesIn
      (show m ⊨ bytesIn ro key kb ∗ ((ctx ↦ₛ c) ∗ libState repC env q ∗
        memRegion (sp - 4272#64) 4272 ∗ Lent env.pl ∗ F) from Satisfies.of_eq hm (by ac_rfl))
    have k0 : key + BitVec.ofNat 64 0 = key := by simp
    have k16 : key + BitVec.ofNat 64 16 = key + 0#64 + 16#64 := by simp
    have c1 : m.canRead (key + 0#64) 16 = true := canRead_at hR 0 16 (by omega)
    have c2 : m.canRead (key + 0#64 + 16#64) 16 = true := by
      rw [← k16]; exact canRead_at hR 16 16 (by omega)
    have e1 : ∀ x y : BitVec 64, upd (upd r 8#5 x) 8#5 y 1#5 = key := by
      intro x y; simp [upd, r1]
    have e0 : ∀ x y : BitVec 64, upd (upd r 8#5 x) 8#5 y 0#5 = ctx := by
      intro x y; simp [upd, r0]
    refine go hP hrun hC S 19 _ (by rfl)
      (ex_ldpq_gpr 1#5 0#5 1#5 (by decide) 0#64 (by rw [e1]; exact c1) (by rw [e1]; exact c2)) ?_ (hg := Gate.of_has hfp (by decide +kernel) (fun rt h => by cases h))
    rw [A4, e1]
    generalize hq1 : m.read128 (key + 0#64) = q1
    generalize hq0 : m.read128 (key + 0#64 + 16#64) = q0
    have l1 : leBytes 16 q1 = kb.take 16 := by
      rw [← hq1, show key + 0#64 = key + BitVec.ofNat 64 0 by simp, leBytes16_of hR 0 (by omega)]
      simp
    have l0 : leBytes 16 q0 = kb.drop 16 := by
      rw [← hq0, ← k16, leBytes16_of hR 16 (by omega), List.take_of_length_le (by simp; omega)]
    -- the tag length byte
    have hm1 : m ⊨ (ctx ↦ₛ c) ∗ (bytesIn ro key kb ∗ libState repC env q ∗
        memRegion (sp - 4272#64) 4272 ∗ Lent env.pl ∗ F) := hm
    have w568 : ctx + BitVec.ofNat 64 568 = ctx + 0x238#64 := rfl
    have cw1 : m.canWrite (ctx + 0x238#64) 1 = true := by
      refine canWrite_of fun i hi => ?_
      obtain rfl : i = 0 := by omega
      rw [← w568]
      simpa using (sat_bytes_read hm1 568 (by omega)).2.1
    have m2 := sat_bytes_write hm1 568 (by omega) (BitVec.ofNat 8 (effTagLen tag))
    rw [w568] at m2
    refine goC hP hrun hC S 20 _ (by rfl)
      (ex_strb_off 8#5 0#5 (by decide) (by decide) 0x238#64 (by rw [e0]; exact cw1)) (fun hC1 => ?_)
    rw [e0, upd_same, zext_trunc8] at hC1 ⊢
    rw [A4]
    generalize m.write8 (ctx + 0x238#64) (BitVec.ofNat 8 (effTagLen tag)) = m1 at m2 hC1 ⊢
    have len2 : (c.set 568 (BitVec.ofNat 8 (effTagLen tag))).length = 576 := by simp [hc]
    obtain ⟨cw2, m3⟩ := sat_write128 m2 24 (by omega) q0
    have w24 : ctx + BitVec.ofNat 64 24 = ctx + 0x18#64 := rfl
    rw [w24] at cw2 m3
    refine goC hP hrun hC1 S 21 _ (by rfl)
      (ex_sturq 0#5 0#5 (by decide) 0x18#64 (by rw [e0]; exact cw2)) (fun hC2 => ?_) (hg := Gate.of_has hfp (by decide +kernel) (fun rt h => by cases h))
    rw [e0, upd_same] at hC2 ⊢
    rw [A4]
    generalize m1.write128 (ctx + 0x18#64) q0 = m2' at m3 hC2 ⊢
    rw [l0] at m3
    have len3 : (splice (c.set 568 (BitVec.ofNat 8 (effTagLen tag))) 24 (kb.drop 16)).length = 576 := by
      rw [splice_length _ _ _ (by simp [hc, hk]), len2]
    obtain ⟨cw3, m4⟩ := sat_write128 m3 8 (by omega) q1
    have w8' : ctx + BitVec.ofNat 64 8 = ctx + 0x8#64 := rfl
    rw [w8'] at cw3 m4
    refine goC hP hrun hC2 S 22 _ (by rfl)
      (ex_sturq 1#5 0#5 (by decide) 0x8#64 (by rw [e0]; exact cw3)) (fun hC3 => ?_) (hg := Gate.of_has hfp (by decide +kernel) (fun rt h => by cases h))
    have v1 : upd (upd v 1#5 q1) 0#5 q0 1#5 = q1 := by simp [upd]
    rw [e0, v1] at hC3 ⊢
    rw [A4]
    generalize m2'.write128 (ctx + 0x8#64) q1 = m3' at m4 hC3 ⊢
    rw [l1, splice_keyed c kb (effTagLen tag) _ hc hk rfl] at m4
    refine go hP hrun hC3 S 23 _ (by rfl) (ex_movz32 0#5 (by decide) 1#16) ?_
    rw [A4]
    refine go hP hrun hC3 S 24 _ (by rfl) ex_ret ?_
    refine hok ht _ ?_ (by simp [mkS, upd]) (Satisfies.of_eq m4 rfl)
    refine ⟨hrun, ?_, rfl, ?_, ?_, hC3⟩
    · simp [mkS_pc, upd]
    · intro j h1 h2
      show upd _ 0#5 _ j = r j
      rw [upd_low 0#5 _ j h1, upd_low 8#5 _ j h1, upd_low 8#5 _ j h1]
    · intro j h1 h2
      have n0 : j ≠ 0#5 := by rintro rfl; simp at h1
      have n1 : j ≠ 1#5 := by rintro rfl; simp at h1
      show (upd (upd v 1#5 q1) 0#5 q0 j).truncate 64 = _
      rw [upd_ne _ _ n0, upd_ne _ _ n1]
  · rw [if_neg (by simpa using ht), A4]
    have ht' : 16 < tag := by omega
    have hsplit : memRegion (sp - 4272#64) 4272 ⊢
        memRegion (sp - 4272#64) 4256 ∗ memRegion (sp - 16#64) 16 := by
      have := memRegion_split (sp - 4272#64) 4256 16 (by omega)
      rwa [show sp - 4272#64 + BitVec.ofNat 64 4256 = sp - 16#64 by bv_omega] at this
    have hm2 : m ⊨ memRegion (sp - 4272#64) 4272 ∗ ((ctx ↦ₛ c) ∗ bytesIn ro key kb ∗
        libState repC env q ∗ Lent env.pl ∗ F) := Satisfies.of_eq hm (by ac_rfl)
    have hm3 := sat_sep_mono hm2 hsplit
    have hm4 : m ⊨ memRegion (sp - 16#64) 16 ∗ (memRegion (sp - 4272#64) 4256 ∗ (ctx ↦ₛ c) ∗
        bytesIn ro key kb ∗ libState repC env q ∗ Lent env.pl ∗ F) := Satisfies.of_eq hm3 (by ac_rfl)
    have hsp : sp + 0xfffffffffffffff0#64 = sp - 16#64 := by bv_omega
    have hal' : (sp - 16#64) &&& 0b1111#64 = 0#64 := align_sub _ 16 (by decide) (by decide) hal
    obtain ⟨w1, w2, m5⟩ := push2 hm4 (r 29#5) (r 30#5)
    have r29 : ∀ x y : BitVec 64, upd (upd r 8#5 x) 8#5 y 29#5 = r 29#5 := by intro x y; simp [upd]
    have r30 : ∀ x y : BitVec 64, upd (upd r 8#5 x) 8#5 y 30#5 = r 30#5 := by intro x y; simp [upd]
    refine goC hP hrun hC S 5 _ (by rfl)
      (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xfffffffffffffff0#64 hal
        (by rw [hsp]; exact w1) (by rw [hsp]; exact w2)) (fun hC1 => ?_)
    rw [hsp, r29, r30] at hC1 ⊢
    rw [A4]
    generalize (m.write64 (sp - 16#64) (r 29#5)).write64 (sp - 16#64 + 8#64) (r 30#5) = M at m5 hC1 ⊢
    refine go_adrp hP hrun hC1 S 6 _ 3#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      fun t => ?_
    refine go hP hrun hC1 S 8 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
    rw [A4]
    refine go hP hrun hC1 S 9 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
    rw [A4]
    refine go hP hrun hC1 S 10 _ (by rfl) (ex_movz32 2#5 (by decide) 0x75#16) ?_
    rw [A4]
    refine go hP hrun hC1 S 11 _ (by rfl) (ex_movz32 4#5 (by decide) 0x37#16) ?_
    rw [A4]
    refine go hP hrun hC1 S 12 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
    rw [A4]
    refine go_call hP hrun hC1 S 13 0x4c 0x14bc "ERR_put_error" (by decide +kernel)
      (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
    have hsp2 : sp - 16#64 - 4256#64 = sp - 4272#64 := by bv_omega
    refine call_put hE q eTooLarge
      (((sp - 16#64) ↦₆₄ r 29#5) ∗ ((sp - 16#64 + 8#64) ↦₆₄ r 30#5) ∗ (ctx ↦ₛ c) ∗
        bytesIn ro key kb ∗ F)
      hrun hal' hC1 (by simp [upd]) (by simp [upd]) (by simp [upd]; decide) ?_ ?_ ?_
    · rw [hsp2]
      exact Satisfies.of_eq m5 (by ac_rfl)
    · intro sf hret hpost
      rw [hsp2] at hpost
      have hrunf := hret.running
      have hCf := hret.code
      refine Reach.congr (mkS_of_ret hret (pc := A env.pl (0x4c + 4)) (upd_same _ _ _)) ?_
      obtain ⟨v29, c29, v30, c30⟩ := pop2 (show sf.mem ⊨ ((sp - 16#64) ↦₆₄ r 29#5) ∗
        ((sp - 16#64 + 8#64) ↦₆₄ r 30#5) ∗ (libPushed repC env q eTooLarge ∗
          memRegion (sp - 4272#64) 4256 ∗ Lent env.pl ∗ (ctx ↦ₛ c) ∗ bytesIn ro key kb ∗ F) from
        Satisfies.of_eq hpost (by ac_rfl))
      refine go hP hrunf hCf S 14 _ (by rfl) (ex_mov_wzr 0#5 (by decide)) ?_
      rw [A4]
      refine go hP hrunf hCf S 15 _ (by rfl)
        (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x10#64 hal' c29 c30) ?_
      rw [A4, v29, v30]
      refine go hP hrunf hCf S 16 _ (by rfl) ex_ret ?_
      have hspb : sp - 16#64 + 16#64 = sp := by bv_omega
      rw [hspb, show ∀ f : BitVec 5 → BitVec 64, upd f 30#5 (r 30#5) 30#5 = r 30#5 from
        fun f => upd_same _ _ _]
      refine herr ht' _ ?_ (by simp [mkS, upd]) ?_
      · refine ⟨hrunf, rfl, rfl, ?_, fun j h1 h2 => hret.vkept j h1 h2, hCf⟩
        intro j h1 h2
        show upd (upd (upd sf.regs.regs 0#5 0#64) 29#5 (r 29#5)) 30#5 (r 30#5) j = r j
        by_cases e29' : j = 29#5
        · subst e29'; simp [upd]
        have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
        rw [upd_ne _ _ n30, upd_ne _ _ e29', upd_low 0#5 _ j h1, hret.kept j h1 h2,
          upd_ne _ _ n30, upd_ne _ _ e29', upd_low 4#5 _ j h1, upd_low 2#5 _ j h1,
          upd_low 1#5 _ j h1, upd_low 0#5 _ j h1, upd_low 3#5 _ j h1, upd_low 8#5 _ j h1,
          upd_low 8#5 _ j h1]
      · have hjoin : (((sp - 16#64) ↦₆₄ r 29#5) ∗ ((sp - 16#64 + 8#64) ↦₆₄ r 30#5)) ∗
              memRegion (sp - 4272#64) 4256 ⊢ memRegion (sp - 4272#64) 4272 := by
          refine Entails.trans (sepConj_mono (words16 _ _ _) (Entails.refl _)) ?_
          rw [sepConj_comm]
          exact memRegion_merge (sp - 4272#64) (sp - 16#64) 4256 16 (by bv_omega) (by omega) (by omega)
        have hp := sat_sep_mono (show sf.mem ⊨ ((((sp - 16#64) ↦₆₄ r 29#5) ∗
            ((sp - 16#64 + 8#64) ↦₆₄ r 30#5)) ∗ memRegion (sp - 4272#64) 4256) ∗
            (libPushed repC env q eTooLarge ∗ Lent env.pl ∗ (ctx ↦ₛ c) ∗ bytesIn ro key kb ∗ F) from
          Satisfies.of_eq hpost (by ac_rfl)) hjoin
        exact Satisfies.of_eq hp (by ac_rfl)
    · intro hq sf hs hF
      exact hoom hq ht' sf hs (sat_right (sat_right (show sf.mem ⊨ ((sp - 16#64) ↦₆₄ r 29#5) ∗
        ((sp - 16#64 + 8#64) ↦₆₄ r 30#5) ∗ ((ctx ↦ₛ c) ∗ bytesIn ro key kb ∗ F) from hF)))

end ChachaPolyApi

end
end

section
section
/-! `EVP_AEAD_CTX_init` and `EVP_AEAD_CTX_init_with_direction`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem flatMapW_drop (W : List (BitVec 32)) (n : Nat) :
    (W.flatMap bytesOfWordLE).drop (4 * n) = (W.drop n).flatMap bytesOfWordLE := by
  induction W generalizing n with
  | nil => simp
  | cons w W ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h4 : (bytesOfWordLE w).length = 4 := rfl
      rw [List.flatMap_cons, List.drop_succ_cons, List.drop_append, h4,
        List.drop_of_length_le (by omega), List.nil_append, ← ih n,
        show 4 * (n + 1) - 4 = 4 * n by omega]

/-- A suffix of a checked code slice. -/
theorem sliceDrop {F : Nat} {W : List (BitVec 32)} (n : Nat) (S : Slice F W) :
    Slice (F + 4 * n) (W.drop n) := by
  unfold Slice at S ⊢
  rw [← flatMapW_drop, ← S, ← List.drop_drop, List.drop_take, List.length_drop,
    Nat.mul_sub_left_distrib]

/-- The registers after the epilogue shared by the 32-byte frames of `x29, x30, x19`. -/
abbrev popped (r : BitVec 5 → BitVec 64) (a19 a29 a30 : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd r 19#5 a19) 29#5 a29) 30#5 a30

/-- `ldr x19, [sp, #16]; ldp x29, x30, [sp], #32`. -/
theorem epi2 (hP : bsslAeadLib.Placeable env.pl) {s1 : State} (hrun : s1.status = .Running)
    {M : Memory} (hC : (P env.pl ex).CodeLoaded M) {F : Nat}
    (S : Slice F [0xf9400bf3#32, 0xa8c27bfd#32]) (hF : F % 4 = 0 ∧ F + 8 ≤ 28888)
    (h0 : bsslAeadText.relocAt? F = none) (h4 : bsslAeadText.relocAt? (F + 4) = none)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64) {a29 a30 a19 : BitVec 64} {G : SepProp}
    (hm : M ⊨ (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a19) ∗ G)
    (h : Reach cpu (P env.pl ex) (St env.pl s1 (F + 4 + 4) (popped r a19 a29 a30) (sp + 32#64) ps M v) Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 F r sp ps M v) Q := by
  obtain ⟨v29, c29, v30, c30⟩ := pop2 hm
  obtain ⟨v19, c19, -⟩ := sat64_read (show M ⊨ ((sp + 16#64) ↦₆₄ a19) ∗ ((sp ↦₆₄ a29) ∗
    ((sp + 8#64) ↦₆₄ a30) ∗ G) from Satisfies.of_eq hm (by ac_rfl))
  refine go hP hrun hC S 0 _ (by rfl) (ex_ldr64_sp 19#5 (by decide) 16#64 hal c19) ?_
    (by omega) h0
  rw [A4, v19]
  refine go hP hrun hC S 1 _ (by rfl)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x20#64 hal c29 c30) ?_ (by omega) h4
  rw [A4, v29, v30]
  exact h

/-- `ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret`. -/
theorem epi3 (hP : bsslAeadLib.Placeable env.pl) {s1 : State} (hrun : s1.status = .Running)
    {M : Memory} (hC : (P env.pl ex).CodeLoaded M) {F : Nat}
    (S : Slice F [0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32]) (hF : F % 4 = 0 ∧ F + 12 ≤ 28888)
    (h0 : bsslAeadText.relocAt? F = none) (h4 : bsslAeadText.relocAt? (F + 4) = none)
    (h8 : bsslAeadText.relocAt? (F + 8) = none)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64) {a29 a30 a19 : BitVec 64} {G : SepProp}
    (hm : M ⊨ (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a19) ∗ G)
    (h : Q (mkS s1 a30 (popped r a19 a29 a30) (sp + 32#64) ps M v)) :
    Reach cpu (P env.pl ex) (St env.pl s1 F r sp ps M v) Q := by
  obtain ⟨v29, c29, v30, c30⟩ := pop2 hm
  obtain ⟨v19, c19, -⟩ := sat64_read (show M ⊨ ((sp + 16#64) ↦₆₄ a19) ∗ ((sp ↦₆₄ a29) ∗
    ((sp + 8#64) ↦₆₄ a30) ∗ G) from Satisfies.of_eq hm (by ac_rfl))
  refine go hP hrun hC S 0 _ (by rfl) (ex_ldr64_sp 19#5 (by decide) 16#64 hal c19) ?_
    (by omega) h0
  rw [A4, v19]
  refine go hP hrun hC S 1 _ (by rfl)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x20#64 hal c29 c30) ?_ (by omega) h4
  rw [A4, v29, v30]
  refine go hP hrun hC S 2 _ (by rfl) ex_ret ?_ (by omega) h8
  rw [show upd (upd (upd r 19#5 a19) 29#5 a29) 30#5 a30 30#5 = a30 from upd_same _ _ _]
  exact Reach.done h

/-- `mov w0, wzr; str xzr, [x19]` and the epilogue. -/
theorem fail_tail (hP : bsslAeadLib.Placeable env.pl) {s1 : State} (hrun : s1.status = .Running)
    {M : Memory} (hC : (P env.pl ex).CodeLoaded M) {F : Nat}
    (S : Slice F [0x2a1f03e0#32, 0xf900027f#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32])
    (hF : F % 4 = 0 ∧ F + 20 ≤ 28888)
    (h0 : bsslAeadText.relocAt? F = none) (h4 : bsslAeadText.relocAt? (F + 4) = none)
    (h8 : bsslAeadText.relocAt? (F + 8) = none) (h12 : bsslAeadText.relocAt? (F + 12) = none)
    (h16 : bsslAeadText.relocAt? (F + 16) = none)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64) {ctx a29 a30 a19 : BitVec 64}
    {c : List (BitVec 8)} {G : SepProp} (hc : 8 ≤ c.length) (r19 : r 19#5 = ctx)
    (hm : M ⊨ (ctx ↦ₛ c) ∗ (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a19) ∗ G)
    (h : ∀ M' : Memory, (M' ⊨ (ctx ↦ₛ splice c 0 (unpack64 0#64)) ∗ (sp ↦₆₄ a29) ∗
        ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a19) ∗ G) →
      Q (mkS s1 a30 (popped (upd r 0#5 0#64) a19 a29 a30) (sp + 32#64) ps M' v)) :
    Reach cpu (P env.pl ex) (St env.pl s1 F r sp ps M v) Q := by
  refine go hP hrun hC S 0 _ (by rfl) (ex_mov_wzr 0#5 (by decide)) ?_ (by omega) h0
  rw [A4]
  obtain ⟨cw, m1⟩ := sat_write64' hm 0 (by omega) 0#64
  have z : ctx + BitVec.ofNat 64 0 = ctx := by simp
  rw [z] at cw m1
  have z1 : upd r 0#5 0#64 19#5 + 0#64 = ctx := by simp [upd, r19]
  refine goC hP hrun hC S 1 _ (by rfl)
    (ex_str64_xzr 19#5 (by decide) 0#64 (by rw [z1]; exact cw)) (fun hC' => ?_) (by omega) h4
  rw [z1] at hC' ⊢
  rw [A4]
  generalize M.write64 ctx 0#64 = M' at m1 hC' ⊢
  refine epi3 hP hrun hC' (F := F + 4 + 4) ?_ (by omega) h8 h12 h16 hal
    (show M' ⊨ (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a19) ∗
      ((ctx ↦ₛ splice c 0 (unpack64 0#64)) ∗ G) from Satisfies.of_eq m1 (by ac_rfl)) (h M' m1)
  exact sliceDrop 2 S

/-- The unsupported-key-size block: push the error, clear the `aead` pointer, return 0. -/
theorem key_err (hE : EnvOk cpu env ex) (q : ErrQ) {s1 : State} (hrun : s1.status = .Running)
    {M : Memory} (hC : (P env.pl ex).CodeLoaded M) {F : Nat}
    (S : Slice F [0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800f02#32,
      0x52800ae4#32, 0x94000000#32, 0x2a1f03e0#32, 0xf900027f#32, 0xf9400bf3#32, 0xa8c27bfd#32,
      0xd65f03c0#32])
    (hF : F % 4 = 0 ∧ F + 48 ≤ 28888)
    (a1 : (bsslAeadText.relocAt? F).isSome = true) (a2 : (bsslAeadText.relocAt? (F + 4)).isSome = true)
    (a3 : bsslAeadText.relaxableAt F = true)
    (hr : ∀ i, i < 12 → i ≠ 0 → i ≠ 1 → i ≠ 6 → bsslAeadText.relocAt? (F + 4 * i) = none)
    (hcall : relInfo (F + 24) .call26 = some (true, "ERR_put_error", 0, true))
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64) {ctx a29 a30 a19 : BitVec 64}
    {c : List (BitVec 8)} {G : SepProp} (hc : 8 ≤ c.length) (r19 : r 19#5 = ctx)
    (hm : M ⊨ libState repC env q ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗
      (ctx ↦ₛ c) ∗ (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a19) ∗ G)
    (h : ∀ (sf : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (v' : BitVec 5 → BitVec 128)
        (M' : Memory), sf.status = .Running →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = r k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v' k).truncate 64 = (v k).truncate 64) →
      r' 0#5 = 0#64 →
      (M' ⊨ libPushed repC env q eUnsupportedKeySize ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗
        (ctx ↦ₛ splice c 0 (unpack64 0#64)) ∗ (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗
        ((sp + 16#64) ↦₆₄ a19) ∗ G) →
      Q (mkS sf a30 (popped r' a19 a29 a30) (sp + 32#64) ps' M' v'))
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory →
      (sf.mem ⊨ (ctx ↦ₛ c) ∗ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 F r sp ps M v) Q := by
  have hP := placeable hE
  refine go_adrp hP hrun hC S 0 _ 3#5 a1 a2 a3 fun t => ?_
  refine go hP hrun hC S 2 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_ (by omega)
    (hr 2 (by omega) (by omega) (by omega) (by omega))
  rw [A4]
  refine go hP hrun hC S 3 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_ (by omega)
    (hr 3 (by omega) (by omega) (by omega) (by omega))
  rw [A4]
  refine go hP hrun hC S 4 _ (by rfl) (ex_movz32 2#5 (by decide) 0x78#16) ?_ (by omega)
    (hr 4 (by omega) (by omega) (by omega) (by omega))
  rw [A4]
  refine go hP hrun hC S 5 _ (by rfl) (ex_movz32 4#5 (by decide) 0x57#16) ?_ (by omega)
    (hr 5 (by omega) (by omega) (by omega) (by omega))
  rw [A4]
  refine go_call hP hrun hC S 6 (F + 24) 0x14bc "ERR_put_error" hcall
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_ (by rfl) (by omega)
  refine call_put hE q eUnsupportedKeySize
    ((ctx ↦ₛ c) ∗ (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a19) ∗ G)
    hrun hal hC (by simp [upd]) (by simp [upd]) (by simp [upd]; decide) hm ?_ ?_
  · intro sf hret hpost
    have hrunf := hret.running
    have hCf := hret.code
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl (F + 24 + 4)) (upd_same _ _ _)) ?_
    have k19 : sf.regs.regs 19#5 = ctx := by
      rw [hret.kept 19#5 (by decide) (by decide)]; simp [upd, r19]
    refine fail_tail hP hrunf hCf (F := F + 24 + 4) (sliceDrop 7 S) (by omega)
      (hr 7 (by omega) (by omega) (by omega) (by omega))
      (hr 8 (by omega) (by omega) (by omega) (by omega))
      (hr 9 (by omega) (by omega) (by omega) (by omega))
      (hr 10 (by omega) (by omega) (by omega) (by omega))
      (hr 11 (by omega) (by omega) (by omega) (by omega)) hal hc k19
      (G := libPushed repC env q eUnsupportedKeySize ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ G)
      (Satisfies.of_eq hpost (by ac_rfl)) (fun M' hM' => ?_)
    refine h sf _ _ _ M' hrunf ?_ (fun k h1 h2 => hret.vkept k h1 h2) (upd_same _ _ _)
      (Satisfies.of_eq hM' (by ac_rfl))
    · intro k h1 h2
      have n30 : k ≠ 30#5 := by rintro rfl; simp at h2
      rw [upd_low 0#5 _ k h1, hret.kept k h1 h2, upd_ne _ _ n30, upd_low 4#5 _ k h1,
        upd_low 2#5 _ k h1, upd_low 1#5 _ k h1, upd_low 0#5 _ k h1, upd_low 3#5 _ k h1]
  · intro hq sf hs hF'
    exact hoom hq sf hs (sat_left (Satisfies.of_eq hF' (show _ = ((ctx ↦ₛ c) ∗ G) ∗
      ((sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a19)) by ac_rfl)))

end ChachaPolyApi

end
end

section
section
/-! The two `init` functions after their length comparison. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem splice_cleared (c : List (BitVec 8)) : splice c 0 (unpack64 0#64) = ctxCleared c := by
  simp [splice, ctxCleared, show unpack64 0#64 = zeros 8 from by decide, zeros]

theorem flatMapW_take (W : List (BitVec 32)) (n : Nat) :
    (W.flatMap bytesOfWordLE).take (4 * n) = (W.take n).flatMap bytesOfWordLE := by
  induction W generalizing n with
  | nil => simp
  | cons w W ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h4 : (bytesOfWordLE w).length = 4 := rfl
      rw [List.flatMap_cons, List.take_succ_cons, List.flatMap_cons, List.take_append, h4,
        List.take_of_length_le (show (bytesOfWordLE w).length ≤ 4 * (n + 1) by omega),
        show 4 * (n + 1) - 4 = 4 * n by omega, ih n]

theorem sliceTake {F : Nat} {W : List (BitVec 32)} (n : Nat) (S : Slice F W) :
    Slice F (W.take n) := by
  unfold Slice at S ⊢
  rw [← flatMapW_take, ← S, List.take_take, List.length_take]
  congr 1; omega

theorem A_ne_zero (hP : bsslAeadLib.Placeable env.pl) (off : Nat) (h0 : 0 < off) (h : off < 28888) :
    A env.pl off ≠ 0#64 := by
  have := base_nowrap hP
  intro e
  have := congrArg BitVec.toNat e
  simp only [A, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

/-- From the stored `aead` pointer through the call of the `init` method. -/
theorem init_call (hE : EnvOk cpu env ex) (k : Kind) (q : ErrQ) {s1 : State}
    (hrun : s1.status = .Running) {M : Memory} (hC : (P env.pl ex).CodeLoaded M) {F : Nat}
    {wcbz : BitVec 32} {d : BitVec 64}
    (S : Slice F [0xf9000261#32, 0xf9400428#32, wcbz, 0xaa1303e0#32, 0xaa0203e1#32, 0xaa0303e2#32,
      0xaa0403e3#32, 0xd63f0100#32])
    (hd : decode wcbz = some (.cbz .W64 false (.gpr 8#5) d))
    (hF : F % 4 = 0 ∧ F + 32 ≤ 28888)
    (hr : ∀ i, i < 8 → bsslAeadText.relocAt? (F + 4 * i) = none)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64) {ctx key : BitVec 64}
    {c kb : List (BitVec 8)} {ro : Bool} {tag : Nat} {G : SepProp}
    (r19 : r 19#5 = ctx) (r1 : r 1#5 = k.table env.pl) (r2 : r 2#5 = key) (r3 : r 3#5 = 32#64)
    (r4 : (r 4#5).toNat = tag) (hc : c.length = 576) (hk : kb.length = 32)
    (hm : M ⊨ (ctx ↦ₛ c) ∗ bytesIn ro key kb ∗ libState repC env q ∗
      memRegion (sp - 4272#64) 4272 ∗ Lent env.pl ∗ G)
    (hok : tag ≤ 16 → ∀ sf : State, sf.status = .Running → (P env.pl ex).CodeLoaded sf.mem →
      sf.pc = A env.pl (F + 32) → sf.sp = sp →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j) →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
        (sf.vregs.regs j).truncate 64 = (v j).truncate 64) →
      sf.regs.regs 0#5 = 1#64 →
      (sf.mem ⊨ (ctx ↦ₛ ctxKeyed (splice c 0 (unpack64 (k.table env.pl))) kb (effTagLen tag)) ∗
        bytesIn ro key kb ∗ libState repC env q ∗ memRegion (sp - 4272#64) 4272 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (herr : 16 < tag → ∀ sf : State, sf.status = .Running → (P env.pl ex).CodeLoaded sf.mem →
      sf.pc = A env.pl (F + 32) → sf.sp = sp →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j) →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
        (sf.vregs.regs j).truncate 64 = (v j).truncate 64) →
      sf.regs.regs 0#5 = 0#64 →
      (sf.mem ⊨ (ctx ↦ₛ splice c 0 (unpack64 (k.table env.pl))) ∗ bytesIn ro key kb ∗
        libPushed repC env q eTooLarge ∗ memRegion (sp - 4272#64) 4272 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : q = none → 16 < tag → ∀ sf : State, sf.status = .OutOfMemory →
      (sf.mem ⊨ (ctx ↦ₛ splice c 0 (unpack64 (k.table env.pl))) ∗ bytesIn ro key kb ∗ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 F r sp ps M v) Q := by
  have hP := placeable hE
  have z : ctx + BitVec.ofNat 64 0 = ctx := by simp
  obtain ⟨cw, m1⟩ := sat_write64' hm 0 (by omega) (k.table env.pl)
  rw [z] at cw m1
  have z1 : r 19#5 + 0#64 = ctx := by rw [r19]; simp
  refine goC hP hrun hC S 0 _ (by rfl)
    (ex_str64_gpr 1#5 19#5 (by decide) (by decide) 0#64 (by rw [z1]; exact cw)) (fun hC1 => ?_)
    (by omega) (hr 0 (by omega))
  rw [z1, r1] at hC1 ⊢
  rw [A4]
  generalize M.write64 ctx (k.table env.pl) = M1 at m1 hC1 ⊢
  have hL : M1 ⊨ Lent env.pl ∗ ((ctx ↦ₛ splice c 0 (unpack64 (k.table env.pl))) ∗ bytesIn ro key kb ∗
      libState repC env q ∗ memRegion (sp - 4272#64) 4272 ∗ G) := Satisfies.of_eq m1 (by ac_rfl)
  have hT := table_readable k hL
  have TF := tableFacts k env.pl
  have hTl := TF.len
  have c1 : M1.canRead (k.table env.pl + 8#64) 8 = true := canRead_at hT 8 8 (by omega)
  have x8 : M1.read64 (k.table env.pl + 8#64) = A env.pl 0x18 :=
    read64_leN hT 8 (by omega) (A env.pl 0x18) TF.init
  refine go hP hrun hC1 S 1 _ (by rfl)
    (ex_ldr64_gpr 8#5 1#5 (by decide) (by decide) 8#64 (by rw [r1]; exact c1)) ?_
    (by omega) (hr 1 (by omega))
  rw [A4, r1, x8]
  refine go hP hrun hC1 S 2 _ hd (ex_cbz 8#5 (by decide) d) ?_ (by omega) (hr 2 (by omega))
  rw [if_neg (by rw [upd_same]; exact A_ne_zero hP 0x18 (by omega) (by omega)), A4]
  refine go hP hrun hC1 S 3 _ (by rfl) (ex_mov 0#5 19#5 (by decide) (by decide)) ?_
    (by omega) (hr 3 (by omega))
  rw [A4]
  refine go hP hrun hC1 S 4 _ (by rfl) (ex_mov 1#5 2#5 (by decide) (by decide)) ?_
    (by omega) (hr 4 (by omega))
  rw [A4]
  refine go hP hrun hC1 S 5 _ (by rfl) (ex_mov 2#5 3#5 (by decide) (by decide)) ?_
    (by omega) (hr 5 (by omega))
  rw [A4]
  refine go hP hrun hC1 S 6 _ (by rfl) (ex_mov 3#5 4#5 (by decide) (by decide)) ?_
    (by omega) (hr 6 (by omega))
  rw [A4]
  refine go hP hrun hC1 S 7 _ (by rfl) (ex_blr _ _ _ _ _ _ _ _ 8#5 (by decide)) ?_
    (by omega) (hr 7 (by omega))
  rw [A4]
  refine Reach.congr (show mkS s1 (A env.pl 0x18) _ _ _ _ _ = _ by
    congr 1 <;> simp [upd]) ?_
  refine init_method hE q hrun hC1 hal (ctx := ctx) (key := key) (kb := kb) (ro := ro) (tag := tag)
    (c := splice c 0 (unpack64 (k.table env.pl))) (F := G) ?_ ?_ ?_ ?_
    (by rw [splice_length _ _ _ (by simp [hc]), hc]) hk m1 ?_ ?_ hoom
  · simp [upd, r19]
  · simp [upd, r2]
  · simp [upd, r3]
  · simp [upd, r4]
  · intro ht sf hret h0 hp
    refine hok ht sf hret.running hret.code (hret.pc.trans (by simp [upd])) hret.sp
      (fun j h1 h2 => ?_) hret.vkept h0 hp
    have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
    rw [hret.kept j h1 h2, upd_ne _ _ n30, upd_low 3#5 _ j h1, upd_low 2#5 _ j h1,
      upd_low 1#5 _ j h1, upd_low 0#5 _ j h1, upd_low 8#5 _ j h1]
  · intro ht sf hret h0 hp
    refine herr ht sf hret.running hret.code (hret.pc.trans (by simp [upd])) hret.sp
      (fun j h1 h2 => ?_) hret.vkept h0 hp
    have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
    rw [hret.kept j h1 h2, upd_ne _ _ n30, upd_low 3#5 _ j h1, upd_low 2#5 _ j h1,
      upd_low 1#5 _ j h1, upd_low 0#5 _ j h1, upd_low 8#5 _ j h1]

/-- The ghost of `ctxInitSpec` and its contract. -/
abbrev initSpec (k : Kind) (name : String) (cpu : V2.Cpu) (env : LibEnv) :=
  ctxInitSpec (fr name) repC k cpu env

/-- `init` and `init_with_direction` from their `b.ne` on. -/
theorem init_branch (hE : EnvOk cpu env ex) (k : Kind) (name : String) (hfr : fr name = 4304)
    {c kb : List (BitVec 8)} {roK : Bool} {q : ErrQ} {R : SepProp} {s0 : State}
    (hrun : s0.status = .Running) {M : Memory} (hC : (P env.pl ex).CodeLoaded M) {F E : Nat}
    {wb wcbz wcbnz wb2 : BitVec 32} {dE dcbz dP dF : BitVec 64}
    (S : Slice F [wb, 0xf9000261#32, 0xf9400428#32, wcbz, 0xaa1303e0#32, 0xaa0203e1#32,
      0xaa0303e2#32, 0xaa0403e3#32, 0xd63f0100#32, wcbnz, wb2])
    (SE : Slice E [0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800f02#32,
      0x52800ae4#32, 0x94000000#32, 0x2a1f03e0#32, 0xf900027f#32, 0xf9400bf3#32, 0xa8c27bfd#32,
      0xd65f03c0#32])
    (db : decode wb = some (.bCond .NE dE)) (dc : decode wcbz = some (.cbz .W64 false (.gpr 8#5) dcbz))
    (dn : decode wcbnz = some (.cbz .W32 true (.gpr 0#5) dP)) (dg : decode wb2 = some (.b dF))
    (hF : F % 4 = 0 ∧ F + 44 ≤ 28888) (hEE : E % 4 = 0 ∧ E + 48 ≤ 28888)
    (jE : BitVec.ofNat 64 F + dE = BitVec.ofNat 64 E)
    (jP : BitVec.ofNat 64 (F + 36) + dP = BitVec.ofNat 64 (E + 36))
    (jF : BitVec.ofNat 64 (F + 40) + dF = BitVec.ofNat 64 (E + 28))
    (hr : ∀ i, i < 11 → bsslAeadText.relocAt? (F + 4 * i) = none)
    (e1 : (bsslAeadText.relocAt? E).isSome = true) (e2 : (bsslAeadText.relocAt? (E + 4)).isSome = true)
    (e3 : bsslAeadText.relaxableAt E = true)
    (hrE : ∀ i, i < 12 → i ≠ 0 → i ≠ 1 → i ≠ 6 → bsslAeadText.relocAt? (E + 4 * i) = none)
    (hcall : relInfo (E + 24) .call26 = some (true, "ERR_put_error", 0, true))
    {r : BitVec 5 → BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    (hps : ps = (AddWithCarry64 (s0.regs.regs 3#5) (~~~32#64) true).2)
    (hal : s0.sp &&& 0b1111#64 = 0#64)
    (r19 : r 19#5 = s0.regs.regs 0#5) (r1 : r 1#5 = k.table env.pl) (r2 : r 2#5 = s0.regs.regs 2#5)
    (r3 : r 3#5 = s0.regs.regs 3#5) (r4 : r 4#5 = s0.regs.regs 4#5)
    (rk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 19#5 → j ≠ 29#5 → r j = s0.regs.regs j)
    (vk : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (v j).truncate 64 = (s0.vregs.regs j).truncate 64)
    (hc : c.length = 576) (hlen : (s0.regs.regs 3#5).toNat = kb.length) {w : BitVec 64}
    (hm : M ⊨ ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      ((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗
      memRegion (s0.sp - 4304#64) 4272 ∗ (s0.regs.regs 0#5 ↦ₛ c) ∗
      bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s0 F r (s0.sp - 32#64) ps M v)
      (Outcome env.pl (initSpec k name cpu env) (c, kb, roK, q) R s0) := by
  have hP := placeable hE
  have hal' : (s0.sp - 32#64) &&& 0b1111#64 = 0#64 := align_sub _ 32 (by decide) (by decide) hal
  have x0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have x2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  have x4 : s0.readReg64 .x4 = s0.regs.regs 4#5 := rfl
  have hsp32 : s0.sp - 32#64 + 32#64 = s0.sp := by bv_omega
  have hsp4272 : s0.sp - 32#64 - 4272#64 = s0.sp - 4304#64 := by bv_omega
  have hjoin : ∀ a b d e : BitVec 64,
      (((s0.sp - 32#64) ↦₆₄ a) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ b)) ∗
        (((s0.sp - 32#64 + 16#64) ↦₆₄ d) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ e)) ∗
        memRegion (s0.sp - 4304#64) 4272 ⊢ memRegion (s0.sp - 4304#64) 4304 := by
    intro a b d e
    have h32 : memRegion (s0.sp - 32#64) 16 ∗ memRegion (s0.sp - 32#64 + 16#64) 16 ⊢
        memRegion (s0.sp - 32#64) 32 :=
      memRegion_merge _ _ 16 16 (by bv_omega) (by omega) (by omega)
    have h4 : memRegion (s0.sp - 4304#64) 4272 ∗ memRegion (s0.sp - 32#64) 32 ⊢
        memRegion (s0.sp - 4304#64) 4304 :=
      memRegion_merge _ _ 4272 32 (by bv_omega) (by omega) (by omega)
    rw [← sepConj_assoc, sepConj_comm]
    exact Entails.trans (sepConj_mono (Entails.refl _)
      (Entails.trans (sepConj_mono (words16 _ _ _) (words16 _ _ _)) h32)) h4
  -- the three common ends
  have kept19 : ∀ (r' : BitVec 5 → BitVec 64),
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 19#5 → j ≠ 29#5 → r' j = s0.regs.regs j) →
      ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 →
        popped r' (s0.regs.regs 19#5) (s0.regs.regs 29#5) (s0.regs.regs 30#5) j = s0.regs.regs j := by
    intro r' h j h1 h2
    have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
    unfold popped
    by_cases e29 : j = 29#5
    · subst e29; simp [upd]
    by_cases e19 : j = 19#5
    · subst e19; simp [upd]
    rw [upd_ne _ _ n30, upd_ne _ _ e29, upd_ne _ _ e19]
    exact h j h1 h2 e19 e29
  refine go hP hrun hC S 0 _ db (ex_bcond .NE dE) ?_ (by omega) (hr 0 (by omega))
  have hz : ConditionHolds .NE ps = !decide (s0.regs.regs 3#5 = 32#64) := by
    subst hps
    show (!((AddWithCarry64 _ _ true).2.z)) = _
    rw [res_eq]
  rw [hz]
  have h32iff : s0.regs.regs 3#5 = 32#64 ↔ kb.length = 32 := by
    rw [← hlen]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  by_cases h32 : kb.length = 32
  swap
  · rw [if_pos (by simp [h32iff, h32]),
      show A env.pl F + dE = A env.pl E by unfold A; rw [BitVec.add_assoc, jE]]
    have hsplit : memRegion (s0.sp - 4304#64) 4272 ⊢
        memRegion (s0.sp - 4304#64) 16 ∗ memRegion (s0.sp - 32#64 - 4256#64) 4256 := by
      have := memRegion_split (s0.sp - 4304#64) 16 4256 (by omega)
      rwa [show s0.sp - 4304#64 + BitVec.ofNat 64 16 = s0.sp - 32#64 - 4256#64 by bv_omega] at this
    have hm1 := sat_sep_mono (show M ⊨ memRegion (s0.sp - 4304#64) 4272 ∗
      (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      ((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗
      (s0.regs.regs 0#5 ↦ₛ c) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗
      Lent env.pl ∗ R) from Satisfies.of_eq hm (by ac_rfl)) hsplit
    have herr : initErr kb.length (s0.regs.regs 4#5).toNat = some eUnsupportedKeySize := by
      unfold initErr; rw [if_pos h32]
    refine key_err hE q hrun hC (F := E) SE (by omega) e1 e2 e3 hrE hcall hal'
      (ctx := s0.regs.regs 0#5) (c := c) (a29 := s0.regs.regs 29#5) (a30 := s0.regs.regs 30#5)
      (a19 := s0.regs.regs 19#5)
      (G := ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗ memRegion (s0.sp - 4304#64) 16 ∗
        bytesIn roK (s0.regs.regs 2#5) kb ∗ R) (by omega) r19
      (Satisfies.of_eq hm1 (by ac_rfl)) ?_ ?_
    · intro sf r' ps' v' M' hrunf rk' vk' h0 hm'
      refine outcome_of_done (done_of_mkS hrunf rfl hsp32 (kept19 r' (fun j h1 h2 n19 n29 =>
        (rk' j h1 h2).trans (rk j h1 h2 n19 n29)))
        (fun j h1 h2 => (vk' j h1 h2).trans (vk j h1 h2)) ?_)
      simp only [initSpec, ctxInitSpec, Spec.allowOomWhen, hfr, frame, stackFrame, x0, x2, x4, herr]
      rw [splice_cleared] at hm'
      have hback : memRegion (s0.sp - 4304#64) 16 ∗ memRegion (s0.sp - 32#64 - 4256#64) 4256 ⊢
          memRegion (s0.sp - 4304#64) 4272 :=
        memRegion_merge _ _ 16 4256 (by bv_omega) (by omega) (by omega)
      have hp1 := sat_sep_mono (show M' ⊨ (memRegion (s0.sp - 4304#64) 16 ∗
          memRegion (s0.sp - 32#64 - 4256#64) 4256) ∗
          ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗
            ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w)) ∗
          libPushed repC env q eUnsupportedKeySize ∗ Lent env.pl ∗
          (s0.regs.regs 0#5 ↦ₛ ctxCleared c) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗ R) from
        Satisfies.of_eq hm' (by ac_rfl)) hback
      have hp2 := sat_sep_mono (show M' ⊨ ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗
            ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w)) ∗ memRegion (s0.sp - 4304#64) 4272) ∗
          (libPushed repC env q eUnsupportedKeySize ∗ Lent env.pl ∗
          (s0.regs.regs 0#5 ↦ₛ ctxCleared c) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗ R) from
        Satisfies.of_eq hp1 (by ac_rfl)) (hjoin _ _ _ _)
      have hw0 : (mkS sf (s0.regs.regs 30#5)
          (popped r' (s0.regs.regs 19#5) (s0.regs.regs 29#5) (s0.regs.regs 30#5))
          (s0.sp - 32#64 + 32#64) ps' M' v').readReg32 .x0 = 0#32 := by
        simp [mkS, State.readReg32, State.readReg64, RegFile.read, popped, upd, h0]
      exact Satisfies.of_eq (sat_pure_sep.mpr ⟨hw0, hp2⟩) (by ac_rfl)
    · intro hq sf hs hF
      refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
      show sf.mem ⊨ ⌜q = none ∧ (initErr kb.length (s0.readReg64 .x4).toNat).isSome = true⌝ ∗ R
      rw [sat_pure_sep]
      refine ⟨⟨hq, by rw [x4, herr]; rfl⟩, ?_⟩
      exact sat_left (Satisfies.of_eq hF (show _ = R ∗ ((s0.regs.regs 0#5 ↦ₛ c) ∗
        ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗ memRegion (s0.sp - 4304#64) 16 ∗
        bytesIn roK (s0.regs.regs 2#5) kb) by ac_rfl))
  · have h3 : s0.regs.regs 3#5 = 32#64 := h32iff.mpr h32
    rw [if_neg (by simp [h3]), A4]
    refine init_call hE k q hrun hC (F := F + 4) (G := ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
        ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
        ((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗
        ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗ R)
      (sliceTake 8 (sliceDrop 1 S)) dc (by omega)
      (fun i hi => by
        have := hr (i + 1) (by omega)
        rwa [show F + 4 * (i + 1) = F + 4 + 4 * i by omega] at this)
      hal' (ctx := s0.regs.regs 0#5) (key := s0.regs.regs 2#5) (kb := kb) (c := c) (ro := roK)
      (tag := (s0.regs.regs 4#5).toNat) r19 r1 r2 (r3.trans h3) (by rw [r4]) hc h32
      (by rw [hsp4272]; exact Satisfies.of_eq hm (by ac_rfl)) ?_ ?_ ?_
    · intro ht sf hrunf hCf hpcf hspf kf vf h0 hpost
      rw [hsp4272] at hpost
      have herr : initErr kb.length (s0.regs.regs 4#5).toNat = none := by
        unfold initErr; rw [if_neg (by simp [h32]), if_neg (by omega)]
      have hs : sf = St env.pl sf (F + 36) sf.regs.regs (s0.sp - 32#64) sf.pstate sf.mem
          sf.vregs.regs := by
        conv => lhs; rw [← mkS_self sf]
        rw [hpcf, hspf, show F + 4 + 32 = F + 36 by omega]
      refine Reach.congr hs.symm ?_
      refine go hP hrunf hCf S 9 _ dn (ex_cbz32 true 0#5 (by decide) dP) ?_ (by omega)
        (hr 9 (by omega))
      rw [if_pos (by rw [h0]; decide),
        show A env.pl (F + 36) + dP = A env.pl (E + 36) by unfold A; rw [BitVec.add_assoc, jP]]
      refine epi3 hP hrunf hCf (F := E + 36) (sliceDrop 9 SE) (by omega)
        (hrE 9 (by omega) (by omega) (by omega) (by omega))
        (hrE 10 (by omega) (by omega) (by omega) (by omega))
        (hrE 11 (by omega) (by omega) (by omega) (by omega)) hal'
        (a29 := s0.regs.regs 29#5) (a30 := s0.regs.regs 30#5) (a19 := s0.regs.regs 19#5)
        (G := ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗
          (s0.regs.regs 0#5 ↦ₛ ctxKeyed (splice c 0 (unpack64 (k.table env.pl))) kb
            (effTagLen (s0.regs.regs 4#5).toNat)) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗
          libState repC env q ∗ memRegion (s0.sp - 4304#64) 4272 ∗ Lent env.pl ∗ R)
        (Satisfies.of_eq hpost (by ac_rfl)) ?_
      refine outcome_of_done (done_of_mkS hrunf rfl hsp32
        (kept19 _ (fun j h1 h2 n19 n29 => (kf j h1 h2).trans (rk j h1 h2 n19 n29)))
        (fun j h1 h2 => (vf j h1 h2).trans (vk j h1 h2)) ?_)
      simp only [initSpec, ctxInitSpec, Spec.allowOomWhen, hfr, frame, stackFrame, x0, x2, x4, herr]
      have hkeyed : ctxKeyed (splice c 0 (unpack64 (k.table env.pl))) kb
          (effTagLen (s0.regs.regs 4#5).toNat) =
          ctxAfterInit env.pl k kb (effTagLen (s0.regs.regs 4#5).toNat) c := by
        rw [unpack64_leN]
        unfold ctxKeyed ctxAfterInit splice
        have l8 : (leN 8 (k.table env.pl).toNat).length = 8 := leN_length _ _
        simp only [List.take_zero, List.nil_append, Nat.zero_add, l8]
        rw [List.take_left' l8, List.drop_append, List.drop_append, l8,
          List.drop_of_length_le (show (leN 8 (k.table env.pl).toNat).length ≤ 40 by omega),
          List.drop_of_length_le (show (leN 8 (k.table env.pl).toNat).length ≤ 569 by omega)]
        simp [List.drop_drop]
      rw [hkeyed] at hpost
      have hp2 := sat_sep_mono (show sf.mem ⊨ ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗
            ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w)) ∗ memRegion (s0.sp - 4304#64) 4272) ∗
          (libState repC env q ∗ Lent env.pl ∗
          (s0.regs.regs 0#5 ↦ₛ ctxAfterInit env.pl k kb (effTagLen (s0.regs.regs 4#5).toNat) c) ∗
          bytesIn roK (s0.regs.regs 2#5) kb ∗ R) from Satisfies.of_eq hpost (by ac_rfl))
        (hjoin _ _ _ _)
      have hw0 : (mkS sf (s0.regs.regs 30#5)
          (popped sf.regs.regs (s0.regs.regs 19#5) (s0.regs.regs 29#5) (s0.regs.regs 30#5))
          (s0.sp - 32#64 + 32#64) sf.pstate sf.mem sf.vregs.regs).readReg32 .x0 = 1#32 := by
        simp [mkS, State.readReg32, State.readReg64, RegFile.read, popped, upd, h0]
      exact Satisfies.of_eq (sat_pure_sep.mpr ⟨hw0, hp2⟩) (by ac_rfl)
    · intro ht sf hrunf hCf hpcf hspf kf vf h0 hpost
      rw [hsp4272] at hpost
      have herr : initErr kb.length (s0.regs.regs 4#5).toNat = some eTooLarge := by
        unfold initErr; rw [if_neg (by simp [h32]), if_pos (by omega)]
      have hs : sf = St env.pl sf (F + 36) sf.regs.regs (s0.sp - 32#64) sf.pstate sf.mem
          sf.vregs.regs := by
        conv => lhs; rw [← mkS_self sf]
        rw [hpcf, hspf, show F + 4 + 32 = F + 36 by omega]
      refine Reach.congr hs.symm ?_
      refine go hP hrunf hCf S 9 _ dn (ex_cbz32 true 0#5 (by decide) dP) ?_ (by omega)
        (hr 9 (by omega))
      rw [if_neg (by rw [h0]; decide), A4]
      refine go hP hrunf hCf S 10 _ dg (ex_b dF) ?_ (by omega) (hr 10 (by omega))
      rw [show A env.pl (F + 36 + 4) + dF = A env.pl (E + 28) by
        unfold A; rw [BitVec.add_assoc, show F + 36 + 4 = F + 40 by omega, jF]]
      have hl : (splice c 0 (unpack64 (k.table env.pl))).length = 576 := by
        rw [splice_length _ _ _ (by simp [hc]), hc]
      have k19 : sf.regs.regs 19#5 = s0.regs.regs 0#5 :=
        (kf 19#5 (by decide) (by decide)).trans r19
      refine fail_tail hP hrunf hCf (F := E + 28) (sliceDrop 7 SE) (by omega)
        (hrE 7 (by omega) (by omega) (by omega) (by omega))
        (hrE 8 (by omega) (by omega) (by omega) (by omega))
        (hrE 9 (by omega) (by omega) (by omega) (by omega))
        (hrE 10 (by omega) (by omega) (by omega) (by omega))
        (hrE 11 (by omega) (by omega) (by omega) (by omega)) hal'
        (ctx := s0.regs.regs 0#5) (c := splice c 0 (unpack64 (k.table env.pl)))
        (a29 := s0.regs.regs 29#5) (a30 := s0.regs.regs 30#5) (a19 := s0.regs.regs 19#5)
        (G := ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗
          libPushed repC env q eTooLarge ∗ memRegion (s0.sp - 4304#64) 4272 ∗ Lent env.pl ∗ R)
        (by omega) k19 (Satisfies.of_eq hpost (by ac_rfl)) (fun M' hM' => ?_)
      have hclr : splice (splice c 0 (unpack64 (k.table env.pl))) 0 (unpack64 0#64) = ctxCleared c := by
        rw [splice_cleared]
        unfold ctxCleared splice
        simp [List.drop_append]
      rw [hclr] at hM'
      refine outcome_of_done (done_of_mkS hrunf rfl hsp32
        (kept19 _ (fun j h1 h2 n19 n29 => by
          rw [upd_low 0#5 _ j h1]; exact (kf j h1 h2).trans (rk j h1 h2 n19 n29)))
        (fun j h1 h2 => (vf j h1 h2).trans (vk j h1 h2)) ?_)
      simp only [initSpec, ctxInitSpec, Spec.allowOomWhen, hfr, frame, stackFrame, x0, x2, x4, herr]
      have hp2 := sat_sep_mono (show M' ⊨ ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗
            ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w)) ∗ memRegion (s0.sp - 4304#64) 4272) ∗
          (libPushed repC env q eTooLarge ∗ Lent env.pl ∗
          (s0.regs.regs 0#5 ↦ₛ ctxCleared c) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗ R) from
        Satisfies.of_eq hM' (by ac_rfl)) (hjoin _ _ _ _)
      have hw0 : (mkS sf (s0.regs.regs 30#5)
          (popped (upd sf.regs.regs 0#5 0#64) (s0.regs.regs 19#5) (s0.regs.regs 29#5)
            (s0.regs.regs 30#5))
          (s0.sp - 32#64 + 32#64) sf.pstate M' sf.vregs.regs).readReg32 .x0 = 0#32 := by
        simp [mkS, State.readReg32, State.readReg64, RegFile.read, popped, upd]
      exact Satisfies.of_eq (sat_pure_sep.mpr ⟨hw0, hp2⟩) (by ac_rfl)
    · intro hq ht sf hs hF
      have herr : initErr kb.length (s0.regs.regs 4#5).toNat = some eTooLarge := by
        unfold initErr; rw [if_neg (by simp [h32]), if_pos (by omega)]
      refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
      show sf.mem ⊨ ⌜q = none ∧ (initErr kb.length (s0.readReg64 .x4).toNat).isSome = true⌝ ∗ R
      rw [sat_pure_sep]
      refine ⟨⟨hq, by rw [x4, herr]; rfl⟩, ?_⟩
      exact sat_left (Satisfies.of_eq hF (show _ = R ∗
        ((s0.regs.regs 0#5 ↦ₛ splice c 0 (unpack64 (k.table env.pl))) ∗
        bytesIn roK (s0.regs.regs 2#5) kb ∗ ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
        ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
        ((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗
        ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w)) by ac_rfl))

end ChachaPolyApi

end
end

section
section
/-! Calls of `OPENSSL_malloc` and `OPENSSL_free`, and the `2^48` bound of a block. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem call_malloc (hE : EnvOk cpu env ex) (q : ErrQ)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m) (h0 : r 0#5 = 576#64)
    (hm : m ⊨ libState repC env q ∗ memRegion (sp - 4288#64) 4288 ∗ Lent env.pl ∗ F)
    (hnull : ∀ sf : State, Ret (P env.pl ex) r sp v sf → sf.regs.regs 0#5 = 0#64 →
      env.reliable = false →
      (sf.mem ⊨ libPushed repC env q eMallocFailure ∗ memRegion (sp - 4288#64) 4288 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hok : ∀ sf : State, Ret (P env.pl ex) r sp v sf → sf.regs.regs 0#5 ≠ 0#64 →
      (sf.mem ⊨ UserSpace.within (opensslBlock env.A (sf.regs.regs 0#5) 576 ∗
          memRegion (sf.regs.regs 0#5) 576) ∗ libState repC env q ∗
        memRegion (sp - 4288#64) 4288 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x26a4) r sp ps m v) Q := by
  have hk := ChachaPolyBoringssl.internalOkAll_OPENSSL_malloc_free_v2.1.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "OPENSSL_malloc" = A env.pl 0x26a4 := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hk : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x26a4)
      (withData env.pl (opensslMallocSpec (fr "OPENSSL_malloc") repC cpu env)) := by
    rw [← hfn]; exact hk
  have hfr : fr "OPENSSL_malloc" = 4288 := rfl
  have hr0 : (mkS sb (A env.pl 0x26a4) r sp ps m v).readReg64 .x0 = 576#64 := h0
  refine call_entry_gen (withData env.pl (opensslMallocSpec (fr "OPENSSL_malloc") repC cpu env)) q hk
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => ChachaPolyApiFrozen.steps_cl h _ hC) ?_ ?_ ?_
  · refine Satisfies.of_eq hm ?_
    simp only [withData, opensslMallocSpec, Spec.allowOom, hfr, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
  · intro sf hret hpost
    have h1 : sf.mem ⊨ (if sf.regs.regs 0#5 = 0#64 then
          ⌜env.reliable = false ∨ 2 ^ 64 ≤ 576 + 8⌝ ∗ libPushed repC env q eMallocFailure
        else UserSpace.within (opensslBlock env.A (sf.regs.regs 0#5) 576 ∗
          memRegion (sf.regs.regs 0#5) 576) ∗ libState repC env q) ∗
        (memRegion (sp - 4288#64) 4288 ∗ Lent env.pl ∗ F) := by
      have x0 : sf.readReg64 .x0 = sf.regs.regs 0#5 := rfl
      have n576 : (576#64).toNat = 576 := rfl
      refine Satisfies.of_eq hpost ?_
      simp only [withData, opensslMallocSpec, Spec.allowOom, hfr, frame, stackFrame, mkS_sp, Lent,
        x0, hr0, n576, sepConj_assoc, emp_sepConj]
    by_cases h0' : sf.regs.regs 0#5 = 0#64
    · rw [if_pos h0', sepConj_assoc, sat_pure_sep] at h1
      refine hnull sf hret h0' ?_ h1.2
      rcases h1.1 with h | h
      · exact h
      · omega
    · rw [if_neg h0'] at h1
      exact hok sf hret h0' (Satisfies.of_eq h1 (by ac_rfl))
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · have ho' : sf.mem ⊨ ⌜True⌝ ∗ (SepProp.emp ∗ F) := ho
      rw [sat_pure_sep, emp_sepConj] at ho'
      exact hoom sf hs ho'.2

theorem call_free (hE : EnvOk cpu env ex) (p : BitVec 64) (n : Nat)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m) (h0 : r 0#5 = p)
    (hm : m ⊨ env.A.pool ∗ (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
      memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ env.A.pool ∗ memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x271c) r sp ps m v) Q := by
  have hk := ChachaPolyBoringssl.internalOkAll_OPENSSL_malloc_free_v2.2.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "OPENSSL_free" = A env.pl 0x271c := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hk : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x271c)
      (withData env.pl (opensslFreeSpec (fr "OPENSSL_free") cpu env)) := by
    rw [← hfn]; exact hk
  have hfr : fr "OPENSSL_free" = 4128 := rfl
  have hr0 : (mkS sb (A env.pl 0x271c) r sp ps m v).readReg64 .x0 = p := h0
  refine call_entry_gen (withData env.pl (opensslFreeSpec (fr "OPENSSL_free") cpu env)) (p, n) hk
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => ChachaPolyApiFrozen.steps_cl h _ hC) ?_ ?_ ?_
  · refine Satisfies.of_eq (P := ⌜(mkS sb (A env.pl 0x271c) r sp ps m v).readReg64 .x0 = p⌝ ∗
      (env.A.pool ∗ (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
        memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ F))
      (sat_pure_sep.mpr ⟨hr0, hm⟩) ?_
    simp only [withData, opensslFreeSpec, hfr, frame, stackFrame, mkS_sp, Lent, sepConj_assoc,
      emp_sepConj]
  · intro sf hret hpost
    refine hcont sf hret (Satisfies.of_eq hpost ?_)
    simp only [withData, opensslFreeSpec, hfr, frame, stackFrame, mkS_sp, Lent, sepConj_assoc,
      emp_sepConj]
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from ho)).1.elim

/-! ## The `2^48` bound -/

theorem heapOk_union_left {h1 h2 : Heap} (h : UserSpace.HeapOk (h1.union h2)) :
    UserSpace.HeapOk h1 := by
  intro a ha
  apply h a
  rcases ha with ha | ha
  · left
    simp only [Heap.union]
    cases e : h1.phys a with
    | none => rw [e] at ha; cases ha
    | some c => rfl
  · right
    simp [Heap.union, ha]

theorem heapOk_union_right {h1 h2 : Heap} (h : UserSpace.HeapOk (h1.union h2)) :
    UserSpace.HeapOk h2 := by
  intro a ha
  apply h a
  rcases ha with ha | ha
  · left
    simp only [Heap.union]
    cases e : h1.phys a with
    | none => exact ha
    | some c => rfl
  · right
    simp [Heap.union, ha]

theorem heapOk_union {h1 h2 : Heap} (a1 : UserSpace.HeapOk h1) (a2 : UserSpace.HeapOk h2) :
    UserSpace.HeapOk (h1.union h2) := by
  intro a ha
  rcases ha with ha | ha
  · simp only [Heap.union] at ha
    cases e : h1.phys a with
    | none => rw [e] at ha; exact a2 a (Or.inl ha)
    | some c => exact a1 a (Or.inl (by rw [e]; rfl))
  · simp only [Heap.union, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · exact a1 a (Or.inr ha)
    · exact a2 a (Or.inr ha)

theorem within_split (X Y : SepProp) :
    UserSpace.within (X ∗ Y) ⊢ UserSpace.within X ∗ UserSpace.within Y := by
  refine SepProp.entails_iff.mpr fun h hh => ?_
  obtain ⟨hp, hok⟩ := hh
  obtain ⟨h1, h2, hd, rfl, a, b⟩ := SepProp.holds_sepConj_iff.mp hp
  exact SepProp.holds_sepConj_iff.mpr
    ⟨h1, h2, hd, rfl, ⟨a, heapOk_union_left hok⟩, ⟨b, heapOk_union_right hok⟩⟩

theorem within_join (X Y : SepProp) :
    UserSpace.within X ∗ UserSpace.within Y ⊢ UserSpace.within (X ∗ Y) := by
  refine SepProp.entails_iff.mpr fun h hh => ?_
  obtain ⟨h1, h2, hd, rfl, a, b⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨SepProp.holds_sepConj_iff.mpr ⟨h1, h2, hd, rfl, a.1, b.1⟩, heapOk_union a.2 b.2⟩

theorem within_drop (X : SepProp) : UserSpace.within X ⊢ X :=
  SepProp.entails_iff.mpr fun _ hh => hh.1

/-- Owned bytes whose addresses are all below `2^48` satisfy `within`. -/
theorem bytes_within : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (∀ j, j < bs.length → UserSpace.Addr (a + BitVec.ofNat 64 j)) →
    (a ↦ₛ bs) ⊢ UserSpace.within (a ↦ₛ bs)
  | [], a, _ => by
    refine SepProp.entails_iff.mpr fun h hh => ⟨hh, ?_⟩
    obtain ⟨rfl, -⟩ : h = Heap.empty ∧ True := ⟨hh, trivial⟩
    intro x hx
    rcases hx with hx | hx <;> cases hx
  | b :: bs, a, ha => by
    have h0 : UserSpace.Addr a := by simpa using ha 0 (by simp)
    have ih := bytes_within bs (a + 1#64) (fun j hj => by
      have := ha (j + 1) (by simpa using hj)
      rwa [show a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_comm]] at this)
    have one : pointsTo8 a b ⊢ UserSpace.within (pointsTo8 a b) := by
      refine SepProp.entails_iff.mpr fun h hh => ⟨hh, ?_⟩
      have e : h = Heap.singleton a b := hh
      subst e
      intro x hx
      rcases hx with hx | hx
      · by_cases hxa : x = a
        · subst hxa; exact h0
        · simp [Heap.singleton, hxa] at hx
      · cases hx
    show pointsTo8 a b ∗ pointsToBytes (a + 1#64) bs ⊢
      UserSpace.within (pointsTo8 a b ∗ pointsToBytes (a + 1#64) bs)
    exact Entails.trans (sepConj_mono one ih) (within_join _ _)

/-- A region under `within` lies below `2^48`. -/
theorem addr_of_within {m : Memory} {p : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) {F : SepProp}
    (hm : m ⊨ UserSpace.within (memRegion p n) ∗ F) :
    ∀ j, j < n → UserSpace.Addr (p + BitVec.ofNat 64 j) := by
  intro j hj
  obtain ⟨h, hh, -⟩ := SepProp.satisfies_iff.mp hm
  obtain ⟨h1, h2, hd, rfl, ⟨a, hok⟩, -⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨bs, hb⟩ := (SepProp.entails_iff.mp (memRegion_entails_bytes p n hn)) h1 a
  obtain ⟨h3, h4, hd', e, ⟨e3, hlen⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hb
  have := bytes_phys hp j (by omega)
  apply hok
  left
  rw [e, e3]
  simp [Heap.union, Heap.empty, this]

end ChachaPolyApi

end
end

section
section
/-! `EVP_AEAD_CTX_zero`, `_cleanup`, `_free`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl

/-! ## `EVP_AEAD_CTX_zero` -/

theorem ctx_zero : publicOkAll "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) := by
  refine publicOkAll_of 0x16ec (by unfold bsslAeadLib; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (codeOkAll_of fun cpu env ex x R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  have hfr : fr "EVP_AEAD_CTX_zero" = 4096 := rfl
  simp only [ctxZeroSpec, hfr, frame, stackFrame] at hpre
  have S : Slice 0x16ec [0x2a1f03e1#32, 0x52804802#32, 0x14000000#32] := by
    unfold Slice; decide +kernel
  refine go hP hrun hCL S 0 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hCL S 1 _ (by rfl) (ex_movz32 2#5 (by decide) 0x240#16) ?_
  rw [A4]
  refine go_tail_hook hP hrun hCL S 2 0x16f4 "memset" (by decide +kernel) (by decide +kernel)
    (by unfold bsslAeadText; decide +kernel) ?_
  generalize hr : upd (upd s0.regs.regs 1#5 0#64) 2#5
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 0x240#16))) = r
  have r0 : r 0#5 = s0.regs.regs 0#5 := by rw [← hr]; simp [upd]
  have r1 : r 1#5 = 0#64 := by rw [← hr]; simp [upd]
  have r2 : r 2#5 = 576#64 := by rw [← hr]; simp [upd]
  have rk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → r j = s0.regs.regs j := by
    intro j h1 h2; rw [← hr, upd_low 2#5 _ j h1, upd_low 1#5 _ j h1]
  have r30 : r 30#5 = s0.regs.regs 30#5 := by rw [← hr]; simp [upd]
  have hreg : (mkS s0 (env.pl.ρ "memset") r s0.sp s0.pstate s0.mem s0.vregs.regs).readReg64 .x0 =
      s0.regs.regs 0#5 ∧
      ((mkS s0 (env.pl.ρ "memset") r s0.sp s0.pstate s0.mem s0.vregs.regs).readReg32 .x1).truncate 8 =
        0#8 ∧
      ((mkS s0 (env.pl.ρ "memset") r s0.sp s0.pstate s0.mem s0.vregs.regs).readReg64 .x2).toNat = 576 := by
    refine ⟨r0, ?_, ?_⟩
    · show ((r 1#5).truncate 32).truncate 8 = 0#8
      rw [r1]; rfl
    · show (r 2#5).toNat = 576
      rw [r2]; rfl
  refine hook_entry (linkOk hEnv) extern_memset cryptoMemsetSpec
    (s0.regs.regs 0#5, 0#8, 576) (memset_hook (hooksOk hEnv)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) rfl (Lent env.pl ∗ R) hrun hal hCL ?_ ?_
  · refine Satisfies.of_eq (P := ⌜_⌝ ∗ (memRegion (s0.regs.regs 0#5) 576 ∗
      memRegion (s0.sp - 4096#64) 4096 ∗ Lent env.pl ∗ R))
      (sat_pure_sep.mpr ⟨hreg, Satisfies.of_eq hpre (by
        change _ = _
        simp only [ctxSize, sepConj_assoc]; rfl)⟩) ?_
    simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp, sepConj_assoc]
  · intro sf hret hpost
    have h1 : sf.mem ⊨ ⌜sf.readReg64 .x0 = s0.regs.regs 0#5⌝ ∗
        ((s0.regs.regs 0#5 ↦ₛ List.replicate 576 0#8) ∗ memRegion (s0.sp - 4096#64) 4096 ∗
          Lent env.pl ∗ R) := by
      refine Satisfies.of_eq hpost ?_
      simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp, sepConj_assoc]
    rw [sat_pure_sep] at h1
    have hs : sf = mkS sf (s0.regs.regs 30#5) sf.regs.regs s0.sp sf.pstate sf.mem sf.vregs.regs := by
      conv => lhs; rw [← mkS_self sf]
      rw [hret.pc, hret.sp, r30]
    refine Reach.congr hs.symm (Reach.done (done_of_mkS hret.running rfl rfl
      (fun j h1' h2' => (hret.kept j h1' h2').trans (rk j h1' h2')) (fun j a b => hret.vkept j a b) ?_))
    simp only [ctxZeroSpec, hfr, frame, stackFrame, ctxSize]
    exact Satisfies.of_eq h1.2 (by rw [show zeros 576 = List.replicate 576 0#8 from rfl,
      show s0.readReg64 .x0 = s0.regs.regs 0#5 from rfl, sepConj_assoc])

/-! ## The context's `aead` pointer -/

theorem aead_ptr {m : Memory} {a : BitVec 64} {c : List (BitVec 8)} {pl : Placement}
    (hR : Readable m a c) (h : AeadPtrOk pl c) :
    ∃ v : BitVec 64, m.read64 (a + 0#64) = v ∧
      ((v = 0#64 ∧ ctxCleared c = c) ∨ (v ≠ 0#64 ∧ ∃ k : Kind, v = k.table pl)) := by
  obtain ⟨hlen, h⟩ := h
  change c.length = 576 at hlen
  have key : ∀ v : BitVec 64, c.take 8 = leN 8 v.toNat → m.read64 (a + 0#64) = v := by
    intro v e
    exact read64_leN hR 0 (by omega) v (by simpa using e)
  have z : c.take 8 = zeros 8 → ctxCleared c = c := by
    intro e; unfold ctxCleared; rw [← e, List.take_append_drop]
  rcases h with h | ⟨k, h⟩
  · exact ⟨0#64, key _ (by rw [h]; decide), Or.inl ⟨rfl, z h⟩⟩
  · by_cases e : k.table pl = 0#64
    · exact ⟨0#64, key _ (by rw [h, e]), Or.inl ⟨rfl, z (by rw [h, e]; decide)⟩⟩
    · exact ⟨k.table pl, key _ h, Or.inr ⟨e, k, rfl⟩⟩

/-- The `cleanup` method: a bare `ret`. -/
theorem sl_cleanupM : Slice 0x84 [0xd65f03c0#32] := by unfold Slice; decide +kernel

/-! ## `EVP_AEAD_CTX_cleanup` -/

def wCleanup : List (BitVec 32) :=
  [0xf9400008#32, 0xb4000148#32, 0xa9be7bfd#32, 0xf9400d08#32, 0xf9000bf3#32, 0x910003fd#32,
   0xaa0003f3#32, 0xd63f0100#32, 0xf900027f#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32]

theorem sl_cleanup : Slice 0x18c4 wCleanup := by unfold Slice wCleanup; decide +kernel

theorem ctx_cleanup :
    publicOkAll "EVP_AEAD_CTX_cleanup" (ctxCleanupSpec (fr "EVP_AEAD_CTX_cleanup")) := by
  refine publicOkAll_of 0x18c4 (by unfold bsslAeadLib; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (codeOkAll_of fun cpu env ex c R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  have hfr : fr "EVP_AEAD_CTX_cleanup" = 32 := rfl
  simp only [ctxCleanupSpec, hfr, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hok, hm⟩ := hpre
  have hlen : c.length = 576 := hok.1
  have x0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  rw [x0] at hm
  have S := sl_cleanup
  have hR : Readable s0.mem (s0.regs.regs 0#5) c := readable_of_rw
    (show s0.mem ⊨ (s0.regs.regs 0#5 ↦ₛ c) ∗ (memRegion (s0.sp - 32#64) 32 ∗ Lent env.pl ∗ R) from
      Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨v8, hv, hcase⟩ := aead_ptr hR hok
  have c0 : s0.mem.canRead (s0.regs.regs 0#5 + 0#64) 8 = true := canRead_at hR 0 8 (by omega)
  refine go hP hrun hCL S 0 _ (by rfl) (ex_ldr64_gpr 8#5 0#5 (by decide) (by decide) 0#64 c0) ?_
  rw [A4, hv]
  refine go hP hrun hCL S 1 _ (by rfl) (ex_cbz 8#5 (by decide) 40#64) ?_
  rcases hcase with ⟨h0, hclr⟩ | ⟨hne, k, hk⟩
  · rw [if_pos (by rw [upd_same, h0]), Abr env.pl (0x18c4 + 4) 0x18f0 40#64 (by decide)]
    refine go hP hrun hCL S 11 _ (by rfl) ex_ret ?_
    rw [show upd s0.regs.regs 8#5 v8 30#5 = s0.regs.regs 30#5 by simp [upd]]
    refine Reach.done (done_of_mkS hrun rfl rfl (fun j h1 _ => upd_low 8#5 _ j h1)
      (fun _ _ _ => rfl) ?_)
    simp only [ctxCleanupSpec, hfr, frame, stackFrame, x0, hclr]
    exact Satisfies.of_eq hm (by simp only [sepConj_assoc])
  · rw [if_neg (by rw [upd_same]; exact hne), A4]
    have hsplit : memRegion (s0.sp - 32#64) 32 ⊢
        memRegion (s0.sp - 32#64) 16 ∗ memRegion (s0.sp - 32#64 + 16#64) 16 :=
      memRegion_split (s0.sp - 32#64) 16 16 (by omega)
    have hm1 := sat_sep_mono (show s0.mem ⊨ memRegion (s0.sp - 32#64) 32 ∗
      ((s0.regs.regs 0#5 ↦ₛ c) ∗ Lent env.pl ∗ R) from Satisfies.of_eq hm (by ac_rfl)) hsplit
    have hsp : s0.sp + 0xffffffffffffffe0#64 = s0.sp - 32#64 := by bv_omega
    have hsp32 : s0.sp - 32#64 + 32#64 = s0.sp := by bv_omega
    have hal' : (s0.sp - 32#64) &&& 0b1111#64 = 0#64 := align_sub _ 32 (by decide) (by decide) hal
    obtain ⟨w1, w2, m5⟩ := push2 (show s0.mem ⊨ memRegion (s0.sp - 32#64) 16 ∗
      (memRegion (s0.sp - 32#64 + 16#64) 16 ∗ (s0.regs.regs 0#5 ↦ₛ c) ∗ Lent env.pl ∗ R) from
      Satisfies.of_eq hm1 (by ac_rfl)) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
    have e29 : upd s0.regs.regs 8#5 v8 29#5 = s0.regs.regs 29#5 := by simp [upd]
    have e30 : upd s0.regs.regs 8#5 v8 30#5 = s0.regs.regs 30#5 := by simp [upd]
    refine goC hP hrun hCL S 2 _ (by rfl)
      (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffe0#64 hal
        (by rw [hsp]; exact w1) (by rw [hsp]; exact w2)) (fun hC1 => ?_)
    rw [hsp, e29, e30] at hC1 ⊢
    rw [A4]
    generalize (s0.mem.write64 (s0.sp - 32#64) (s0.regs.regs 29#5)).write64
      (s0.sp - 32#64 + 8#64) (s0.regs.regs 30#5) = M1 at m5 hC1 ⊢
    -- the method pointer
    have hL : M1 ⊨ Lent env.pl ∗ (memRegion (s0.sp - 32#64 + 16#64) 16 ∗ (s0.regs.regs 0#5 ↦ₛ c) ∗
        ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ R) :=
      Satisfies.of_eq m5 (by ac_rfl)
    have hT := table_readable k hL
    have TF := tableFacts k env.pl
    have hTl := TF.len
    have c1 : M1.canRead (v8 + 24#64) 8 = true := by rw [hk]; exact canRead_at hT 24 8 (by omega)
    have x84 : M1.read64 (v8 + 24#64) = A env.pl 0x84 := by
      rw [hk]; exact read64_leN hT 24 (by omega) (A env.pl 0x84) TF.cleanup
    refine go hP hrun hC1 S 3 _ (by rfl)
      (ex_ldr64_gpr 8#5 8#5 (by decide) (by decide) 24#64 (by rw [upd_same]; exact c1)) ?_
    rw [A4, upd_same, x84]
    obtain ⟨u, w, m6⟩ := sat_region16 (show M1 ⊨ memRegion (s0.sp - 32#64 + 16#64) 16 ∗
      ((s0.regs.regs 0#5 ↦ₛ c) ∗ ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ Lent env.pl ∗ R) from
      Satisfies.of_eq m5 (by ac_rfl))
    have cw19 := (sat64_read m6).2.2
    have m7 := sat64_write m6 (s0.regs.regs 19#5)
    have e19 : upd (upd s0.regs.regs 8#5 v8) 8#5 (A env.pl 0x84) 19#5 = s0.regs.regs 19#5 := by
      simp [upd]
    refine goC hP hrun hC1 S 4 _ (by rfl)
      (ex_str64_sp 19#5 (by decide) 16#64 hal' cw19) (fun hC2 => ?_)
    rw [e19] at hC2 ⊢
    rw [A4]
    generalize M1.write64 (s0.sp - 32#64 + 16#64) (s0.regs.regs 19#5) = M2 at m7 hC2 ⊢
    refine go hP hrun hC2 S 5 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
    rw [A4]
    refine go hP hrun hC2 S 6 _ (by rfl) (ex_mov 19#5 0#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC2 S 7 _ (by rfl) (ex_blr _ _ _ _ _ _ _ _ 8#5 (by decide)) ?_
    rw [A4]
    refine Reach.congr (show mkS s0 (A env.pl 0x84) _ _ _ _ _ = _ by
      congr 1 <;> simp [upd]) ?_
    show Reach cpu (P env.pl ex) (St env.pl s0 0x84 _ _ _ _ _) _
    refine go hP hrun hC2 sl_cleanupM 0 _ (by rfl) ex_ret ?_
    refine Reach.congr (show mkS s0 (A env.pl (0x18c4 + 4 * 7 + 4)) _ _ _ _ _ = _ by
      congr 1 <;> simp [upd]) ?_
    have h19 : ∀ (a b c' d : BitVec 64),
        upd (upd (upd (upd (upd s0.regs.regs 8#5 a) 8#5 b) 29#5 c') 19#5 (s0.regs.regs 0#5)) 30#5 d
          19#5 = s0.regs.regs 0#5 := by intro a b c' d; simp [upd]
    have z : s0.regs.regs 0#5 + BitVec.ofNat 64 0 = s0.regs.regs 0#5 := by simp
    obtain ⟨cw, m8⟩ := sat_write64' (show M2 ⊨ (s0.regs.regs 0#5 ↦ₛ c) ∗
      (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗
      ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      Lent env.pl ∗ R) from Satisfies.of_eq m7 (by ac_rfl)) 0 (by omega) 0#64
    rw [z] at cw m8
    refine goC hP hrun hC2 (F := 0x18c4) S 8 _ (by rfl)
      (ex_str64_xzr 19#5 (by decide) 0#64 (by
        simp only [h19, upd_ne _ _ (show (19#5 : BitVec 5) ≠ 30#5 by decide), upd_same]
        simpa using cw)) (fun hC3 => ?_)
    have h19' : upd (upd (upd (upd (upd s0.regs.regs 8#5 v8) 8#5 (A env.pl 0x84)) 29#5
        (s0.sp - 32#64 + BitVec.zeroExtend 64 0#12)) 19#5 (upd (upd (upd s0.regs.regs 8#5 v8) 8#5
        (A env.pl 0x84)) 29#5 (s0.sp - 32#64 + BitVec.zeroExtend 64 0#12) 0#5)) 30#5
        (A env.pl (0x18c4 + 4 * 7 + 4)) 19#5 + 0#64 = s0.regs.regs 0#5 := by simp [upd]
    rw [h19'] at hC3 ⊢
    rw [A4]
    generalize M2.write64 (s0.regs.regs 0#5) 0#64 = M3 at m8 hC3 ⊢
    rw [splice_cleared] at m8
    refine epi3 hP hrun hC3 (F := 0x18e8) (sliceDrop 9 S) (by omega) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hal' (a29 := s0.regs.regs 29#5)
      (a30 := s0.regs.regs 30#5) (a19 := s0.regs.regs 19#5)
      (G := ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗ (s0.regs.regs 0#5 ↦ₛ ctxCleared c) ∗
        Lent env.pl ∗ R) (Satisfies.of_eq m8 (by ac_rfl)) ?_
    refine done_of_mkS hrun rfl hsp32 (fun j h1 h2 => ?_) (fun _ _ _ => rfl) ?_
    · have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
      unfold popped
      by_cases e29' : j = 29#5
      · subst e29'; simp [upd]
      by_cases e19' : j = 19#5
      · subst e19'; simp [upd]
      simp only [upd_ne _ _ n30, upd_ne _ _ e29', upd_ne _ _ e19', upd_low 8#5 _ j h1]
    · simp only [ctxCleanupSpec, hfr, frame, stackFrame, x0]
      have hjoin : (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w)) ⊢
          memRegion (s0.sp - 32#64) 32 :=
        Entails.trans (sepConj_mono (words16 _ _ _) (words16 _ _ _))
          (memRegion_merge _ _ 16 16 (by bv_omega) (by omega) (by omega))
      have hp := sat_sep_mono (show M3 ⊨ ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w))) ∗
          ((s0.regs.regs 0#5 ↦ₛ ctxCleared c) ∗ Lent env.pl ∗ R) from
        Satisfies.of_eq m8 (by ac_rfl)) hjoin
      exact Satisfies.of_eq hp (by ac_rfl)

end ChachaPolyApi

end
end

section
section
/-! `EVP_AEAD_CTX_init` and `EVP_AEAD_CTX_init_with_direction`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

def wInit : List (BitVec 32) :=
  [0xa9be7bfd#32, 0xf9400428#32, 0xf9000bf3#32, 0xaa0003f3#32, 0x910003fd#32, 0xb40001c8#32,
   0x39400028#32, 0xeb08007f#32]

def wInitB : List (BitVec 32) :=
  [0x54000241#32, 0xf9000261#32, 0xf9400428#32, 0xb4000368#32, 0xaa1303e0#32, 0xaa0203e1#32,
   0xaa0303e2#32, 0xaa0403e3#32, 0xd63f0100#32, 0x35000240#32, 0x1400000f#32]

def wErr : List (BitVec 32) :=
  [0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800f02#32, 0x52800ae4#32,
   0x94000000#32, 0x2a1f03e0#32, 0xf900027f#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32]

theorem sl_init : Slice 0x17cc wInit := by unfold Slice wInit; decide +kernel
theorem sl_initB : Slice 0x17ec wInitB := by unfold Slice wInitB; decide +kernel
theorem sl_initE : Slice 0x1834 wErr := by unfold Slice wErr; decide +kernel

theorem ctx_init (k : Kind) :
    publicOkAll "EVP_AEAD_CTX_init" (ctxInitSpec (fr "EVP_AEAD_CTX_init") repC k) := by
  refine publicOkAll_of 0x17cc (by unfold bsslAeadLib; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (codeOkAll_of' fun cpu env ex x R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  obtain ⟨c, kb, roK, q⟩ := x
  have hfr : fr "EVP_AEAD_CTX_init" = 4304 := rfl
  simp only [ctxInitSpec, Spec.allowOomWhen, hfr, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hc, htab, hlen⟩, hm⟩ := hpre
  change c.length = 576 at hc
  change s0.regs.regs 1#5 = k.table env.pl at htab
  change (s0.regs.regs 3#5).toNat = kb.length at hlen
  have x0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have x2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  rw [x0, x2] at hm
  have S := sl_init
  have hsplit : memRegion (s0.sp - 4304#64) 4304 ⊢ memRegion (s0.sp - 4304#64) 4272 ∗
      (memRegion (s0.sp - 32#64) 16 ∗ memRegion (s0.sp - 32#64 + 16#64) 16) := by
    have h1 := memRegion_split (s0.sp - 4304#64) 4272 32 (by omega)
    rw [show s0.sp - 4304#64 + BitVec.ofNat 64 4272 = s0.sp - 32#64 by bv_omega] at h1
    exact Entails.trans h1 (sepConj_mono (Entails.refl _) (memRegion_split (s0.sp - 32#64) 16 16 (by omega)))
  have hm1 := sat_sep_mono (show s0.mem ⊨ memRegion (s0.sp - 4304#64) 4304 ∗
    ((s0.regs.regs 0#5 ↦ₛ c) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗
      Lent env.pl ∗ R) from Satisfies.of_eq hm (by ac_rfl)) hsplit
  have hsp : s0.sp + 0xffffffffffffffe0#64 = s0.sp - 32#64 := by bv_omega
  have hal' : (s0.sp - 32#64) &&& 0b1111#64 = 0#64 := align_sub _ 32 (by decide) (by decide) hal
  obtain ⟨w1, w2, m2⟩ := push2 (show s0.mem ⊨ memRegion (s0.sp - 32#64) 16 ∗
    (memRegion (s0.sp - 32#64 + 16#64) 16 ∗ memRegion (s0.sp - 4304#64) 4272 ∗
    (s0.regs.regs 0#5 ↦ₛ c) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗
    Lent env.pl ∗ R) from Satisfies.of_eq hm1 (by ac_rfl)) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  refine goC hP hrun hCL S 0 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffe0#64 hal
      (by rw [hsp]; exact w1) (by rw [hsp]; exact w2)) (fun hC1 => ?_)
  rw [hsp] at hC1 ⊢
  rw [A4]
  generalize (s0.mem.write64 (s0.sp - 32#64) (s0.regs.regs 29#5)).write64
    (s0.sp - 32#64 + 8#64) (s0.regs.regs 30#5) = M1 at m2 hC1 ⊢
  -- the init method pointer
  have hL : M1 ⊨ Lent env.pl ∗ (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ memRegion (s0.sp - 32#64 + 16#64) 16 ∗
      memRegion (s0.sp - 4304#64) 4272 ∗ (s0.regs.regs 0#5 ↦ₛ c) ∗
      bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗ R) := Satisfies.of_eq m2 (by ac_rfl)
  have hT := table_readable k hL
  have TF := tableFacts k env.pl
  have hTl := TF.len
  have c1 : M1.canRead (s0.regs.regs 1#5 + 8#64) 8 = true := by
    rw [htab]; exact canRead_at hT 8 8 (by omega)
  have x8 : M1.read64 (s0.regs.regs 1#5 + 8#64) = A env.pl 0x18 := by
    rw [htab]; exact read64_leN hT 8 (by omega) (A env.pl 0x18) TF.init
  refine go hP hrun hC1 S 1 _ (by rfl)
    (ex_ldr64_gpr 8#5 1#5 (by decide) (by decide) 8#64 c1) ?_
  rw [A4, x8]
  obtain ⟨u, w, m3⟩ := sat_region16 (show M1 ⊨ memRegion (s0.sp - 32#64 + 16#64) 16 ∗
    (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
    memRegion (s0.sp - 4304#64) 4272 ∗ (s0.regs.regs 0#5 ↦ₛ c) ∗
    bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗ Lent env.pl ∗ R) from
    Satisfies.of_eq m2 (by ac_rfl))
  have cw19 := (sat64_read m3).2.2
  have m4 := sat64_write m3 (s0.regs.regs 19#5)
  have e19 : upd s0.regs.regs 8#5 (A env.pl 0x18) 19#5 = s0.regs.regs 19#5 := by simp [upd]
  refine goC hP hrun hC1 S 2 _ (by rfl) (ex_str64_sp 19#5 (by decide) 16#64 hal' cw19) (fun hC2 => ?_)
  rw [e19] at hC2 ⊢
  rw [A4]
  generalize M1.write64 (s0.sp - 32#64 + 16#64) (s0.regs.regs 19#5) = M at m4 hC2 ⊢
  refine go hP hrun hC2 S 3 _ (by rfl) (ex_mov 19#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 4 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  refine go hP hrun hC2 S 5 _ (by rfl) (ex_cbz 8#5 (by decide) 56#64) ?_
  rw [if_neg (by
    simp only [upd_ne _ _ (show (8#5 : BitVec 5) ≠ 29#5 by decide),
      upd_ne _ _ (show (8#5 : BitVec 5) ≠ 19#5 by decide), upd_same]
    exact A_ne_zero hP 0x18 (by omega) (by omega)), A4]
  -- the key length
  have hL' : M ⊨ Lent env.pl ∗ (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      ((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗
      memRegion (s0.sp - 4304#64) 4272 ∗ (s0.regs.regs 0#5 ↦ₛ c) ∗
      bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗ R) := Satisfies.of_eq m4 (by ac_rfl)
  have hT' := table_readable k hL'
  have c2 : M.canRead (s0.regs.regs 1#5 + 0#64) 1 = true := by
    rw [htab]; exact canRead_at hT' 0 1 (by omega)
  have b0 : M.read8 (s0.regs.regs 1#5 + 0#64) = 32#8 := by
    have h := read8_of hT' 0 (by omega)
    rw [htab, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h]
    have := TF.b0
    rw [List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have e1 : ∀ a b d : BitVec 64, upd (upd (upd s0.regs.regs 8#5 a) 19#5 b) 29#5 d 1#5 =
      s0.regs.regs 1#5 := by intro a b d; simp [upd]
  refine go hP hrun hC2 S 6 _ (by rfl)
    (ex_ldrb_off 8#5 1#5 (by decide) (by decide) 0#64 (by rw [e1]; exact c2)) ?_
  rw [A4, e1, b0, show BitVec.zeroExtend 64 (32#8) = 32#64 from rfl]
  refine go hP hrun hC2 S 7 _ (by rfl) (ex_cmp_reg 3#5 8#5 (by decide) (by decide)) ?_
  rw [A4]
  refine init_branch hEnv k "EVP_AEAD_CTX_init" rfl (F := 0x17ec) (E := 0x1834) hrun hC2
    sl_initB sl_initE (dE := 72#64) (dcbz := 108#64) (dP := 72#64) (dF := 60#64)
    (by rfl) (by rfl) (by rfl) (by rfl) (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ hal ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) hc hlen
    (w := w) (Satisfies.of_eq m4 (by ac_rfl))
  · simp [upd]
  · simp [upd]
  · simp [upd, htab]
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · intro j h1 _ n19 n29
    rw [upd_low 8#5 _ j h1, upd_ne _ _ n29, upd_ne _ _ n19, upd_low 8#5 _ j h1]

/-! ## `EVP_AEAD_CTX_init_with_direction` -/

def wDir : List (BitVec 32) :=
  [0xa9be7bfd#32, 0x39400028#32, 0xf9000bf3#32, 0xaa0003f3#32, 0x910003fd#32, 0xeb08007f#32]

def wDirB : List (BitVec 32) :=
  [0x54000161#32, 0xf9000261#32, 0xf9400428#32, 0xb4000288#32, 0xaa1303e0#32, 0xaa0203e1#32,
   0xaa0303e2#32, 0xaa0403e3#32, 0xd63f0100#32, 0x35000160#32, 0x14000008#32]

theorem sl_dir : Slice 0x18f4 wDir := by unfold Slice wDir; decide +kernel
theorem sl_dirB : Slice 0x190c wDirB := by unfold Slice wDirB; decide +kernel
theorem sl_dirE : Slice 0x1938 wErr := by unfold Slice wErr; decide +kernel

theorem ctx_init_dir (k : Kind) :
    publicOkAll "EVP_AEAD_CTX_init_with_direction"
      (ctxInitSpec (fr "EVP_AEAD_CTX_init_with_direction") repC k) := by
  refine publicOkAll_of 0x18f4 (by unfold bsslAeadLib; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (codeOkAll_of' fun cpu env ex x R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  obtain ⟨c, kb, roK, q⟩ := x
  have hfr : fr "EVP_AEAD_CTX_init_with_direction" = 4304 := rfl
  simp only [ctxInitSpec, Spec.allowOomWhen, hfr, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hc, htab, hlen⟩, hm⟩ := hpre
  change c.length = 576 at hc
  change s0.regs.regs 1#5 = k.table env.pl at htab
  change (s0.regs.regs 3#5).toNat = kb.length at hlen
  have x0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have x2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  rw [x0, x2] at hm
  have S := sl_dir
  have hsplit : memRegion (s0.sp - 4304#64) 4304 ⊢ memRegion (s0.sp - 4304#64) 4272 ∗
      (memRegion (s0.sp - 32#64) 16 ∗ memRegion (s0.sp - 32#64 + 16#64) 16) := by
    have h1 := memRegion_split (s0.sp - 4304#64) 4272 32 (by omega)
    rw [show s0.sp - 4304#64 + BitVec.ofNat 64 4272 = s0.sp - 32#64 by bv_omega] at h1
    exact Entails.trans h1 (sepConj_mono (Entails.refl _) (memRegion_split (s0.sp - 32#64) 16 16 (by omega)))
  have hm1 := sat_sep_mono (show s0.mem ⊨ memRegion (s0.sp - 4304#64) 4304 ∗
    ((s0.regs.regs 0#5 ↦ₛ c) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗
      Lent env.pl ∗ R) from Satisfies.of_eq hm (by ac_rfl)) hsplit
  have hsp : s0.sp + 0xffffffffffffffe0#64 = s0.sp - 32#64 := by bv_omega
  have hal' : (s0.sp - 32#64) &&& 0b1111#64 = 0#64 := align_sub _ 32 (by decide) (by decide) hal
  obtain ⟨w1, w2, m2⟩ := push2 (show s0.mem ⊨ memRegion (s0.sp - 32#64) 16 ∗
    (memRegion (s0.sp - 32#64 + 16#64) 16 ∗ memRegion (s0.sp - 4304#64) 4272 ∗
    (s0.regs.regs 0#5 ↦ₛ c) ∗ bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗
    Lent env.pl ∗ R) from Satisfies.of_eq hm1 (by ac_rfl)) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  refine goC hP hrun hCL S 0 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffe0#64 hal
      (by rw [hsp]; exact w1) (by rw [hsp]; exact w2)) (fun hC1 => ?_)
  rw [hsp] at hC1 ⊢
  rw [A4]
  generalize (s0.mem.write64 (s0.sp - 32#64) (s0.regs.regs 29#5)).write64
    (s0.sp - 32#64 + 8#64) (s0.regs.regs 30#5) = M1 at m2 hC1 ⊢
  have hL : M1 ⊨ Lent env.pl ∗ (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ memRegion (s0.sp - 32#64 + 16#64) 16 ∗
      memRegion (s0.sp - 4304#64) 4272 ∗ (s0.regs.regs 0#5 ↦ₛ c) ∗
      bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗ R) := Satisfies.of_eq m2 (by ac_rfl)
  have hT := table_readable k hL
  have TF := tableFacts k env.pl
  have hTl := TF.len
  have c2 : M1.canRead (s0.regs.regs 1#5 + 0#64) 1 = true := by
    rw [htab]; exact canRead_at hT 0 1 (by omega)
  have b0 : M1.read8 (s0.regs.regs 1#5 + 0#64) = 32#8 := by
    have h := read8_of hT 0 (by omega)
    rw [htab, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h]
    have := TF.b0
    rw [List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  refine go hP hrun hC1 S 1 _ (by rfl)
    (ex_ldrb_off 8#5 1#5 (by decide) (by decide) 0#64 c2) ?_
  rw [A4, b0, show BitVec.zeroExtend 64 (32#8) = 32#64 from rfl]
  obtain ⟨u, w, m3⟩ := sat_region16 (show M1 ⊨ memRegion (s0.sp - 32#64 + 16#64) 16 ∗
    (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
    memRegion (s0.sp - 4304#64) 4272 ∗ (s0.regs.regs 0#5 ↦ₛ c) ∗
    bytesIn roK (s0.regs.regs 2#5) kb ∗ libState repC env q ∗ Lent env.pl ∗ R) from
    Satisfies.of_eq m2 (by ac_rfl))
  have cw19 := (sat64_read m3).2.2
  have m4 := sat64_write m3 (s0.regs.regs 19#5)
  have e19 : upd s0.regs.regs 8#5 32#64 19#5 = s0.regs.regs 19#5 := by simp [upd]
  refine goC hP hrun hC1 S 2 _ (by rfl) (ex_str64_sp 19#5 (by decide) 16#64 hal' cw19) (fun hC2 => ?_)
  rw [e19] at hC2 ⊢
  rw [A4]
  generalize M1.write64 (s0.sp - 32#64 + 16#64) (s0.regs.regs 19#5) = M at m4 hC2 ⊢
  refine go hP hrun hC2 S 3 _ (by rfl) (ex_mov 19#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 4 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  refine go hP hrun hC2 S 5 _ (by rfl) (ex_cmp_reg 3#5 8#5 (by decide) (by decide)) ?_
  rw [A4]
  refine init_branch hEnv k "EVP_AEAD_CTX_init_with_direction" rfl (F := 0x190c) (E := 0x1938) hrun
    hC2 sl_dirB sl_dirE (dE := 44#64) (dcbz := 80#64) (dP := 44#64) (dF := 32#64)
    (by rfl) (by rfl) (by rfl) (by rfl) (by omega) (by omega) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ hal ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) hc hlen
    (w := w) (Satisfies.of_eq m4 (by ac_rfl))
  · simp [upd]
  · simp [upd]
  · simp [upd, htab]
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · intro j h1 _ n19 n29
    rw [upd_ne _ _ n29, upd_ne _ _ n19, upd_low 8#5 _ j h1]

end ChachaPolyApi

end
end

section
section
/-! `EVP_AEAD_CTX_free`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

def wFree : List (BitVec 32) :=
  [0xb40001c0#32, 0xf9400008#32, 0xb4000168#32, 0xa9be7bfd#32, 0xf9400d08#32, 0xf9000bf3#32,
   0x910003fd#32, 0xaa0003f3#32, 0xd63f0100#32, 0xaa1303e0#32, 0xf900027f#32, 0xf9400bf3#32,
   0xa8c27bfd#32, 0x14000000#32, 0xd65f03c0#32]

theorem sl_free : Slice 0x1888 wFree := by unfold Slice wFree; decide +kernel

theorem ctx_free : publicOkAll "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free")) := by
  refine publicOkAll_of 0x1888 (by unfold bsslAeadLib; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (codeOkAll_of fun cpu env ex p R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  have hfr : fr "EVP_AEAD_CTX_free" = 4128 := rfl
  simp only [ctxFreeSpec, hfr, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hp, hm⟩ := hpre
  change s0.regs.regs 0#5 = p at hp
  have S := sl_free
  refine go hP hrun hCL S 0 _ (by rfl) (ex_cbz 0#5 (by decide) 56#64) ?_
  by_cases p0 : p = 0#64
  · rw [if_pos (hp.trans p0), Abr env.pl 0x1888 0x18c0 56#64 (by decide)]
    refine go hP hrun hCL S 14 _ (by rfl) ex_ret ?_
    refine Reach.done (done_of_mkS hrun rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_)
    rw [if_pos p0, emp_sepConj] at hm
    simp only [ctxFreeSpec, hfr, frame, stackFrame]
    exact Satisfies.of_eq hm (by simp only [sepConj_assoc])
  · rw [if_neg (by rw [hp]; exact p0), A4]
    rw [if_neg p0] at hm
    have hm0 : s0.mem ⊨ (∃∗ c : List (BitVec 8), ⌜AeadPtrOk env.pl c⌝ ∗ (p ↦ₛ c)) ∗
        (env.A.pool ∗ opensslBlock env.A p ctxSize ∗ memRegion (s0.sp - 4128#64) 4128 ∗
          Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
    rw [sepExists_sepConj, sat_sepExists] at hm0
    obtain ⟨c, hm1⟩ := hm0
    rw [sepConj_assoc, sat_pure_sep] at hm1
    obtain ⟨hok, hm2⟩ := hm1
    have hlen : c.length = 576 := hok.1
    have hR : Readable s0.mem p c := readable_of_rw hm2
    obtain ⟨v8, hv, hcase⟩ := aead_ptr hR hok
    have c0 : s0.mem.canRead (s0.regs.regs 0#5 + 0#64) 8 = true := by
      rw [hp]; exact canRead_at hR 0 8 (by omega)
    refine go hP hrun hCL S 1 _ (by rfl) (ex_ldr64_gpr 8#5 0#5 (by decide) (by decide) 0#64 c0) ?_
    rw [A4, hp, hv]
    refine go hP hrun hCL S 2 _ (by rfl) (ex_cbz 8#5 (by decide) 44#64) ?_
    have hblk : ∀ c' : List (BitVec 8), c'.length = 576 →
        (opensslBlock env.A p ctxSize ∗ (p ↦ₛ c')) ⊢
          (opensslBlock env.A p ctxSize ∗ memRegion p ctxSize) := by
      intro c' h
      refine sepConj_mono (Entails.refl _) ?_
      have := bytes_entails_memRegion p c'
      rwa [h] at this
    rcases hcase with ⟨h0, -⟩ | ⟨hne, k, hk⟩
    · rw [if_pos (by rw [upd_same, h0]), Abr env.pl (0x1888 + 4 + 4) 0x18bc 44#64 (by decide)]
      refine go_tail hP hrun hCL S 13 0x18bc 0x271c "OPENSSL_free" (by decide +kernel)
        (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
      have h1 := sat_sep_mono (show s0.mem ⊨ (opensslBlock env.A p ctxSize ∗ (p ↦ₛ c)) ∗
        (env.A.pool ∗ memRegion (s0.sp - 4128#64) 4128 ∗ Lent env.pl ∗ R) from
        Satisfies.of_eq hm2 (by ac_rfl)) (hblk c hlen)
      refine call_free hEnv p ctxSize R hrun hal hCL (by rw [upd_ne _ _ (by decide), hp]) (by
        rw [if_neg p0]; exact Satisfies.of_eq h1 (by ac_rfl)) (fun sf hret hpost => ?_)
      have hs : sf = mkS sf (s0.regs.regs 30#5) sf.regs.regs s0.sp sf.pstate sf.mem sf.vregs.regs := by
        conv => lhs; rw [← mkS_self sf]
        rw [hret.pc, hret.sp, upd_ne _ _ (show (30#5 : BitVec 5) ≠ 8#5 by decide)]
      refine Reach.congr hs.symm (Reach.done (done_of_mkS hret.running rfl rfl
        (fun j h1' h2' => (hret.kept j h1' h2').trans (upd_low 8#5 _ j h1'))
        (fun j a b => hret.vkept j a b) ?_))
      simp only [ctxFreeSpec, hfr, frame, stackFrame]
      exact Satisfies.of_eq hpost (by simp only [sepConj_assoc])
    · rw [if_neg (by rw [upd_same]; exact hne), A4]
      have hsplit : memRegion (s0.sp - 4128#64) 4128 ⊢ memRegion (s0.sp - 4128#64) 4096 ∗
          (memRegion (s0.sp - 32#64) 16 ∗ memRegion (s0.sp - 32#64 + 16#64) 16) := by
        have h1 := memRegion_split (s0.sp - 4128#64) 4096 32 (by omega)
        rw [show s0.sp - 4128#64 + BitVec.ofNat 64 4096 = s0.sp - 32#64 by bv_omega] at h1
        exact Entails.trans h1 (sepConj_mono (Entails.refl _)
          (memRegion_split (s0.sp - 32#64) 16 16 (by omega)))
      have hm3 := sat_sep_mono (show s0.mem ⊨ memRegion (s0.sp - 4128#64) 4128 ∗
        ((p ↦ₛ c) ∗ env.A.pool ∗ opensslBlock env.A p ctxSize ∗ Lent env.pl ∗ R) from
        Satisfies.of_eq hm2 (by ac_rfl)) hsplit
      have hsp : s0.sp + 0xffffffffffffffe0#64 = s0.sp - 32#64 := by bv_omega
      have hsp32 : s0.sp - 32#64 + 32#64 = s0.sp := by bv_omega
      have hal' : (s0.sp - 32#64) &&& 0b1111#64 = 0#64 := align_sub _ 32 (by decide) (by decide) hal
      obtain ⟨w1, w2, m5⟩ := push2 (show s0.mem ⊨ memRegion (s0.sp - 32#64) 16 ∗
        (memRegion (s0.sp - 32#64 + 16#64) 16 ∗ memRegion (s0.sp - 4128#64) 4096 ∗ (p ↦ₛ c) ∗
        env.A.pool ∗ opensslBlock env.A p ctxSize ∗ Lent env.pl ∗ R) from
        Satisfies.of_eq hm3 (by ac_rfl)) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
      have e29 : upd s0.regs.regs 8#5 v8 29#5 = s0.regs.regs 29#5 := by simp [upd]
      have e30 : upd s0.regs.regs 8#5 v8 30#5 = s0.regs.regs 30#5 := by simp [upd]
      refine goC hP hrun hCL S 3 _ (by rfl)
        (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffe0#64 hal
          (by rw [hsp]; exact w1) (by rw [hsp]; exact w2)) (fun hC1 => ?_)
      rw [hsp, e29, e30] at hC1 ⊢
      rw [A4]
      generalize (s0.mem.write64 (s0.sp - 32#64) (s0.regs.regs 29#5)).write64
        (s0.sp - 32#64 + 8#64) (s0.regs.regs 30#5) = M1 at m5 hC1 ⊢
      have hL : M1 ⊨ Lent env.pl ∗ (memRegion (s0.sp - 32#64 + 16#64) 16 ∗
          memRegion (s0.sp - 4128#64) 4096 ∗ (p ↦ₛ c) ∗ env.A.pool ∗ opensslBlock env.A p ctxSize ∗
          ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
          R) := Satisfies.of_eq m5 (by ac_rfl)
      have hT := table_readable k hL
      have TF := tableFacts k env.pl
      have hTl := TF.len
      have c1 : M1.canRead (v8 + 24#64) 8 = true := by rw [hk]; exact canRead_at hT 24 8 (by omega)
      have x84 : M1.read64 (v8 + 24#64) = A env.pl 0x84 := by
        rw [hk]; exact read64_leN hT 24 (by omega) (A env.pl 0x84) TF.cleanup
      refine go hP hrun hC1 S 4 _ (by rfl)
        (ex_ldr64_gpr 8#5 8#5 (by decide) (by decide) 24#64 (by rw [upd_same]; exact c1)) ?_
      rw [A4, upd_same, x84]
      obtain ⟨u, w, m6⟩ := sat_region16 (show M1 ⊨ memRegion (s0.sp - 32#64 + 16#64) 16 ∗
        (memRegion (s0.sp - 4128#64) 4096 ∗ (p ↦ₛ c) ∗ env.A.pool ∗ opensslBlock env.A p ctxSize ∗
        ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
        ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ Lent env.pl ∗ R) from
        Satisfies.of_eq m5 (by ac_rfl))
      have cw19 := (sat64_read m6).2.2
      have m7 := sat64_write m6 (s0.regs.regs 19#5)
      have e19 : upd (upd s0.regs.regs 8#5 v8) 8#5 (A env.pl 0x84) 19#5 = s0.regs.regs 19#5 := by
        simp [upd]
      refine goC hP hrun hC1 S 5 _ (by rfl)
        (ex_str64_sp 19#5 (by decide) 16#64 hal' cw19) (fun hC2 => ?_)
      rw [e19] at hC2 ⊢
      rw [A4]
      generalize M1.write64 (s0.sp - 32#64 + 16#64) (s0.regs.regs 19#5) = M2 at m7 hC2 ⊢
      refine go hP hrun hC2 S 6 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
      rw [A4]
      refine go hP hrun hC2 S 7 _ (by rfl) (ex_mov 19#5 0#5 (by decide) (by decide)) ?_
      rw [A4]
      refine go hP hrun hC2 S 8 _ (by rfl) (ex_blr _ _ _ _ _ _ _ _ 8#5 (by decide)) ?_
      rw [A4]
      refine Reach.congr (show mkS s0 (A env.pl 0x84) _ _ _ _ _ = _ by
        congr 1 <;> simp [upd]) ?_
      show Reach cpu (P env.pl ex) (St env.pl s0 0x84 _ _ _ _ _) _
      refine go hP hrun hC2 sl_cleanupM 0 _ (by rfl) ex_ret ?_
      obtain ⟨r, hr⟩ : ∃ r, r = upd (upd (upd (upd s0.regs.regs 8#5 (A env.pl 0x84)) 29#5
        (s0.sp - 32#64)) 19#5 p) 30#5 (A env.pl 0x18ac) := ⟨_, rfl⟩
      refine Reach.congr (show mkS s0 (A env.pl 0x18ac) r (s0.sp - 32#64) s0.pstate M2
          s0.vregs.regs = _ by
        have e8 : upd (upd s0.regs.regs 8#5 v8) 8#5 (A env.pl 0x84) =
            upd s0.regs.regs 8#5 (A env.pl 0x84) := by
          funext j; by_cases h : j = 8#5 <;> simp [upd, h]
        have e30 : A env.pl (6280 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) = A env.pl 0x18ac := rfl
        have z12 : s0.sp - 32#64 + BitVec.zeroExtend 64 0#12 = s0.sp - 32#64 := by simp
        have h0 : upd (upd s0.regs.regs 8#5 (A env.pl 0x84)) 29#5 (s0.sp - 32#64) 0#5 = p := by
          simp [upd, hp]
        rw [hr, e8, z12, h0]
        congr 1 <;> simp [upd, A4]) ?_
      have r19 : r 19#5 = p := by rw [hr]; simp [upd]
      have rk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 19#5 → j ≠ 29#5 →
          r j = s0.regs.regs j := by
        intro j h1 h2 n19 n29
        have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
        rw [hr, upd_ne _ _ n30, upd_ne _ _ n19, upd_ne _ _ n29, upd_low 8#5 _ j h1]
      show Reach cpu (P env.pl ex) (St env.pl s0 0x18ac r (s0.sp - 32#64) s0.pstate M2 s0.vregs.regs) _
      refine go hP hrun hC2 (F := 0x1888) S 9 _ (by rfl) (ex_mov 0#5 19#5 (by decide) (by decide)) ?_
      rw [A4, r19]
      have z : p + BitVec.ofNat 64 0 = p := by simp
      obtain ⟨cw, m8⟩ := sat_write64' (show M2 ⊨ (p ↦ₛ c) ∗
        (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗
        memRegion (s0.sp - 4128#64) 4096 ∗ env.A.pool ∗ opensslBlock env.A p ctxSize ∗
        ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
        Lent env.pl ∗ R) from Satisfies.of_eq m7 (by ac_rfl)) 0 (by omega) 0#64
      rw [z] at cw m8
      have z1 : upd r 0#5 p 19#5 + 0#64 = p := by
        rw [upd_ne _ _ (show (19#5 : BitVec 5) ≠ 0#5 by decide), r19]; simp
      refine goC hP hrun hC2 (F := 0x1888) S 10 _ (by rfl)
        (ex_str64_xzr 19#5 (by decide) 0#64 (by rw [z1]; exact cw)) (fun hC3 => ?_)
      rw [z1] at hC3 ⊢
      rw [A4]
      generalize M2.write64 p 0#64 = M3 at m8 hC3 ⊢
      rw [splice_cleared] at m8
      refine epi2 hP hrun hC3 (F := 0x18b4) (sliceTake 2 (sliceDrop 11 S)) (by omega)
        (by decide +kernel) (by decide +kernel) hal' (a29 := s0.regs.regs 29#5)
        (a30 := s0.regs.regs 30#5) (a19 := s0.regs.regs 19#5)
        (G := ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w) ∗ (p ↦ₛ ctxCleared c) ∗
          memRegion (s0.sp - 4128#64) 4096 ∗ env.A.pool ∗ opensslBlock env.A p ctxSize ∗
          Lent env.pl ∗ R) (Satisfies.of_eq m8 (by ac_rfl)) ?_
      rw [hsp32]
      refine go_tail hP hrun hC3 (F := 0x1888) S 13 0x18bc 0x271c "OPENSSL_free" (by decide +kernel)
        (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
      have hjoin : memRegion (s0.sp - 4128#64) 4096 ∗
          ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w))) ⊢
          memRegion (s0.sp - 4128#64) 4128 := by
        refine Entails.trans (sepConj_mono (Entails.refl _)
          (Entails.trans (sepConj_mono (words16 _ _ _) (words16 _ _ _))
            (memRegion_merge (s0.sp - 32#64) (s0.sp - 32#64 + 16#64) 16 16 (by bv_omega)
              (by omega) (by omega)))) ?_
        exact memRegion_merge _ _ 4096 32 (by bv_omega) (by omega) (by omega)
      have hlen' : (ctxCleared c).length = 576 := by
        unfold ctxCleared zeros; simp [hlen]
      have h1 := sat_sep_mono (show M3 ⊨ (opensslBlock env.A p ctxSize ∗ (p ↦ₛ ctxCleared c)) ∗
        (env.A.pool ∗ (memRegion (s0.sp - 4128#64) 4096 ∗
          ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗
            ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w)))) ∗ Lent env.pl ∗ R) from
        Satisfies.of_eq m8 (by ac_rfl)) (hblk _ hlen')
      have h2 := sat_sep_mono (show M3 ⊨ (memRegion (s0.sp - 4128#64) 4096 ∗
          ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 19#5) ∗
            ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ w)))) ∗
          (opensslBlock env.A p ctxSize ∗ memRegion p ctxSize ∗ env.A.pool ∗ Lent env.pl ∗ R) from
        Satisfies.of_eq h1 (by ac_rfl)) hjoin
      refine call_free hEnv p ctxSize R hrun hal hC3
        (by simp [upd]) (by
        rw [if_neg p0]; exact Satisfies.of_eq h2 (by ac_rfl)) (fun sf hret hpost => ?_)
      have hs : sf = mkS sf (s0.regs.regs 30#5) sf.regs.regs s0.sp sf.pstate sf.mem sf.vregs.regs := by
        conv => lhs; rw [← mkS_self sf]
        rw [hret.pc, hret.sp]
        congr 1
      refine Reach.congr hs.symm (Reach.done (done_of_mkS hret.running rfl rfl
        (fun j h1' h2' => (hret.kept j h1' h2').trans ?_) (fun j a b => hret.vkept j a b) ?_))
      · have n30 : j ≠ 30#5 := by rintro rfl; simp at h2'
        unfold popped
        by_cases e29' : j = 29#5
        · subst e29'; simp [upd]
        by_cases e19' : j = 19#5
        · subst e19'; simp [upd]
        simp only [upd_ne _ _ n30, upd_ne _ _ e29', upd_ne _ _ e19', upd_low 0#5 _ j h1']
        exact rk j h1' h2' e19' e29'
      · simp only [ctxFreeSpec, hfr, frame, stackFrame]
        exact Satisfies.of_eq hpost (by simp only [sepConj_assoc])

end ChachaPolyApi

end
end

section
section
/-! `EVP_AEAD_CTX_new`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl

def wNew : List (BitVec 32) :=
  [0xa9bc7bfd#32, 0xa90257f6#32, 0xaa0003f6#32, 0x52804800#32, 0xf9000bf7#32, 0x910003fd#32,
   0xaa0103f5#32, 0xa9034ff4#32, 0xaa0303f3#32, 0xaa0203f4#32, 0x94000000#32, 0xb40004a0#32,
   0x2a1f03e1#32, 0x52804802#32, 0xaa0003f7#32, 0x94000000#32, 0xf94006c8#32, 0xb40001a8#32,
   0x394002c9#32, 0xeb09029f#32, 0x54000221#32, 0xaa1703e0#32, 0xaa1503e1#32, 0xaa1403e2#32,
   0xaa1303e3#32, 0xf90002f6#32, 0xd63f0100#32, 0x34000220#32, 0xaa1703e0#32, 0x14000013#32,
   0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800f82#32, 0x52800944#32,
   0x14000007#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800f02#32,
   0x52800ae4#32, 0x94000000#32, 0xaa1703e0#32, 0xf90002ff#32, 0x94000000#32, 0xaa1f03e0#32,
   0xa9434ff4#32, 0xf9400bf7#32, 0xa94257f6#32, 0xa8c47bfd#32, 0xd65f03c0#32]

theorem sl_new : Slice 0x16f8 wNew := by unfold Slice wNew; decide +kernel

theorem keyed_eq (pl : Placement) (k : Kind) (kb c : List (BitVec 8)) (tl : Nat) :
    ctxKeyed (splice c 0 (unpack64 (k.table pl))) kb tl = ctxAfterInit pl k kb tl c := by
  rw [unpack64_leN]
  unfold ctxKeyed ctxAfterInit splice
  have l8 : (leN 8 (k.table pl).toNat).length = 8 := leN_length _ _
  simp only [List.take_zero, List.nil_append, Nat.zero_add, l8]
  rw [List.take_left' l8, List.drop_append, List.drop_append, l8,
    List.drop_of_length_le (show (leN 8 (k.table pl).toNat).length ≤ 40 by omega),
    List.drop_of_length_le (show (leN 8 (k.table pl).toNat).length ≤ 569 by omega)]
  simp [List.drop_drop]

theorem libAfter_mono {env : LibEnv} {P Q : ErrQ → Prop} (h : ∀ s, P s → Q s) {m : Memory}
    {F : SepProp} (hm : m ⊨ libStateAfter repC env P ∗ F) : m ⊨ libStateAfter repC env Q ∗ F := by
  unfold libStateAfter at hm ⊢
  rw [sepExists_sepConj, sat_sepExists] at hm ⊢
  obtain ⟨s, hs⟩ := hm
  rw [sepConj_assoc, sat_pure_sep] at hs
  refine ⟨s, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨h s hs.1, hs.2⟩

/-- The registers after `EVP_AEAD_CTX_new` restores them. -/
abbrev restored (r : BitVec 5 → BitVec 64) (a20 a19 a23 a22 a21 a29 a30 : BitVec 64) :
    BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd (upd r 20#5 a20) 19#5 a19) 23#5 a23) 22#5 a22) 21#5 a21) 29#5 a29)
    30#5 a30

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- The epilogue of `EVP_AEAD_CTX_new`. -/
theorem new_epi (hP : bsslAeadLib.Placeable env.pl) {s1 : State} (hrun : s1.status = .Running)
    {M : Memory} (hC : (P env.pl ex).CodeLoaded M) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64)
    {a29 a30 a23 w a22 a21 a20 a19 : BitVec 64} {G : SepProp}
    (hm : M ⊨ (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a23) ∗
      ((sp + 16#64 + 8#64) ↦₆₄ w) ∗ ((sp + 32#64) ↦₆₄ a22) ∗ ((sp + 32#64 + 8#64) ↦₆₄ a21) ∗
      ((sp + 48#64) ↦₆₄ a20) ∗ ((sp + 48#64 + 8#64) ↦₆₄ a19) ∗ G)
    (h : Q (mkS s1 a30 (restored r a20 a19 a23 a22 a21 a29 a30) (sp + 64#64) ps M v)) :
    Reach cpu (P env.pl ex) (St env.pl s1 0x17b8 r sp ps M v) Q := by
  have S := sl_new
  obtain ⟨v29, c29, v30, c30⟩ := pop2 (a := sp) (v := a29) (w := a30) (m := M)
    (F := ((sp + 16#64) ↦₆₄ a23) ∗ ((sp + 16#64 + 8#64) ↦₆₄ w) ∗ ((sp + 32#64) ↦₆₄ a22) ∗
      ((sp + 32#64 + 8#64) ↦₆₄ a21) ∗ ((sp + 48#64) ↦₆₄ a20) ∗ ((sp + 48#64 + 8#64) ↦₆₄ a19) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨v22, c22, v21, c21⟩ := pop2 (a := sp + 32#64) (v := a22) (w := a21) (m := M)
    (F := (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a23) ∗
      ((sp + 16#64 + 8#64) ↦₆₄ w) ∗ ((sp + 48#64) ↦₆₄ a20) ∗ ((sp + 48#64 + 8#64) ↦₆₄ a19) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨v20, c20, v19, c19⟩ := pop2 (a := sp + 48#64) (v := a20) (w := a19) (m := M)
    (F := (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a23) ∗
      ((sp + 16#64 + 8#64) ↦₆₄ w) ∗ ((sp + 32#64) ↦₆₄ a22) ∗ ((sp + 32#64 + 8#64) ↦₆₄ a21) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨v23, c23, -⟩ := sat64_read (show M ⊨ ((sp + 16#64) ↦₆₄ a23) ∗ ((sp ↦₆₄ a29) ∗
    ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64 + 8#64) ↦₆₄ w) ∗ ((sp + 32#64) ↦₆₄ a22) ∗
    ((sp + 32#64 + 8#64) ↦₆₄ a21) ∗ ((sp + 48#64) ↦₆₄ a20) ∗ ((sp + 48#64 + 8#64) ↦₆₄ a19) ∗ G)
    from Satisfies.of_eq hm (by ac_rfl))
  refine go hP hrun hC (F := 0x16f8) S 48 _ (by rfl)
    (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 48#64 hal c20 c19) ?_
  rw [A4, v20, v19]
  refine go hP hrun hC (F := 0x16f8) S 49 _ (by rfl)
    (ex_ldr64_sp 23#5 (by decide) 16#64 hal c23) ?_
  rw [A4, v23]
  refine go hP hrun hC (F := 0x16f8) S 50 _ (by rfl)
    (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 32#64 hal c22 c21) ?_
  rw [A4, v22, v21]
  refine go hP hrun hC (F := 0x16f8) S 51 _ (by rfl)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x40#64 hal c29 c30) ?_
  rw [A4, v29, v30]
  refine go hP hrun hC (F := 0x16f8) S 52 _ (by rfl) ex_ret ?_
  rw [show upd (upd (upd (upd (upd (upd (upd r 20#5 a20) 19#5 a19) 23#5 a23) 22#5 a22) 21#5 a21)
    29#5 a29) 30#5 a30 30#5 = a30 from upd_same _ _ _]
  exact Reach.done h

/-- Release the block and return `NULL`. -/
theorem new_fail (hE : EnvOk cpu env ex) {s1 : State} (hrun : s1.status = .Running)
    {M : Memory} (hC : (P env.pl ex).CodeLoaded M) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64)
    {p : BitVec 64} (p0 : p ≠ 0#64) (r23 : r 23#5 = p) {c : List (BitVec 8)} (hc : c.length = 576)
    {G : SepProp}
    (hm : M ⊨ (p ↦ₛ c) ∗ opensslBlock env.A p 576 ∗ env.A.pool ∗ memRegion (sp - 4128#64) 4128 ∗
      Lent env.pl ∗ G)
    (h : ∀ (sf : State) (r' : BitVec 5 → BitVec 64), sf.status = .Running →
      (P env.pl ex).CodeLoaded sf.mem → r' 0#5 = 0#64 →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → r' j = r j) →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
        (sf.vregs.regs j).truncate 64 = (v j).truncate 64) →
      (sf.mem ⊨ env.A.pool ∗ memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) (St env.pl sf 0x17b8 r' sp sf.pstate sf.mem sf.vregs.regs) Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 0x17a8 r sp ps M v) Q := by
  have hP := placeable hE
  have S := sl_new
  refine go hP hrun hC (F := 0x16f8) S 44 _ (by rfl) (ex_mov 0#5 23#5 (by decide) (by decide)) ?_
  rw [A4, r23]
  have z : p + BitVec.ofNat 64 0 = p := by simp
  obtain ⟨cw, m1⟩ := sat_write64' hm 0 (by omega) 0#64
  rw [z] at cw m1
  have z1 : upd r 0#5 p 23#5 + 0#64 = p := by
    rw [upd_ne _ _ (show (23#5 : BitVec 5) ≠ 0#5 by decide), r23]; simp
  refine goC hP hrun hC (F := 0x16f8) S 45 _ (by rfl)
    (ex_str64_xzr 23#5 (by decide) 0#64 (by rw [z1]; exact cw)) (fun hC1 => ?_)
  rw [z1] at hC1 ⊢
  rw [A4]
  generalize M.write64 p 0#64 = M1 at m1 hC1 ⊢
  refine go_call hP hrun hC1 (F := 0x16f8) S 46 0x17b0 0x271c "OPENSSL_free" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  have hlen' : (splice c 0 (unpack64 0#64)).length = 576 := by
    rw [splice_length _ _ _ (by simp [hc]), hc]
  have hb : (p ↦ₛ splice c 0 (unpack64 0#64)) ⊢ memRegion p 576 := by
    have := bytes_entails_memRegion p (splice c 0 (unpack64 0#64))
    rwa [hlen'] at this
  have m2 := sat_sep_mono m1 hb
  refine call_free hE p 576 G hrun hal hC1 (by simp [upd]) (by
    rw [if_neg p0]; exact Satisfies.of_eq m2 (by ac_rfl)) (fun sf hret hpost => ?_)
  have hrunf := hret.running
  have hCf := hret.code
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl (0x17b0 + 4)) (upd_same _ _ _)) ?_
  refine go hP hrunf hCf (F := 0x16f8) S 47 _ (by rfl) (ex_mov_xzr 0#5 (by decide)) ?_
  rw [A4]
  refine h sf _ hrunf hCf (upd_same _ _ _) (fun j h1 h2 => ?_) hret.vkept hpost
  have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
  rw [upd_low 0#5 _ j h1, hret.kept j h1 h2, upd_ne _ _ n30, upd_low 0#5 _ j h1]

end ChachaPolyApi

end
end

section
section
/-! `EVP_AEAD_CTX_new`: the whole function, and the life cycle. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace ChachaPolyApi

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl

/-- The eight saved words of `EVP_AEAD_CTX_new`. -/
abbrev newStk (sp : BitVec 64) (a29 a30 a23 w a22 a21 a20 a19 : BitVec 64) : SepProp :=
  (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ ((sp + 16#64) ↦₆₄ a23) ∗ ((sp + 16#64 + 8#64) ↦₆₄ w) ∗
    ((sp + 32#64) ↦₆₄ a22) ∗ ((sp + 32#64 + 8#64) ↦₆₄ a21) ∗ ((sp + 48#64) ↦₆₄ a20) ∗
    ((sp + 48#64 + 8#64) ↦₆₄ a19)

theorem ctx_new (k : Kind) :
    publicOkAll "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k) := by
  refine publicOkAll_of 0x16f8 (by unfold bsslAeadLib; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (codeOkAll_of' fun cpu env ex x R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  obtain ⟨kb, roK, q⟩ := x
  have hfr : fr "EVP_AEAD_CTX_new" = 4352 := rfl
  simp only [ctxNewSpec, Spec.allowOom, hfr, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨htab, hlen⟩, hm⟩ := hpre
  change s0.regs.regs 0#5 = k.table env.pl at htab
  change (s0.regs.regs 2#5).toNat = kb.length at hlen
  have x1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have x3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  rw [x1] at hm
  have S := sl_new
  have hsplit : memRegion (s0.sp - 4352#64) 4352 ⊢ memRegion (s0.sp - 4352#64) 4288 ∗
      (memRegion (s0.sp - 64#64) 16 ∗ memRegion (s0.sp - 64#64 + 16#64) 16 ∗
        memRegion (s0.sp - 64#64 + 32#64) 16 ∗ memRegion (s0.sp - 64#64 + 48#64) 16) := by
    have h1 := memRegion_split (s0.sp - 4352#64) 4288 64 (by omega)
    rw [show s0.sp - 4352#64 + BitVec.ofNat 64 4288 = s0.sp - 64#64 by bv_omega] at h1
    have h2 := memRegion_split (s0.sp - 64#64) 16 48 (by omega)
    have h3 := memRegion_split (s0.sp - 64#64 + 16#64) 16 32 (by omega)
    have h4 := memRegion_split (s0.sp - 64#64 + 32#64) 16 16 (by omega)
    rw [show s0.sp - 64#64 + BitVec.ofNat 64 16 = s0.sp - 64#64 + 16#64 by rfl] at h2
    rw [show s0.sp - 64#64 + 16#64 + BitVec.ofNat 64 16 = s0.sp - 64#64 + 32#64 by bv_omega] at h3
    rw [show s0.sp - 64#64 + 32#64 + BitVec.ofNat 64 16 = s0.sp - 64#64 + 48#64 by bv_omega] at h4
    exact Entails.trans h1 (sepConj_mono (Entails.refl _) (Entails.trans h2 (sepConj_mono
      (Entails.refl _) (Entails.trans h3 (sepConj_mono (Entails.refl _) h4)))))
  have hm1 := sat_sep_mono (show s0.mem ⊨ memRegion (s0.sp - 4352#64) 4352 ∗
    (bytesIn roK (s0.regs.regs 1#5) kb ∗ libState repC env q ∗ Lent env.pl ∗ R) from
    Satisfies.of_eq hm (by ac_rfl)) hsplit
  have hsp : s0.sp + 0xffffffffffffffc0#64 = s0.sp - 64#64 := by bv_omega
  have hsp64 : s0.sp - 64#64 + 64#64 = s0.sp := by bv_omega
  have hal' : (s0.sp - 64#64) &&& 0b1111#64 = 0#64 := align_sub _ 64 (by decide) (by decide) hal
  -- prologue: the four stores
  obtain ⟨w1, w2, m2⟩ := push2 (show s0.mem ⊨ memRegion (s0.sp - 64#64) 16 ∗
    (memRegion (s0.sp - 64#64 + 16#64) 16 ∗ memRegion (s0.sp - 64#64 + 32#64) 16 ∗
    memRegion (s0.sp - 64#64 + 48#64) 16 ∗ memRegion (s0.sp - 4352#64) 4288 ∗
    bytesIn roK (s0.regs.regs 1#5) kb ∗ libState repC env q ∗ Lent env.pl ∗ R) from
    Satisfies.of_eq hm1 (by ac_rfl)) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  refine goC hP hrun hCL S 0 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffc0#64 hal
      (by rw [hsp]; exact w1) (by rw [hsp]; exact w2)) (fun hC1 => ?_)
  rw [hsp] at hC1 ⊢
  rw [A4]
  generalize (s0.mem.write64 (s0.sp - 64#64) (s0.regs.regs 29#5)).write64
    (s0.sp - 64#64 + 8#64) (s0.regs.regs 30#5) = M1 at m2 hC1 ⊢
  obtain ⟨w3, w4, m3⟩ := push2 (show M1 ⊨ memRegion (s0.sp - 64#64 + 32#64) 16 ∗
    (memRegion (s0.sp - 64#64 + 16#64) 16 ∗ memRegion (s0.sp - 64#64 + 48#64) 16 ∗
    ((s0.sp - 64#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 64#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
    memRegion (s0.sp - 4352#64) 4288 ∗
    bytesIn roK (s0.regs.regs 1#5) kb ∗ libState repC env q ∗ Lent env.pl ∗ R) from
    Satisfies.of_eq m2 (by ac_rfl)) (s0.regs.regs 22#5) (s0.regs.regs 21#5)
  refine goC hP hrun hC1 S 1 _ (by rfl)
    (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 32#64 hal' w3 w4) (fun hC2 => ?_)
  rw [A4]
  generalize (M1.write64 (s0.sp - 64#64 + 32#64) (s0.regs.regs 22#5)).write64
    (s0.sp - 64#64 + 32#64 + 8#64) (s0.regs.regs 21#5) = M2 at m3 hC2 ⊢
  refine go hP hrun hC2 S 2 _ (by rfl) (ex_mov 22#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 3 _ (by rfl) (ex_movz32 0#5 (by decide) 0x240#16) ?_
  rw [A4]
  obtain ⟨u, w, m4⟩ := sat_region16 (show M2 ⊨ memRegion (s0.sp - 64#64 + 16#64) 16 ∗
    (memRegion (s0.sp - 64#64 + 48#64) 16 ∗ ((s0.sp - 64#64) ↦₆₄ s0.regs.regs 29#5) ∗
    ((s0.sp - 64#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
    ((s0.sp - 64#64 + 32#64) ↦₆₄ s0.regs.regs 22#5) ∗
    ((s0.sp - 64#64 + 32#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗ memRegion (s0.sp - 4352#64) 4288 ∗
    bytesIn roK (s0.regs.regs 1#5) kb ∗ libState repC env q ∗ Lent env.pl ∗ R) from
    Satisfies.of_eq m3 (by ac_rfl))
  have cw23 := (sat64_read m4).2.2
  have m5 := sat64_write m4 (s0.regs.regs 23#5)
  have e23 : ∀ a b : BitVec 64, upd (upd s0.regs.regs 22#5 a) 0#5 b 23#5 = s0.regs.regs 23#5 := by
    intro a b; simp [upd]
  refine goC hP hrun hC2 S 4 _ (by rfl) (ex_str64_sp 23#5 (by decide) 16#64 hal' cw23)
    (fun hC3 => ?_)
  rw [e23] at hC3 ⊢
  rw [A4]
  generalize M2.write64 (s0.sp - 64#64 + 16#64) (s0.regs.regs 23#5) = M3 at m5 hC3 ⊢
  refine go hP hrun hC3 S 5 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  refine go hP hrun hC3 S 6 _ (by rfl) (ex_mov 21#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  obtain ⟨w5, w6, m6⟩ := push2 (show M3 ⊨ memRegion (s0.sp - 64#64 + 48#64) 16 ∗
    (((s0.sp - 64#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 64#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
    ((s0.sp - 64#64 + 16#64) ↦₆₄ s0.regs.regs 23#5) ∗ ((s0.sp - 64#64 + 16#64 + 8#64) ↦₆₄ w) ∗
    ((s0.sp - 64#64 + 32#64) ↦₆₄ s0.regs.regs 22#5) ∗
    ((s0.sp - 64#64 + 32#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗ memRegion (s0.sp - 4352#64) 4288 ∗
    bytesIn roK (s0.regs.regs 1#5) kb ∗ libState repC env q ∗ Lent env.pl ∗ R) from
    Satisfies.of_eq m5 (by ac_rfl)) (s0.regs.regs 20#5) (s0.regs.regs 19#5)
  have e20 : ∀ a b c d : BitVec 64,
      upd (upd (upd (upd s0.regs.regs 22#5 a) 0#5 b) 29#5 c) 21#5 d 20#5 = s0.regs.regs 20#5 := by
    intro a b c d; simp [upd]
  have e19 : ∀ a b c d : BitVec 64,
      upd (upd (upd (upd s0.regs.regs 22#5 a) 0#5 b) 29#5 c) 21#5 d 19#5 = s0.regs.regs 19#5 := by
    intro a b c d; simp [upd]
  refine goC hP hrun hC3 S 7 _ (by rfl)
    (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 48#64 hal' w5 w6) (fun hC4 => ?_)
  rw [e20, e19] at hC4 ⊢
  rw [A4]
  generalize (M3.write64 (s0.sp - 64#64 + 48#64) (s0.regs.regs 20#5)).write64
    (s0.sp - 64#64 + 48#64 + 8#64) (s0.regs.regs 19#5) = M at m6 hC4 ⊢
  refine go hP hrun hC4 S 8 _ (by rfl) (ex_mov 19#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC4 S 9 _ (by rfl) (ex_mov 20#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go_call hP hrun hC4 (F := 0x16f8) S 10 0x1720 0x26a4 "OPENSSL_malloc" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  obtain ⟨r, hr⟩ : ∃ r : BitVec 5 → BitVec 64, r = upd (upd (upd (upd (upd (upd (upd s0.regs.regs
    22#5 (s0.regs.regs 0#5)) 0#5 576#64) 29#5 (s0.sp - 64#64)) 21#5 (s0.regs.regs 1#5)) 19#5
    (s0.regs.regs 3#5)) 20#5 (s0.regs.regs 2#5)) 30#5 (A env.pl 0x1724) := ⟨_, rfl⟩
  refine Reach.congr (show mkS s0 (A env.pl 0x26a4) r (s0.sp - 64#64) s0.pstate M s0.vregs.regs = _ by
    rw [hr]
    congr 1
    funext j
    simp only [upd]
    split_ifs <;> first
      | rfl
      | exact A4 _ _
      | (subst_vars; simp_all)
      | simp) ?_
  have r0 : r 0#5 = 576#64 := by rw [hr]; simp [upd]
  have r30 : r 30#5 = A env.pl 0x1724 := by rw [hr]; simp [upd]
  have r22 : r 22#5 = k.table env.pl := by rw [hr]; simp [upd, htab]
  have r21 : r 21#5 = s0.regs.regs 1#5 := by rw [hr]; simp [upd]
  have r20 : r 20#5 = s0.regs.regs 2#5 := by rw [hr]; simp [upd]
  have r19 : r 19#5 = s0.regs.regs 3#5 := by rw [hr]; simp [upd]
  have rk : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → r j = s0.regs.regs j := by
    intro j h1 h2
    have ne : ∀ i : BitVec 5, i.toNat < 24 ∨ 29 ≤ i.toNat → j ≠ i := by
      rintro i hi rfl; omega
    rw [hr, upd_ne _ _ (ne 30#5 (by decide)), upd_ne _ _ (ne 20#5 (by decide)),
      upd_ne _ _ (ne 19#5 (by decide)), upd_ne _ _ (ne 21#5 (by decide)),
      upd_ne _ _ (ne 29#5 (by decide)), upd_ne _ _ (ne 0#5 (by decide)),
      upd_ne _ _ (ne 22#5 (by decide))]
  have hsp4288 : s0.sp - 64#64 - 4288#64 = s0.sp - 4352#64 := by bv_omega
  -- the common end
  have hjoin : ∀ w' : BitVec 64, newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
        (s0.regs.regs 23#5) w' (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5)
        (s0.regs.regs 19#5) ∗ memRegion (s0.sp - 4352#64) 4288 ⊢
      memRegion (s0.sp - 4352#64) 4352 := by
    intro w'
    have p2 : ∀ a x y : BitVec 64, (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ⊢ memRegion a 16 := words16
    have h64 : newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
        (s0.regs.regs 23#5) w' (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5)
        (s0.regs.regs 19#5) ⊢ memRegion (s0.sp - 64#64) 64 := by
      have hg : newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
          (s0.regs.regs 23#5) w' (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5)
          (s0.regs.regs 19#5) =
          ((((s0.sp - 64#64) ↦₆₄ s0.regs.regs 29#5) ∗
              ((s0.sp - 64#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
            ((((s0.sp - 64#64 + 16#64) ↦₆₄ s0.regs.regs 23#5) ∗
              ((s0.sp - 64#64 + 16#64 + 8#64) ↦₆₄ w')) ∗
            ((((s0.sp - 64#64 + 32#64) ↦₆₄ s0.regs.regs 22#5) ∗
              ((s0.sp - 64#64 + 32#64 + 8#64) ↦₆₄ s0.regs.regs 21#5)) ∗
            (((s0.sp - 64#64 + 48#64) ↦₆₄ s0.regs.regs 20#5) ∗
              ((s0.sp - 64#64 + 48#64 + 8#64) ↦₆₄ s0.regs.regs 19#5))))) := by
        unfold newStk; ac_rfl
      rw [hg]
      refine Entails.trans (sepConj_mono (p2 _ _ _) (sepConj_mono (p2 _ _ _)
        (sepConj_mono (p2 _ _ _) (p2 _ _ _)))) ?_
      have m3' : memRegion (s0.sp - 64#64 + 32#64) 16 ∗ memRegion (s0.sp - 64#64 + 48#64) 16 ⊢
          memRegion (s0.sp - 64#64 + 32#64) 32 :=
        memRegion_merge _ _ 16 16 (by bv_omega) (by omega) (by omega)
      have m2' : memRegion (s0.sp - 64#64 + 16#64) 16 ∗ memRegion (s0.sp - 64#64 + 32#64) 32 ⊢
          memRegion (s0.sp - 64#64 + 16#64) 48 :=
        memRegion_merge _ _ 16 32 (by bv_omega) (by omega) (by omega)
      have m1' : memRegion (s0.sp - 64#64) 16 ∗ memRegion (s0.sp - 64#64 + 16#64) 48 ⊢
          memRegion (s0.sp - 64#64) 64 :=
        memRegion_merge _ _ 16 48 (by rfl) (by omega) (by omega)
      exact Entails.trans (sepConj_mono (Entails.refl _) (Entails.trans (sepConj_mono
        (Entails.refl _) m3') m2')) m1'
    rw [sepConj_comm]
    exact Entails.trans (sepConj_mono (Entails.refl _) h64)
      (memRegion_merge _ _ 4288 64 (by bv_omega) (by omega) (by omega))
  have hdone : ∀ (sf : State) (r' : BitVec 5 → BitVec 64) (w' : BitVec 64) (T : SepProp),
      sf.status = .Running → (P env.pl ex).CodeLoaded sf.mem →
      (∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → r' j = s0.regs.regs j) →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
        (sf.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64) →
      (sf.mem ⊨ newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
        (s0.regs.regs 23#5) w' (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5)
        (s0.regs.regs 19#5) ∗ memRegion (s0.sp - 4352#64) 4288 ∗
        bytesIn roK (s0.regs.regs 1#5) kb ∗ T ∗ Lent env.pl ∗ R) →
      (∀ m : Memory, (m ⊨ T ∗ (memRegion (s0.sp - 4352#64) 4352 ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ Lent env.pl ∗ R)) →
        m ⊨ (if r' 0#5 = 0#64 then
            libStateAfter repC env fun q' =>
              (env.reliable = false ∧ Pushed false q eMallocFailure q') ∨
                ∃ e, initErr kb.length (s0.regs.regs 3#5).toNat = some e ∧ Pushed env.reliable q e q'
          else
            ⌜initErr kb.length (s0.regs.regs 3#5).toNat = none⌝ ∗
              UserSpace.within (opensslBlock env.A (r' 0#5) ctxSize ∗
                (r' 0#5 ↦ₛ ctxAfterInit env.pl k kb (effTagLen (s0.regs.regs 3#5).toNat)
                  (zeros ctxSize))) ∗ libState repC env q) ∗
          (memRegion (s0.sp - 4352#64) 4352 ∗ bytesIn roK (s0.regs.regs 1#5) kb ∗
            Lent env.pl ∗ R)) →
      Reach cpu (P env.pl ex) (St env.pl sf 0x17b8 r' (s0.sp - 64#64) sf.pstate sf.mem
        sf.vregs.regs) (Outcome env.pl (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k cpu env)
          (kb, roK, q) R s0) := by
    intro sf r' w' T hrunf hCf kk vk hmem hpost
    refine new_epi hP hrunf hCf hal' (a29 := s0.regs.regs 29#5) (a30 := s0.regs.regs 30#5)
      (a23 := s0.regs.regs 23#5) (w := w') (a22 := s0.regs.regs 22#5) (a21 := s0.regs.regs 21#5)
      (a20 := s0.regs.regs 20#5) (a19 := s0.regs.regs 19#5)
      (G := memRegion (s0.sp - 4352#64) 4288 ∗ bytesIn roK (s0.regs.regs 1#5) kb ∗ T ∗
        Lent env.pl ∗ R) (Satisfies.of_eq hmem (by unfold newStk; ac_rfl)) ?_
    refine outcome_of_done (done_of_mkS hrunf rfl hsp64 (fun j h1 h2 => ?_) vk ?_)
    · have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
      unfold restored
      by_cases c29 : j = 29#5
      · subst c29; simp [upd]
      by_cases c19 : j = 19#5
      · subst c19; simp [upd]
      by_cases c20 : j = 20#5
      · subst c20; simp [upd]
      by_cases c21 : j = 21#5
      · subst c21; simp [upd]
      by_cases c22 : j = 22#5
      · subst c22; simp [upd]
      by_cases c23 : j = 23#5
      · subst c23; simp [upd]
      rw [upd_ne _ _ n30, upd_ne _ _ c29, upd_ne _ _ c21, upd_ne _ _ c22, upd_ne _ _ c23,
        upd_ne _ _ c19, upd_ne _ _ c20]
      have n : ∀ i : BitVec 5, j ≠ i → j.toNat ≠ i.toNat :=
        fun i h e => h (BitVec.eq_of_toNat_eq e)
      have a1 := n _ c19; have a2 := n _ c20; have a3 := n _ c21
      have a4 := n _ c22; have a5 := n _ c23; have a6 := n _ c29
      simp only [BitVec.toNat_ofNat] at a1 a2 a3 a4 a5 a6
      exact kk j (by omega) (by omega)
    · have x0' : (mkS sf (s0.regs.regs 30#5)
          (restored r' (s0.regs.regs 20#5) (s0.regs.regs 19#5) (s0.regs.regs 23#5)
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 29#5) (s0.regs.regs 30#5))
          (s0.sp - 64#64 + 64#64) sf.pstate sf.mem sf.vregs.regs).readReg64 .x0 = r' 0#5 := by
        simp [mkS, State.readReg64, RegFile.read, restored, upd]
      have h1 := sat_sep_mono (show sf.mem ⊨ (newStk (s0.sp - 64#64) (s0.regs.regs 29#5)
          (s0.regs.regs 30#5) (s0.regs.regs 23#5) w' (s0.regs.regs 22#5) (s0.regs.regs 21#5)
          (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗ memRegion (s0.sp - 4352#64) 4288) ∗
          (bytesIn roK (s0.regs.regs 1#5) kb ∗ T ∗ Lent env.pl ∗ R) from
        Satisfies.of_eq hmem (by ac_rfl)) (hjoin w')
      have h2 := hpost sf.mem (Satisfies.of_eq h1 (by ac_rfl))
      simp only [ctxNewSpec, Spec.allowOom, hfr, frame, stackFrame, x0', x1, x3]
      exact Satisfies.of_eq h2 (by ac_rfl)
  have oomR : ∀ (sf : State) (F : SepProp), sf.status = .OutOfMemory → (sf.mem ⊨ R ∗ F) →
      Outcome env.pl (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k cpu env) (kb, roK, q) R s0 sf := by
    intro sf F hs h
    refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
    show sf.mem ⊨ ⌜True⌝ ∗ R
    rw [sat_pure_sep]
    exact ⟨trivial, sat_left h⟩
  refine call_malloc hEnv q
    (newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
      (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
      bytesIn roK (s0.regs.regs 1#5) kb ∗ R) hrun hal' hC4 r0
    (by rw [hsp4288]; exact Satisfies.of_eq m6 (by unfold newStk; ac_rfl)) ?_ ?_ ?ho
  case ho =>
    intro sf hs hF
    exact oomR sf _ hs (Satisfies.of_eq hF (show _ = R ∗ (newStk (s0.sp - 64#64) (s0.regs.regs 29#5)
      (s0.regs.regs 30#5) (s0.regs.regs 23#5) w (s0.regs.regs 22#5) (s0.regs.regs 21#5)
      (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗ bytesIn roK (s0.regs.regs 1#5) kb) by ac_rfl))
  · -- allocation failed
    intro sf hret h0 hrel hpost
    rw [hsp4288] at hpost
    have hrunf := hret.running
    have hCf := hret.code
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 0x1724) r30) ?_
    refine go hP hrunf hCf (F := 0x16f8) S 11 _ (by rfl) (ex_cbz 0#5 (by decide) 148#64) ?_
    rw [if_pos h0, Abr env.pl (0x16f8 + 4 * 11) 0x17b8 148#64 (by decide)]
    refine hdone sf _ w (libPushed repC env q eMallocFailure) hrunf hCf
      (fun j h1 h2 => ?_) hret.vkept (Satisfies.of_eq hpost (by ac_rfl)) (fun m hm' => ?_)
    · exact (hret.kept j (by omega) (by omega)).trans (rk j h1 h2)
    · rw [if_pos h0]
      refine libAfter_mono (fun s hs => Or.inl ⟨hrel, ?_⟩) hm'
      rwa [hrel] at hs
  · -- allocated
    intro sf hret hne hpost
    rw [hsp4288] at hpost
    have hrunf := hret.running
    have hCf := hret.code
    generalize hp : sf.regs.regs 0#5 = p at hne hpost
    have hs1 := sat_sep_mono (show sf.mem ⊨ UserSpace.within (opensslBlock env.A p 576 ∗
        memRegion p 576) ∗ (libState repC env q ∗ memRegion (s0.sp - 4352#64) 4288 ∗ Lent env.pl ∗
        newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
          (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
        bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hpost (by ac_rfl))
      (within_split _ _)
    have haddr : ∀ j, j < 576 → UserSpace.Addr (p + BitVec.ofNat 64 j) :=
      addr_of_within (by omega) (show sf.mem ⊨ UserSpace.within (memRegion p 576) ∗
        (UserSpace.within (opensslBlock env.A p 576) ∗ libState repC env q ∗
        memRegion (s0.sp - 4352#64) 4288 ∗ Lent env.pl ∗
        newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
          (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
        bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hs1 (by ac_rfl))
    have hs2 := sat_sep_mono (show sf.mem ⊨ UserSpace.within (memRegion p 576) ∗
        (UserSpace.within (opensslBlock env.A p 576) ∗ libState repC env q ∗
        memRegion (s0.sp - 4352#64) 4288 ∗ Lent env.pl ∗
        newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
          (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
        bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hs1 (by ac_rfl)) (within_drop _)
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 0x1724) r30) ?_
    refine go hP hrunf hCf (F := 0x16f8) S 11 _ (by rfl) (ex_cbz 0#5 (by decide) 148#64) ?_
    rw [if_neg (by rw [hp]; exact hne), A4]
    refine go hP hrunf hCf (F := 0x16f8) S 12 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
    rw [A4]
    refine go hP hrunf hCf (F := 0x16f8) S 13 _ (by rfl) (ex_movz32 2#5 (by decide) 0x240#16) ?_
    rw [A4]
    refine go hP hrunf hCf (F := 0x16f8) S 14 _ (by rfl) (ex_mov 23#5 0#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go_hook hP hrunf hCf (F := 0x16f8) S 15 0x1734 "memset" (by decide +kernel)
      (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
    obtain ⟨r2, hr2⟩ : ∃ r2 : BitVec 5 → BitVec 64, r2 = upd (upd (upd (upd sf.regs.regs 1#5 0#64)
      2#5 576#64) 23#5 p) 30#5 (A env.pl 0x1738) := ⟨_, rfl⟩
    refine Reach.congr (show mkS sf (env.pl.ρ "memset") r2 (s0.sp - 64#64) sf.pstate sf.mem
        sf.vregs.regs = _ by
      rw [hr2]
      congr 1
      funext j
      have z0 : upd (upd sf.regs.regs 1#5 0#64) 2#5 576#64 0#5 = p := by simp [upd, hp]
      simp only [upd]
      split_ifs <;> first
        | rfl
        | exact A4 _ _
        | (subst_vars; simp_all [upd])
        | simp) ?_
    have q0 : r2 0#5 = p := by rw [hr2]; simp [upd, hp]
    have q1 : r2 1#5 = 0#64 := by rw [hr2]; simp [upd]
    have q2 : r2 2#5 = 576#64 := by rw [hr2]; simp [upd]
    have q23 : r2 23#5 = p := by rw [hr2]; simp [upd]
    have q30 : r2 30#5 = A env.pl 0x1738 := by rw [hr2]; simp [upd]
    have qk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 23#5 → r2 j = r j := by
      intro j h1 h2 n23
      have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
      rw [hr2, upd_ne _ _ n30, upd_ne _ _ n23, upd_low 2#5 _ j h1, upd_low 1#5 _ j h1]
      exact hret.kept j h1 h2
    have hmsplit : memRegion (s0.sp - 4352#64) 4288 ⊢ memRegion (s0.sp - 4352#64) 192 ∗
        memRegion (s0.sp - 64#64 - 4096#64) 4096 := by
      have h1 := memRegion_split (s0.sp - 4352#64) 192 4096 (by omega)
      rwa [show s0.sp - 4352#64 + BitVec.ofNat 64 192 = s0.sp - 64#64 - 4096#64 by bv_omega] at h1
    have hs3 := sat_sep_mono (show sf.mem ⊨ memRegion (s0.sp - 4352#64) 4288 ∗
        (memRegion p 576 ∗ UserSpace.within (opensslBlock env.A p 576) ∗ libState repC env q ∗
        Lent env.pl ∗ newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
          (s0.regs.regs 23#5) w (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5)
          (s0.regs.regs 19#5) ∗ bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from
      Satisfies.of_eq hs2 (by ac_rfl)) hmsplit
    have hreg : (mkS sf (env.pl.ρ "memset") r2 (s0.sp - 64#64) sf.pstate sf.mem
          sf.vregs.regs).readReg64 .x0 = p ∧
        ((mkS sf (env.pl.ρ "memset") r2 (s0.sp - 64#64) sf.pstate sf.mem
          sf.vregs.regs).readReg32 .x1).truncate 8 = 0#8 ∧
        ((mkS sf (env.pl.ρ "memset") r2 (s0.sp - 64#64) sf.pstate sf.mem
          sf.vregs.regs).readReg64 .x2).toNat = 576 := by
      refine ⟨q0, ?_, ?_⟩
      · show ((r2 1#5).truncate 32).truncate 8 = 0#8
        rw [q1]; rfl
      · show (r2 2#5).toNat = 576
        rw [q2]; rfl
    refine hook_entry (linkOk hEnv) extern_memset cryptoMemsetSpec (p, 0#8, 576)
      (memset_hook (hooksOk hEnv)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (memRegion (s0.sp - 4352#64) 192 ∗ UserSpace.within (opensslBlock env.A p 576) ∗
        libState repC env q ∗ Lent env.pl ∗ newStk (s0.sp - 64#64) (s0.regs.regs 29#5)
          (s0.regs.regs 30#5) (s0.regs.regs 23#5) w (s0.regs.regs 22#5) (s0.regs.regs 21#5)
          (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗ bytesIn roK (s0.regs.regs 1#5) kb ∗ R)
      hrunf hal' hCf ?_ ?_
    · refine Satisfies.of_eq (P := ⌜_⌝ ∗ (memRegion p 576 ∗
        memRegion (s0.sp - 64#64 - 4096#64) 4096 ∗ memRegion (s0.sp - 4352#64) 192 ∗
        UserSpace.within (opensslBlock env.A p 576) ∗ libState repC env q ∗ Lent env.pl ∗
        newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
          (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
        bytesIn roK (s0.regs.regs 1#5) kb ∗ R))
        (sat_pure_sep.mpr ⟨hreg, Satisfies.of_eq hs3 (by ac_rfl)⟩) ?_
      simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp, sepConj_assoc]
    intro sg hret2 hpost2
    have hrung := hret2.running
    have hCg := hret2.code
    have h1 : sg.mem ⊨ ⌜sg.readReg64 .x0 = p⌝ ∗ ((p ↦ₛ List.replicate 576 0#8) ∗
        memRegion (s0.sp - 64#64 - 4096#64) 4096 ∗ memRegion (s0.sp - 4352#64) 192 ∗
        UserSpace.within (opensslBlock env.A p 576) ∗ libState repC env q ∗ Lent env.pl ∗
        newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
          (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
        bytesIn roK (s0.regs.regs 1#5) kb ∗ R) := by
      refine Satisfies.of_eq hpost2 ?_
      simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp, sepConj_assoc]
    rw [sat_pure_sep] at h1
    have hback : memRegion (s0.sp - 4352#64) 192 ∗ memRegion (s0.sp - 64#64 - 4096#64) 4096 ⊢
        memRegion (s0.sp - 4352#64) 4288 :=
      memRegion_merge _ _ 192 4096 (by bv_omega) (by omega) (by omega)
    have hz : List.replicate 576 0#8 = zeros 576 := rfl
    rw [hz] at h1
    have h2 := sat_sep_mono (show sg.mem ⊨ (memRegion (s0.sp - 4352#64) 192 ∗
        memRegion (s0.sp - 64#64 - 4096#64) 4096) ∗ ((p ↦ₛ zeros 576) ∗
        UserSpace.within (opensslBlock env.A p 576) ∗ libState repC env q ∗ Lent env.pl ∗
        newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
          (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
        bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq h1.2 (by ac_rfl)) hback
    refine Reach.congr (mkS_of_ret hret2 (pc := A env.pl 0x1738) q30) ?_
    have g22 : sg.regs.regs 22#5 = k.table env.pl := by
      rw [hret2.kept 22#5 (by decide) (by decide), qk 22#5 (by decide) (by decide) (by decide), r22]
    have g21 : sg.regs.regs 21#5 = s0.regs.regs 1#5 := by
      rw [hret2.kept 21#5 (by decide) (by decide), qk 21#5 (by decide) (by decide) (by decide), r21]
    have g20 : sg.regs.regs 20#5 = s0.regs.regs 2#5 := by
      rw [hret2.kept 20#5 (by decide) (by decide), qk 20#5 (by decide) (by decide) (by decide), r20]
    have g19 : sg.regs.regs 19#5 = s0.regs.regs 3#5 := by
      rw [hret2.kept 19#5 (by decide) (by decide), qk 19#5 (by decide) (by decide) (by decide), r19]
    have g23 : sg.regs.regs 23#5 = p := by
      rw [hret2.kept 23#5 (by decide) (by decide), q23]
    have gk : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = s0.regs.regs j := by
      intro j a b
      have n23 : j ≠ 23#5 := by rintro rfl; simp at a
      rw [hret2.kept j (by omega) (by omega), qk j (by omega) (by omega) n23, rk j a b]
    have gv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
        (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := fun j a b =>
      (hret2.vkept j a b).trans (hret.vkept j a b)
    generalize hg : sg.regs.regs = rg at g22 g21 g20 g19 g23 gk ⊢
    have hL : sg.mem ⊨ Lent env.pl ∗ (memRegion (s0.sp - 4352#64) 4288 ∗ (p ↦ₛ zeros 576) ∗
        UserSpace.within (opensslBlock env.A p 576) ∗ libState repC env q ∗
        newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
          (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
        bytesIn roK (s0.regs.regs 1#5) kb ∗ R) := Satisfies.of_eq h2 (by ac_rfl)
    have hT := table_readable k hL
    have TF := tableFacts k env.pl
    have hTl := TF.len
    have c1 : sg.mem.canRead (rg 22#5 + 8#64) 8 = true := by
      rw [g22]; exact canRead_at hT 8 8 (by omega)
    have x8 : sg.mem.read64 (rg 22#5 + 8#64) = A env.pl 0x18 := by
      rw [g22]; exact read64_leN hT 8 (by omega) (A env.pl 0x18) TF.init
    refine go hP hrung hCg (F := 0x16f8) S 16 _ (by rfl)
      (ex_ldr64_gpr 8#5 22#5 (by decide) (by decide) 8#64 c1) ?_
    rw [A4, x8]
    refine go hP hrung hCg (F := 0x16f8) S 17 _ (by rfl) (ex_cbz 8#5 (by decide) 52#64) ?_
    rw [if_neg (by rw [upd_same]; exact A_ne_zero hP 0x18 (by omega) (by omega)), A4]
    have c2 : sg.mem.canRead (rg 22#5 + 0#64) 1 = true := by
      rw [g22]; exact canRead_at hT 0 1 (by omega)
    have b0 : sg.mem.read8 (rg 22#5 + 0#64) = 32#8 := by
      have h := read8_of hT 0 (by omega)
      rw [g22, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h]
      have := TF.b0
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have e22 : upd rg 8#5 (A env.pl 0x18) 22#5 = rg 22#5 := upd_ne _ _ (by decide)
    refine go hP hrung hCg (F := 0x16f8) S 18 _ (by rfl)
      (ex_ldrb_off 9#5 22#5 (by decide) (by decide) 0#64 (by rw [e22]; exact c2)) ?_
    rw [A4, e22, b0, show BitVec.zeroExtend 64 (32#8) = 32#64 from rfl]
    refine go hP hrung hCg (F := 0x16f8) S 19 _ (by rfl)
      (ex_cmp_reg 20#5 9#5 (by decide) (by decide)) ?_
    rw [A4]
    have e20' : upd (upd rg 8#5 (A env.pl 0x18)) 9#5 32#64 20#5 = s0.regs.regs 2#5 := by
      simp [upd, g20]
    rw [e20', upd_same]
    refine go hP hrung hCg (F := 0x16f8) S 20 _ (by rfl) (ex_bcond .NE 68#64) ?_
    have hz' : ∀ x y : BitVec 64, ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 =
        !decide (x = y) := by
      intro x y
      show (!((AddWithCarry64 _ _ true).2.z)) = _
      rw [res_eq]
    rw [hz']
    have h32iff : s0.regs.regs 2#5 = 32#64 ↔ kb.length = 32 := by
      rw [← hlen]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
    obtain ⟨r3, hr3⟩ : ∃ r3 : BitVec 5 → BitVec 64,
        r3 = upd (upd rg 8#5 (A env.pl 0x18)) 9#5 32#64 := ⟨_, rfl⟩
    rw [← hr3]
    have t8 : r3 8#5 = A env.pl 0x18 := by rw [hr3]; simp [upd]
    have tk : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → r3 j = rg j := by
      intro j a b; rw [hr3, upd_ne _ _ b, upd_ne _ _ a]
    have t23 : r3 23#5 = p := (tk _ (by decide) (by decide)).trans g23
    have t22 : r3 22#5 = k.table env.pl := (tk _ (by decide) (by decide)).trans g22
    have t21 : r3 21#5 = s0.regs.regs 1#5 := (tk _ (by decide) (by decide)).trans g21
    have t20 : r3 20#5 = s0.regs.regs 2#5 := (tk _ (by decide) (by decide)).trans g20
    have t19 : r3 19#5 = s0.regs.regs 3#5 := (tk _ (by decide) (by decide)).trans g19
    have tkk : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → r3 j = s0.regs.regs j := by
      intro j a b
      have n8 : j ≠ 8#5 := by rintro rfl; simp at a
      have n9 : j ≠ 9#5 := by rintro rfl; simp at a
      exact (tk j n8 n9).trans (gk j a b)
    have hp0 : p ≠ 0#64 := hne
    -- the end of both failing paths: the block is released
    have hfail : ∀ (s2 : State) (r4 : BitVec 5 → BitVec 64) (ps4 : PState) (M4 : Memory)
        (v4 : BitVec 5 → BitVec 128) (bs : List (BitVec 8)) (e : BitVec 32),
        s2.status = .Running → (P env.pl ex).CodeLoaded M4 → r4 23#5 = p →
        (∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → r4 j = s0.regs.regs j) →
        (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          (v4 j).truncate 64 = (s0.vregs.regs j).truncate 64) → bs.length = 576 →
        initErr kb.length (s0.regs.regs 3#5).toNat = some e →
        (M4 ⊨ libPushed repC env q e ∗ (p ↦ₛ bs) ∗ UserSpace.within (opensslBlock env.A p 576) ∗
          memRegion (s0.sp - 4352#64) 4288 ∗ Lent env.pl ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ R) →
        Reach cpu (P env.pl ex) (St env.pl s2 0x17a8 r4 (s0.sp - 64#64) ps4 M4 v4)
          (Outcome env.pl (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k cpu env) (kb, roK, q) R s0) := by
      intro s2 r4 ps4 M4 v4 bs e hrun2 hC2' h23 hk4 hv4 hbs herr hmem
      unfold libPushed libStateAfter at hmem
      rw [sepExists_sepConj, sat_sepExists] at hmem
      obtain ⟨s', hmem⟩ := hmem
      rw [sepConj_assoc, sat_pure_sep] at hmem
      obtain ⟨hpush, hmem⟩ := hmem
      unfold libState at hmem
      have hfsplit : memRegion (s0.sp - 4352#64) 4288 ⊢ memRegion (s0.sp - 4352#64) 160 ∗
          memRegion (s0.sp - 64#64 - 4128#64) 4128 := by
        have h1 := memRegion_split (s0.sp - 4352#64) 160 4128 (by omega)
        rwa [show s0.sp - 4352#64 + BitVec.ofNat 64 160 = s0.sp - 64#64 - 4128#64 by bv_omega] at h1
      have hm5 := sat_sep_mono (show M4 ⊨ memRegion (s0.sp - 4352#64) 4288 ∗
          ((p ↦ₛ bs) ∗ UserSpace.within (opensslBlock env.A p 576) ∗ repC env s' ∗ env.A.pool ∗
          Libc.errnoAny env.ea ∗ Lent env.pl ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hmem (by ac_rfl)) hfsplit
      have hm6 := sat_sep_mono (show M4 ⊨ UserSpace.within (opensslBlock env.A p 576) ∗
          ((p ↦ₛ bs) ∗ repC env s' ∗ env.A.pool ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗
          memRegion (s0.sp - 4352#64) 160 ∗ memRegion (s0.sp - 64#64 - 4128#64) 4128 ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hm5 (by ac_rfl))
        (within_drop _)
      refine new_fail hEnv hrun2 hC2' hal' hp0 h23 (c := bs) hbs
        (G := repC env s' ∗ Libc.errnoAny env.ea ∗ memRegion (s0.sp - 4352#64) 160 ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ R) (Satisfies.of_eq hm6 (by ac_rfl)) ?_
      intro sh r5 hrunh hCh h50 h5k h5v hpost5
      have hfback : memRegion (s0.sp - 4352#64) 160 ∗ memRegion (s0.sp - 64#64 - 4128#64) 4128 ⊢
          memRegion (s0.sp - 4352#64) 4288 :=
        memRegion_merge _ _ 160 4128 (by bv_omega) (by omega) (by omega)
      have h6 := sat_sep_mono (show sh.mem ⊨ (memRegion (s0.sp - 4352#64) 160 ∗
          memRegion (s0.sp - 64#64 - 4128#64) 4128) ∗ (env.A.pool ∗ Lent env.pl ∗ repC env s' ∗
          Libc.errnoAny env.ea ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hpost5 (by ac_rfl)) hfback
      refine hdone sh r5 w (libState repC env s') hrunh hCh
        (fun j a b => (h5k j (by omega) (by omega)).trans (hk4 j a b))
        (fun j a b => (h5v j a b).trans (hv4 j a b))
        (Satisfies.of_eq h6 (by unfold libState; ac_rfl)) (fun m hm' => ?_)
      rw [if_pos h50]
      unfold libStateAfter
      rw [sepExists_sepConj, sat_sepExists]
      refine ⟨s', ?_⟩
      rw [sepConj_assoc, sat_pure_sep]
      exact ⟨Or.inr ⟨e, herr, hpush⟩, hm'⟩
    by_cases h32 : kb.length = 32
    swap
    · rw [if_pos (by simp [h32iff, h32]),
        Abr env.pl (0x16f8 + 4 * 20) 0x178c 68#64 (by decide)]
      refine go_adrp hP hrung hCg S 37 0x178c 3#5 (by decide +kernel)
        (by decide +kernel) (by decide +kernel) fun t => ?_
      refine go hP hrung hCg (F := 0x16f8) S 39 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
      rw [A4]
      refine go hP hrung hCg (F := 0x16f8) S 40 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
      rw [A4]
      refine go hP hrung hCg (F := 0x16f8) S 41 _ (by rfl) (ex_movz32 2#5 (by decide) 0x78#16) ?_
      rw [A4]
      refine go hP hrung hCg (F := 0x16f8) S 42 _ (by rfl) (ex_movz32 4#5 (by decide) 0x57#16) ?_
      rw [A4]
      refine go_call hP hrung hCg (F := 0x16f8) S 43 0x17a4 0x14bc "ERR_put_error" (by decide +kernel)
        (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
      have herr : initErr kb.length (s0.regs.regs 3#5).toNat = some eUnsupportedKeySize := by
        unfold initErr; rw [if_pos h32]
      have hesplit : memRegion (s0.sp - 4352#64) 4288 ⊢ memRegion (s0.sp - 4352#64) 32 ∗
          memRegion (s0.sp - 64#64 - 4256#64) 4256 := by
        have h1 := memRegion_split (s0.sp - 4352#64) 32 4256 (by omega)
        rwa [show s0.sp - 4352#64 + BitVec.ofNat 64 32 = s0.sp - 64#64 - 4256#64 by bv_omega] at h1
      have hm7 := sat_sep_mono (show sg.mem ⊨ memRegion (s0.sp - 4352#64) 4288 ∗
          (libState repC env q ∗ Lent env.pl ∗ (p ↦ₛ zeros 576) ∗
          UserSpace.within (opensslBlock env.A p 576) ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hL (by ac_rfl)) hesplit
      refine call_put hEnv q eUnsupportedKeySize
        (memRegion (s0.sp - 4352#64) 32 ∗ (p ↦ₛ zeros 576) ∗
          UserSpace.within (opensslBlock env.A p 576) ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ R)
        hrung hal' hCg (by simp [upd]) (by simp [upd]) (by simp [upd]; decide)
        (Satisfies.of_eq hm7 (by ac_rfl)) ?_ ?_
      · intro sh hret3 hpost3
        have hrunh := hret3.running
        have hCh := hret3.code
        refine Reach.congr (mkS_of_ret hret3 (pc := A env.pl (0x17a4 + 4)) (upd_same _ _ _)) ?_
        have keep3 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sh.regs.regs j = r3 j := by
          intro j a b
          have n30 : j ≠ 30#5 := by rintro rfl; simp at b
          rw [hret3.kept j a b, upd_ne _ _ n30, upd_low 4#5 _ j a, upd_low 2#5 _ j a,
            upd_low 1#5 _ j a, upd_low 0#5 _ j a, upd_low 3#5 _ j a]
        have heback : memRegion (s0.sp - 4352#64) 32 ∗ memRegion (s0.sp - 64#64 - 4256#64) 4256 ⊢
            memRegion (s0.sp - 4352#64) 4288 :=
          memRegion_merge _ _ 32 4256 (by bv_omega) (by omega) (by omega)
        have h8 := sat_sep_mono (show sh.mem ⊨ (memRegion (s0.sp - 4352#64) 32 ∗
            memRegion (s0.sp - 64#64 - 4256#64) 4256) ∗ (libPushed repC env q eUnsupportedKeySize ∗
            Lent env.pl ∗ (p ↦ₛ zeros 576) ∗ UserSpace.within (opensslBlock env.A p 576) ∗
            newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
              (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
            bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hpost3 (by ac_rfl)) heback
        refine hfail sh _ sh.pstate sh.mem sh.vregs.regs (zeros 576) eUnsupportedKeySize hrunh hCh
          ((keep3 23#5 (by decide) (by decide)).trans t23)
          (fun j a b => (keep3 j (by omega) (by omega)).trans (tkk j a b))
          (fun j a b => (hret3.vkept j a b).trans (gv j a b)) (by simp [zeros]) herr
          (Satisfies.of_eq h8 (by ac_rfl))
      · intro _ sh hs hF
        exact oomR sh _ hs (Satisfies.of_eq hF (show _ = R ∗ (memRegion (s0.sp - 4352#64) 32 ∗
          (p ↦ₛ zeros 576) ∗ UserSpace.within (opensslBlock env.A p 576) ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
          bytesIn roK (s0.regs.regs 1#5) kb) by ac_rfl))
    · have h2' : s0.regs.regs 2#5 = 32#64 := h32iff.mpr h32
      rw [if_neg (by simp [h2']), A4]
      refine go hP hrung hCg (F := 0x16f8) S 21 _ (by rfl)
        (ex_mov 0#5 23#5 (by decide) (by decide)) ?_
      rw [A4, t23]
      refine go hP hrung hCg (F := 0x16f8) S 22 _ (by rfl)
        (ex_mov 1#5 21#5 (by decide) (by decide)) ?_
      rw [A4, upd_ne _ _ (show (21#5 : BitVec 5) ≠ 0#5 by decide), t21]
      refine go hP hrung hCg (F := 0x16f8) S 23 _ (by rfl)
        (ex_mov 2#5 20#5 (by decide) (by decide)) ?_
      rw [A4, upd_ne _ _ (show (20#5 : BitVec 5) ≠ 1#5 by decide),
        upd_ne _ _ (show (20#5 : BitVec 5) ≠ 0#5 by decide), t20]
      refine go hP hrung hCg (F := 0x16f8) S 24 _ (by rfl)
        (ex_mov 3#5 19#5 (by decide) (by decide)) ?_
      rw [A4, upd_ne _ _ (show (19#5 : BitVec 5) ≠ 2#5 by decide),
        upd_ne _ _ (show (19#5 : BitVec 5) ≠ 1#5 by decide),
        upd_ne _ _ (show (19#5 : BitVec 5) ≠ 0#5 by decide), t19]
      obtain ⟨r6, hr6⟩ : ∃ r6 : BitVec 5 → BitVec 64, r6 = upd (upd (upd (upd r3 0#5 p) 1#5
        (s0.regs.regs 1#5)) 2#5 (s0.regs.regs 2#5)) 3#5 (s0.regs.regs 3#5) := ⟨_, rfl⟩
      rw [← hr6]
      have u0 : r6 0#5 = p := by rw [hr6]; simp [upd]
      have u1 : r6 1#5 = s0.regs.regs 1#5 := by rw [hr6]; simp [upd]
      have u2 : r6 2#5 = s0.regs.regs 2#5 := by rw [hr6]; simp [upd]
      have u3 : r6 3#5 = s0.regs.regs 3#5 := by rw [hr6]; simp [upd]
      have uk : ∀ j : BitVec 5, 8 ≤ j.toNat → r6 j = r3 j := by
        intro j a
        have ne : ∀ i : BitVec 5, i.toNat < 8 → j ≠ i := by rintro i hi rfl; omega
        rw [hr6, upd_ne _ _ (ne 3#5 (by decide)), upd_ne _ _ (ne 2#5 (by decide)),
          upd_ne _ _ (ne 1#5 (by decide)), upd_ne _ _ (ne 0#5 (by decide))]
      have u23 : r6 23#5 = p := (uk _ (by decide)).trans t23
      have u22 : r6 22#5 = k.table env.pl := (uk _ (by decide)).trans t22
      have u8 : r6 8#5 = A env.pl 0x18 := (uk _ (by decide)).trans t8
      have hz0 : p + BitVec.ofNat 64 0 = p := by simp
      obtain ⟨cw, m9⟩ := sat_write64' (show sg.mem ⊨ (p ↦ₛ zeros 576) ∗
          (memRegion (s0.sp - 4352#64) 4288 ∗ UserSpace.within (opensslBlock env.A p 576) ∗
          libState repC env q ∗ Lent env.pl ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hL (by ac_rfl))
        0 (by simp [zeros]) (k.table env.pl)
      rw [hz0] at cw m9
      have z1 : r6 23#5 + 0#64 = p := by rw [u23]; simp
      refine goC hP hrung hCg (F := 0x16f8) S 25 _ (by rfl)
        (ex_str64_gpr 22#5 23#5 (by decide) (by decide) 0#64 (by rw [z1]; exact cw)) (fun hC5 => ?_)
      rw [z1, u22] at hC5 ⊢
      rw [A4]
      generalize sg.mem.write64 p (k.table env.pl) = M5 at m9 hC5 ⊢
      refine go hP hrung hC5 (F := 0x16f8) S 26 _ (by rfl)
        (ex_blr _ _ _ _ _ _ _ _ 8#5 (by decide)) ?_
      rw [A4, u8]
      obtain ⟨r7, hr7⟩ : ∃ r7 : BitVec 5 → BitVec 64, r7 = upd r6 30#5 (A env.pl 0x1764) := ⟨_, rfl⟩
      refine Reach.congr (show mkS sg (A env.pl 0x18) r7 (s0.sp - 64#64)
          (AddWithCarry64 (s0.regs.regs 2#5) (~~~32#64) true).2 M5 sg.vregs.regs = _ by
        rw [hr7]
        try rfl) ?_
      have y30 : r7 30#5 = A env.pl 0x1764 := by rw [hr7]; simp [upd]
      have yk : ∀ j : BitVec 5, j ≠ 30#5 → r7 j = r6 j := by
        intro j a; rw [hr7, upd_ne _ _ a]
      have hisplit : memRegion (s0.sp - 4352#64) 4288 ⊢ memRegion (s0.sp - 4352#64) 16 ∗
          memRegion (s0.sp - 64#64 - 4272#64) 4272 := by
        have h1 := memRegion_split (s0.sp - 4352#64) 16 4272 (by omega)
        rwa [show s0.sp - 4352#64 + BitVec.ofNat 64 16 = s0.sp - 64#64 - 4272#64 by bv_omega] at h1
      have hlen9 : (splice (zeros 576) 0 (unpack64 (k.table env.pl))).length = 576 := by
        rw [splice_length _ _ _ (by simp [zeros])]; simp [zeros]
      have hm10 := sat_sep_mono (show M5 ⊨ memRegion (s0.sp - 4352#64) 4288 ∗
          ((p ↦ₛ splice (zeros 576) 0 (unpack64 (k.table env.pl))) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ libState repC env q ∗ Lent env.pl ∗
          UserSpace.within (opensslBlock env.A p 576) ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗ R)
        from Satisfies.of_eq m9 (by ac_rfl)) hisplit
      have hiback : memRegion (s0.sp - 4352#64) 16 ∗ memRegion (s0.sp - 64#64 - 4272#64) 4272 ⊢
          memRegion (s0.sp - 4352#64) 4288 :=
        memRegion_merge _ _ 16 4272 (by bv_omega) (by omega) (by omega)
      have keepm : ∀ (sh : State), (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 →
            sh.regs.regs j = r7 j) → sh.regs.regs 23#5 = p ∧
          ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → sh.regs.regs j = s0.regs.regs j := by
        intro sh h
        refine ⟨?_, fun j a b => ?_⟩
        · rw [h 23#5 (by decide) (by decide), yk _ (by decide), u23]
        · have n30 : j ≠ 30#5 := by rintro rfl; simp at b
          rw [h j (by omega) (by omega), yk j n30, uk j (by omega), tkk j a b]
      refine init_method hEnv q hrung hC5 hal' (ctx := p) (key := s0.regs.regs 1#5) (kb := kb)
        (ro := roK) (tag := (s0.regs.regs 3#5).toNat)
        (c := splice (zeros 576) 0 (unpack64 (k.table env.pl)))
        (F := memRegion (s0.sp - 4352#64) 16 ∗ UserSpace.within (opensslBlock env.A p 576) ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗ R)
        ((yk _ (by decide)).trans u0) ((yk _ (by decide)).trans u1)
        ((yk _ (by decide)).trans (u2.trans h2')) (by rw [yk _ (by decide), u3]) hlen9 h32
        (Satisfies.of_eq hm10 (by ac_rfl)) ?_ ?_ ?_
      · intro ht sh hret4 h0 hpost4
        have hrunh := hret4.running
        have hCh := hret4.code
        have herr : initErr kb.length (s0.regs.regs 3#5).toNat = none := by
          unfold initErr; rw [if_neg (by simp [h32]), if_neg (by omega)]
        obtain ⟨h23, h24⟩ := keepm sh hret4.kept
        rw [keyed_eq] at hpost4
        refine Reach.congr (mkS_of_ret hret4 (pc := A env.pl 0x1764) y30) ?_
        refine go hP hrunh hCh (F := 0x16f8) S 27 _ (by rfl) (ex_cbz32 false 0#5 (by decide) 68#64) ?_
        rw [if_neg (by rw [h0]; decide), A4]
        refine go hP hrunh hCh (F := 0x16f8) S 28 _ (by rfl)
          (ex_mov 0#5 23#5 (by decide) (by decide)) ?_
        rw [A4, h23]
        refine go hP hrunh hCh (F := 0x16f8) S 29 _ (by rfl) (ex_b 76#64) ?_
        rw [Abr env.pl (0x16f8 + 4 * 29) 0x17b8 76#64 (by decide)]
        have hfinal : ctxAfterInit env.pl k kb (effTagLen (s0.regs.regs 3#5).toNat) (zeros 576) =
            ctxAfterInit env.pl k kb (effTagLen (s0.regs.regs 3#5).toNat) (zeros ctxSize) := rfl
        have hflen : (ctxAfterInit env.pl k kb (effTagLen (s0.regs.regs 3#5).toNat)
            (zeros 576)).length = 576 := by
          simp [ctxAfterInit, leN_length, h32, zeros]
        have hw := sat_sep_mono (show sh.mem ⊨ (p ↦ₛ ctxAfterInit env.pl k kb
            (effTagLen (s0.regs.regs 3#5).toNat) (zeros 576)) ∗
            (memRegion (s0.sp - 4352#64) 16 ∗ memRegion (s0.sp - 64#64 - 4272#64) 4272 ∗
            bytesIn roK (s0.regs.regs 1#5) kb ∗ libState repC env q ∗ Lent env.pl ∗
            UserSpace.within (opensslBlock env.A p 576) ∗
            newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
              (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗ R)
          from Satisfies.of_eq hpost4 (by ac_rfl))
          (bytes_within _ p (fun j hj => haddr j (by omega)))
        have hw2 := sat_sep_mono (show sh.mem ⊨ (memRegion (s0.sp - 4352#64) 16 ∗
            memRegion (s0.sp - 64#64 - 4272#64) 4272) ∗
            (UserSpace.within (p ↦ₛ ctxAfterInit env.pl k kb
              (effTagLen (s0.regs.regs 3#5).toNat) (zeros 576)) ∗
            UserSpace.within (opensslBlock env.A p 576) ∗ libState repC env q ∗ Lent env.pl ∗
            newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
              (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
            bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hw (by ac_rfl)) hiback
        refine hdone sh _ w (UserSpace.within (p ↦ₛ ctxAfterInit env.pl k kb
            (effTagLen (s0.regs.regs 3#5).toNat) (zeros 576)) ∗
            UserSpace.within (opensslBlock env.A p 576) ∗ libState repC env q) hrunh hCh
          (fun j a b => ?_) (fun j a b => (hret4.vkept j a b).trans (gv j a b))
          (Satisfies.of_eq hw2 (by ac_rfl)) (fun m hm' => ?_)
        · have n0 : j ≠ 0#5 := by rintro rfl; simp at a
          rw [upd_ne _ _ n0]; exact h24 j a b
        · rw [upd_same, if_neg hp0, sepConj_assoc, sat_pure_sep]
          refine ⟨herr, ?_⟩
          have hj := sat_sep_mono (show m ⊨ (UserSpace.within (opensslBlock env.A p 576) ∗
              UserSpace.within (p ↦ₛ ctxAfterInit env.pl k kb
                (effTagLen (s0.regs.regs 3#5).toNat) (zeros 576))) ∗
              (libState repC env q ∗ memRegion (s0.sp - 4352#64) 4352 ∗
              bytesIn roK (s0.regs.regs 1#5) kb ∗ Lent env.pl ∗ R) from
            Satisfies.of_eq hm' (by ac_rfl)) (within_join _ _)
          exact Satisfies.of_eq hj (by
            rw [show ctxSize = 576 from rfl]; ac_rfl)
      · intro ht sh hret4 h0 hpost4
        have hrunh := hret4.running
        have hCh := hret4.code
        have herr : initErr kb.length (s0.regs.regs 3#5).toNat = some eTooLarge := by
          unfold initErr; rw [if_neg (by simp [h32]), if_pos (by omega)]
        obtain ⟨h23, h24⟩ := keepm sh hret4.kept
        refine Reach.congr (mkS_of_ret hret4 (pc := A env.pl 0x1764) y30) ?_
        refine go hP hrunh hCh (F := 0x16f8) S 27 _ (by rfl) (ex_cbz32 false 0#5 (by decide) 68#64) ?_
        rw [if_pos (by rw [h0]; decide), Abr env.pl (0x16f8 + 4 * 27) 0x17a8 68#64 (by decide)]
        have h9 := sat_sep_mono (show sh.mem ⊨ (memRegion (s0.sp - 4352#64) 16 ∗
            memRegion (s0.sp - 64#64 - 4272#64) 4272) ∗
            (libPushed repC env q eTooLarge ∗
            (p ↦ₛ splice (zeros 576) 0 (unpack64 (k.table env.pl))) ∗
            UserSpace.within (opensslBlock env.A p 576) ∗ Lent env.pl ∗
            newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
              (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5) ∗
            bytesIn roK (s0.regs.regs 1#5) kb ∗ R) from Satisfies.of_eq hpost4 (by ac_rfl)) hiback
        exact hfail sh _ sh.pstate sh.mem sh.vregs.regs _ eTooLarge hrunh hCh h23 h24
          (fun j a b => (hret4.vkept j a b).trans (gv j a b)) hlen9 herr
          (Satisfies.of_eq h9 (by ac_rfl))
      · intro _ _ sh hs hF
        exact oomR sh _ hs (Satisfies.of_eq hF (show _ = R ∗
          ((p ↦ₛ splice (zeros 576) 0 (unpack64 (k.table env.pl))) ∗
          bytesIn roK (s0.regs.regs 1#5) kb ∗ memRegion (s0.sp - 4352#64) 16 ∗
          UserSpace.within (opensslBlock env.A p 576) ∗
          newStk (s0.sp - 64#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 23#5) w
            (s0.regs.regs 22#5) (s0.regs.regs 21#5) (s0.regs.regs 20#5) (s0.regs.regs 19#5)) by
            ac_rfl))

end ChachaPolyApi

end
end

section
section
set_option autoImplicit false

namespace ChachaPolyApi

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem lifecycle_dev :
    ∀ k : Kind,
      publicOkAll "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) ∧
      publicOkAll "EVP_AEAD_CTX_init" (ctxInitSpec (fr "EVP_AEAD_CTX_init") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_init_with_direction" (ctxInitSpec (fr "EVP_AEAD_CTX_init_with_direction") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_cleanup" (ctxCleanupSpec (fr "EVP_AEAD_CTX_cleanup")) ∧
      publicOkAll "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free")) :=
  fun k => ⟨ctx_zero, ctx_init k, ctx_init_dir k, ctx_cleanup, ctx_new k, ctx_free⟩

end ChachaPolyApi

alias ChachaPolyBoringssl.publicOkAll_lifecycle_v2_dev := ChachaPolyApi.lifecycle_dev

end
end

section
open ChachaPolyBoringssl ChachaPolyBoringsslV2
open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem solution :
    ∀ k : Kind,
      publicOkAll "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) ∧
      publicOkAll "EVP_AEAD_CTX_init" (ctxInitSpec (fr "EVP_AEAD_CTX_init") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_init_with_direction" (ctxInitSpec (fr "EVP_AEAD_CTX_init_with_direction") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_cleanup" (ctxCleanupSpec (fr "EVP_AEAD_CTX_cleanup")) ∧
      publicOkAll "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free")) := by
  apply ChachaPolyBoringssl.publicOkAll_lifecycle_v2_dev <;> assumption

end
