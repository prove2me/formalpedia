-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T01:22:47.394757+00:00
-- url     : https://prove2.me/submissions/ea33dab3-e8cb-416a-888c-33d0e75f38da

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_e6.hex_f0.Thm_AeadNoLeaksBoringssl_internalOkAll_poly1305_blocks
import Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2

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

/-- Left commutativity of separating conjunction: `P ∗ (Q ∗ R) = Q ∗ (P ∗ R)`. -/
theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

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

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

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

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

theorem readGpr_unfold (s : State) (i : BitVec 5) :
    s.readReg64 (.gpr i) = if i = 31#5 then 0#64 else s.regs.regs i := by
  simp [State.readReg64, RegFile.read]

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

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

/-! ## Page arithmetic -/

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

/-! ## The patched words decode -/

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

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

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

/-! ## Reading -/

/-! ## Writing -/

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

/-- At the entry `tgt` of a function with contract `spec`, with the return address in `r 30` and
caller frame `F`: the callee runs and returns. `hpres` says the callee's run keeps the code loaded
(known for a run of base instructions, v1's `Arm64Facts.steps_codeLoaded_v2`; not proved here for the
v2 extension's instructions). -/
theorem call_entry {α : Type} {cpu : V2.Cpu} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : V2.subroutine_ok V2.isa cpu p tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu p (mkS sb tgt r sp ps m v) sf → p.CodeLoaded sf.mem)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  unfold V2.subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold V2.reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (hpres sf hsteps)
  exact hcont sf h1 h2

/-- A call through a `codeOkAll` judgment (no bound on addresses). -/
theorem call_codeOkAll {α : Type} {cpu : V2.Cpu} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOkAll entry spec) {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex)
    (hpan : ∀ x s s', (spec cpu env).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu env).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec cpu env).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P env.pl ex) (mkS sb tgt r sp ps m v) sf →
      (P env.pl ex).CodeLoaded sf.mem)
    (hpre : m ⊨ ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry (withData env.pl (spec cpu env)) x hOk hpan hexit hoom F
    hrun hal hCL hpres (by simpa only [withData, Lent] using hpre)
    fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [withData, Lent, sepConj_assoc]))

/-! ## Hooks -/

section
variable {env : LibEnv} {ex : String → Option (State → State)}

end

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
set_option autoImplicit false

namespace AeadNoLeaksK7

open Poly1305Boringssl

/-- The 32-bit little-endian word at byte offset `off` of `bs`, as a natural number. -/
def u32At (bs : List (BitVec 8)) (off : Nat) : Nat :=
  leBytesToNum ((bs.drop off).take 4)

/-- Limb `r_i` (`i ≤ 4`) of the state bytes `st`. -/
def rLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (4 * i)

/-- Limb `s_i` (`1 ≤ i ≤ 4`) of the state bytes `st`. -/
def sLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (16 + 4 * i)

/-- Limb `h_i` (`i ≤ 4`) of the state bytes `st`. -/
def hLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (36 + 4 * i)

/-- The number with radix-`2^26` limbs `f 0, …, f 4`. -/
def limbVal (f : Nat → Nat) : Nat :=
  f 0 + 2 ^ 26 * f 1 + 2 ^ 52 * f 2 + 2 ^ 78 * f 3 + 2 ^ 104 * f 4

/-- An invariant of the first 56 bytes of the state: `r_i` at most the masks
`CRYPTO_poly1305_init` applies, `s_i = 5 r_i`, and the accumulator limbs bounded
(`h0 < 2^31 + 2^29 + 2^27`, `h1, …, h4 < 2^26`). -/
def StateOk (st : List (BitVec 8)) : Prop :=
  st.length = 56 ∧
  rLimb st 0 ≤ 0x3ffffff ∧ rLimb st 1 ≤ 0x3ffff03 ∧ rLimb st 2 ≤ 0x3ffc0ff ∧
  rLimb st 3 ≤ 0x3f03fff ∧ rLimb st 4 ≤ 0x00fffff ∧
  (∀ i, 1 ≤ i → i ≤ 4 → sLimb st i = 5 * rLimb st i) ∧
  hLimb st 0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧ (∀ i, 1 ≤ i → i ≤ 4 → hLimb st i < 2 ^ 26)


end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- The placed program. -/
abbrev prog (pl : Placement) (ex : String → Option (State → State)) : Program := P pl ex

/-! ## Running with the code loaded

`Run cpu pl ex s Q`: if the code is loaded in `s`, the v2 run on `cpu` reaches a state satisfying `Q`. -/

def Run (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) (s : State)
    (Q : State → Prop) : Prop :=
  (prog pl ex).CodeLoaded s.mem → Reach cpu (prog pl ex) s Q

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem Run.done {s : State} {Q : State → Prop} (h : Q s) : Run cpu pl ex s Q :=
  fun _ => Reach.done h

theorem Run.congr {s s' : State} {Q : State → Prop} (h : s' = s)
    (H : Run cpu pl ex s' Q) : Run cpu pl ex s Q := by subst h; exact H

/-- One instruction, with its gate. -/
theorem Run.exec {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running)
    (hf : (prog pl ex).CodeLoaded s.mem → (prog pl ex).fetchMem s.mem s.pc = some i)
    (hg : Gate cpu i)
    (h : Run cpu pl ex (execInstWithSvc (evalSvc (prog pl ex).svc) i s) Q) : Run cpu pl ex s Q := by
  intro hCL
  have hst : Step (prog pl ex) s (execInstWithSvc (evalSvc (prog pl ex).svc) i s) := Step.exec hrun (hf hCL)
  exact Reach.exec hrun (hf hCL) hg
    (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

/-- One instruction at an abstract state; the gate is discharged as in `AeadNoLeaksFw.Reach.mk`. -/
theorem Run.mk {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some i)
    (h : Run cpu pl ex (execInstWithSvc (evalSvc (prog pl ex).svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.exec hrun hf hg h

end

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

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

/-- Owned bytes are readable and writable. -/
theorem sat_bytes_canRW {m : Memory} {a : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ K) ∗ F) : m.canRead a K.length = true ∧ m.canWrite a K.length = true := by
  refine ⟨canRead_of fun i hi => ?_, canWrite_of fun i hi => (sat_bytes_read hs i hi).2.1⟩
  have := sat_bytes_read hs i hi
  rw [this.2.1]; exact ⟨rfl, this.2.2⟩

/-! ## Words as byte lists -/

/-- The 4 little-endian bytes of a 32-bit word. -/
def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

theorem leBytesToNum_unpack64 (v : BitVec 64) :
    Poly1305Boringssl.leBytesToNum (unpack64 v) = v.toNat := by
  simp only [unpack64, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem or8 (x y : Nat) (hy : y < 2 ^ 8) : x <<< 8 ||| y = x * 2 ^ 8 + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]

/-! ## Reads and writes of a whole small list -/

theorem list4 {K : List (BitVec 8)} (h : K.length = 4) :
    ∃ b0 b1 b2 b3, K = [b0, b1, b2, b3] := by
  match K, h with
  | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩

theorem list8 {K : List (BitVec 8)} (h : K.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, K = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match K, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

theorem sat32_read {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 4) :
    (m.read32 p).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead p 4 = true ∧
      m.canWrite p 4 = true := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hK
  have rw4 := sat_bytes_canRW hs
  refine ⟨?_, rw4.1, rw4.2⟩
  have h0 := (sat_bytes_read hs 0 (by simp)).1
  have h1 := (sat_bytes_read hs 1 (by simp)).1
  have h2 := (sat_bytes_read hs 2 (by simp)).1
  have h3 := (sat_bytes_read hs 3 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  simp only [Memory.read32]
  rw [h0, h1, h2, h3]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt]
  omega

theorem sat32_write {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 4) (w : BitVec 32) :
    m.write32 p w ⊨ (p ↦ₛ unpack32 w) ∗ F := by
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s3
  simp only [Memory.write32, BitVec.add_zero]
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hK
  convert s3 using 3
  simp [unpack32]

theorem sat64_read' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) :
    (m.read64 p).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead p 8 = true ∧
      m.canWrite p 8 = true := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  have rw8 := sat_bytes_canRW hs
  refine ⟨?_, rw8.1, rw8.2⟩
  have h0 := (sat_bytes_read hs 0 (by simp)).1
  have h1 := (sat_bytes_read hs 1 (by simp)).1
  have h2 := (sat_bytes_read hs 2 (by simp)).1
  have h3 := (sat_bytes_read hs 3 (by simp)).1
  have h4 := (sat_bytes_read hs 4 (by simp)).1
  have h5 := (sat_bytes_read hs 5 (by simp)).1
  have h6 := (sat_bytes_read hs 6 (by simp)).1
  have h7 := (sat_bytes_read hs 7 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Memory.read64]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt, or8 _ _ b3.isLt, or8 _ _ b4.isLt,
    or8 _ _ b5.isLt, or8 _ _ b6.isLt]
  omega

theorem sat64_write' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) (w : BitVec 64) :
    m.write64 p w ⊨ (p ↦ₛ unpack64 w) ∗ F := by
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp; omega) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp; omega) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp; omega) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp; omega) (w.extractLsb' 56 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  convert s7 using 3
  simp [unpack64]

/-- Reading back a stored 64-bit word. -/
theorem sat64_read_unpack {m : Memory} {p v : BitVec 64} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ unpack64 v) ∗ F) : m.read64 p = v ∧ m.canRead p 8 = true := by
  have h := sat64_read' hs (by simp)
  rw [leBytesToNum_unpack64] at h
  exact ⟨BitVec.eq_of_toNat_eq h.1, h.2.1⟩

/-! ## Focusing on a slice of an owned list -/

theorem sat_focus {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + n ≤ L.length) :
    m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ (L.drop i).take n) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F) := by
  rw [pointsToBytes_split a L i (by omega),
    pointsToBytes_split (a + BitVec.ofNat 64 i) (L.drop i) n (by simp; omega),
    List.drop_drop, pc_add] at hs
  exact Satisfies.of_eq hs

theorem sat_unfocus {m : Memory} {a : BitVec 64} {L K : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ K) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F))
    (hK : K.length = n) (hi : i + n ≤ L.length) :
    m ⊨ (a ↦ₛ (L.take i ++ K ++ L.drop (i + n))) ∗ F := by
  rw [pointsToBytes_append, pointsToBytes_append, List.length_append, List.length_take, hK,
    Nat.min_eq_left (by omega)]
  exact Satisfies.of_eq hs

/-- A 32-bit word inside an owned list: its value, and that it is readable and writable. -/
theorem sat_read32_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 4 ≤ L.length) :
    (m.read32 (a + BitVec.ofNat 64 i)).toNat = AeadNoLeaksK7.u32At L i ∧
      m.canRead (a + BitVec.ofNat 64 i) 4 = true ∧ m.canWrite (a + BitVec.ofNat 64 i) 4 = true :=
  sat32_read (sat_focus hs hi) (by simp; omega)

theorem sat_write32_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 4 ≤ L.length) (w : BitVec 32) :
    m.write32 (a + BitVec.ofNat 64 i) w ⊨ (a ↦ₛ (L.take i ++ unpack32 w ++ L.drop (i + 4))) ∗ F :=
  sat_unfocus (sat32_write (sat_focus hs hi) (by simp; omega) w) (unpack32_length w) hi

theorem sat_read64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) :
    (m.read64 (a + BitVec.ofNat 64 i)).toNat = Poly1305Boringssl.leBytesToNum ((L.drop i).take 8) ∧
      m.canRead (a + BitVec.ofNat 64 i) 8 = true ∧ m.canWrite (a + BitVec.ofNat 64 i) 8 = true :=
  sat64_read' (sat_focus hs hi) (by simp; omega)

theorem sat_write64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) (w : BitVec 64) :
    m.write64 (a + BitVec.ofNat 64 i) w ⊨ (a ↦ₛ (L.take i ++ unpack64 w ++ L.drop (i + 8))) ∗ F :=
  sat_unfocus (sat64_write' (sat_focus hs hi) (by simp; omega) w) (unpack64_length w) hi

/-- A stored 64-bit word read back: `L` holds `unpack64 v` at `i`. -/
theorem sat_read64_unpack_at {m : Memory} {a v : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat} (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) (hv : (L.drop i).take 8 = unpack64 v) :
    m.read64 (a + BitVec.ofNat 64 i) = v ∧ m.canRead (a + BitVec.ofNat 64 i) 8 = true := by
  have h := sat_focus hs hi (n := 8)
  rw [hv] at h
  exact sat64_read_unpack h

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- Finish a step whose effect is `upd r d val`, naming `val`. -/
theorem r_gen {i : Instr} {d : BitVec 5} {val : BitVec 64} {E : Nat}
    (hrun : s0.status = .Running) (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some i)
    (hex : execInstWithSvc (evalSvc (prog pl ex).svc) i (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d val) sp ps m v)
    (hv : val.toNat = E)
    (h : ∀ w : BitVec 64, w.toNat = E → Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.mk hrun hf (by rw [hex]; exact h val hv) hg

section
variable (svc : State → State) (s : State)
theorem ex_addSubImm (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm : BitVec 12) (sh : Bool) :
    execInstWithSvc svc (.addSubImm w op rd rn imm sh) s = execAddSubImm w op rd rn imm sh s := rfl
theorem ex_addSubShift (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.addSubShift w op rd rn rm sh a) s = execAddSubShift w op rd rn rm sh a s := rfl
theorem ex_addSubCarry (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) :
    execInstWithSvc svc (.addSubCarry w op rd rn rm) s = execAddSubCarry w op rd rn rm s := rfl
theorem ex_logicalShift (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.logicalShift w op rd rn rm sh a) s = execLogicalShift w op rd rn rm sh a s := rfl
theorem ex_logicalImm (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm w op rd rn mask) s = execLogicalImm w op rd rn mask s := rfl
theorem ex_bitfield (w : RegWidth) (op : BitfieldOp) (rd rn : Reg) (a b : Nat) :
    execInstWithSvc svc (.bitfield w op rd rn a b) s = execBitfield w op rd rn a b s := rfl
theorem ex_ldr (w : RegWidth) (sz : MemWidth) (sg : Bool) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldr w sz sg rt a) s = execLdr w sz sg rt a s := rfl
theorem ex_str (sz : MemWidth) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.str sz rt a) s = execStr sz rt a s := rfl
theorem ex_ldp (w : RegWidth) (sg : Bool) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldp w sg r1 r2 a) s = execLdp w sg r1 r2 a s := rfl
theorem ex_stp (w : RegWidth) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.stp w r1 r2 a) s = execStp w r1 r2 a s := rfl
theorem ex_cbz (w : RegWidth) (nz : Bool) (rt : Reg) (off : BitVec 64) :
    execInstWithSvc svc (.cbz w nz rt off) s =
      (let val := s.readReg w rt
       let cond := if nz then (val == 0#64) != true else val == 0#64
       if cond then s.setPC (s.pc + off) else s.advancePC) := rfl
theorem ex_ret (rn : Reg) : execInstWithSvc svc (.ret rn) s = s.setPC (s.readReg64 rn) := rfl
end

/-! ## Normalising nested `%` (simp set for the value proofs) -/
theorem mm_a (x : Nat) : x % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_b (x : Nat) : x % 2 ^ 32 % 2 ^ 33 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_c (x : Nat) : x % 2 ^ 33 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_d (x : Nat) : x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_e (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 64 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_f (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 32 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_g (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 33 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_h (x : Nat) : x % 2 ^ 64 % 2 ^ 64 = x % 2 ^ 64 := Nat.mod_mod _ _
theorem mm_i (x : Nat) : x % 2 ^ 32 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod _ _

/-- `x % 2^32 ||| 0xfc000000 = 0xfc000000 + x % 2^26`. -/
theorem or_fc (x : Nat) : x % 2 ^ 32 ||| 0xfc000000 = 0xfc000000 + x % 2 ^ 26 := by
  have h1 : x % 2 ^ 32 = (x % 2 ^ 32 / 2 ^ 26) <<< 26 + x % 2 ^ 26 := by
    rw [Nat.shiftLeft_eq]; omega
  have hA : x % 2 ^ 32 / 2 ^ 26 < 64 := by omega
  have hy : x % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  rw [h1, Nat.shiftLeft_add_eq_or_of_lt hy, show (0xfc000000 : Nat) = 63 <<< 26 by decide,
    Nat.shiftLeft_add_eq_or_of_lt hy, Nat.or_assoc, Nat.or_comm (x % 2 ^ 26), ← Nat.or_assoc,
    ← Nat.shiftLeft_or_distrib]
  congr 2
  generalize x % 2 ^ 32 / 2 ^ 26 = A at hA
  interval_cases A <;> rfl

theorem and_m26 (x : Nat) : (x % 2 ^ 32 &&& 288230371923853311 % 2 ^ 64) % 2 ^ 32 = x % 2 ^ 26 := by
  rw [Nat.and_mod_two_pow, Nat.mod_mod, show (288230371923853311 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 26 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]; omega

theorem or_fc2 (x : Nat) :
    (x % 2 ^ 32 ||| 18158513701785698304 % 2 ^ 64) % 2 ^ 32 = 0xfc000000 + x % 2 ^ 26 := by
  rw [Nat.or_mod_two_pow, Nat.mod_mod, show (18158513701785698304 : Nat) % 2 ^ 64 % 2 ^ 32 = 0xfc000000 by decide,
    or_fc]

/-! ## 32-bit arithmetic and logic (results zero-extended) -/

/-- `add wd, wn, wm, lsr #sh`. -/
theorem r_add32lsr {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR sh))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32 / 2 ^ sh) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, hd, hn,
      hk, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hsh]
    have : (r k).toNat % 2 ^ 32 / 2 ^ sh ≤ (r k).toNat % 2 ^ 32 := Nat.div_le_self _ _
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `add wd, wn, wm, lsl #sh`. -/
theorem r_add32lsl {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL sh))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64,
      w.toNat = ((r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32 * 2 ^ sh) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, hd, hn,
      hk, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `neg wd, wn` (`sub wd, wzr, wn`). -/
theorem r_neg32 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (2 ^ 32 - (r n).toNat % 2 ^ 32) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, if_true,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, BitVec.toNat_not, Nat.shiftLeft_eq]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `add wd, wn, #imm`. -/
theorem r_add32imm {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 + imm.toNat) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubImm]
    simp only [execAddSubImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, AddWithCarry32, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    have := (r n).isLt; have := imm.isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `sub wd, wn, #imm`. -/
theorem r_sub32imm {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 + 2 ^ 32 - imm.toNat) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubImm]
    simp only [execAddSubImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, AddWithCarry32, if_true, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_not]
    have := (r n).isLt; have := imm.isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `and wd, wn, #0x3ffffff`. -/
theorem r_and32m26 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalImm .W32 .AND (.gpr d) (.gpr n) 0x03ffffff03ffffff#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 2 ^ 26 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [and_m26]

/-- `orr wd, wn, #0xfc000000`. -/
theorem r_orr32fc {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalImm .W32 .ORR (.gpr d) (.gpr n) 0xfc000000fc000000#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = 0xfc000000 + (r n).toNat % 2 ^ 26 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_or,
      BitVec.toNat_ofNat]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [or_fc2]

theorem sshr31 (x : BitVec 32) : x.sshiftRight 31 = if x.msb then BitVec.allOnes 32 else 0#32 := by
  ext i hi
  have hm : x[31] = x.msb := by simp [BitVec.msb_eq_getLsbD_last]
  by_cases h : x.msb
  · rw [if_pos h, BitVec.getElem_allOnes, BitVec.getElem_sshiftRight]
    split
    · have : i = 0 := by omega
      subst this; simpa [hm] using h
    · exact h
  · rw [if_neg h, BitVec.getElem_zero, BitVec.getElem_sshiftRight]
    split
    · have : i = 0 := by omega
      subst this; simpa [hm] using h
    · simpa using h

/-- `lsr wd, wn, #sh` (`ubfm wd, wn, #sh, #31`). -/
theorem r_lsr32 {d n : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.bitfield .W32 .UBFM (.gpr d) (.gpr n) sh 31))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 2 ^ 32 / 2 ^ sh →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_bitfield]
    simp only [execBitfield, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalBitfield, Nat.reduceMod, Nat.reduceAdd, beq_self_eq_true, Bool.and_self, if_true,
      show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, Bool.true_and, Nat.mod_eq_of_lt hsh,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    try omega

/-- `asr wd, wn, #31` (`sbfm wd, wn, #31, #31`): all ones if bit 31 is set, else 0. -/
theorem r_asr32_31 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.bitfield .W32 .SBFM (.gpr d) (.gpr n) 31 31))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (if 2 ^ 31 ≤ (r n).toNat % 2 ^ 32 then 2 ^ 32 - 1 else 0) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_bitfield]
    simp only [execBitfield, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalBitfield, Nat.reduceMod, Nat.reduceAdd, beq_self_eq_true, Bool.and_self, if_true,
      show (BitfieldOp.SBFM == BitfieldOp.UBFM) = false from rfl, Bool.false_and, if_false,
      show (BitfieldOp.SBFM == BitfieldOp.SBFM) = true from rfl, Bool.true_and, Bool.false_eq_true]
    rw [sshr31, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth]
    split <;> rename_i hc <;> simp only [decide_eq_true_eq, mm_a, mm_i, Nat.add_one_sub_one] at hc
    · rw [if_pos hc]; simp only [BitVec.toNat_setWidth, BitVec.toNat_allOnes]; decide
    · rw [if_neg hc]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- `and wd, wn, wm`. -/
theorem r_and32 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalShift .W32 .AND (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 &&& (r k).toNat % 2 ^ 32) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalShift]
    simp only [execLogicalShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, hk, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalLogical, shiftVal, shift32, Nat.zero_mod, BitVec.shiftLeft_zero,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_and]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (Nat.mod_lt _ (by decide)))]

/-- `orr wd, wn, wm, lsl #sh`. -/
theorem r_orr32lsl {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL sh))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 ||| (r k).toNat * 2 ^ sh % 2 ^ 32) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalShift]
    simp only [execLogicalShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, hk, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalLogical, shiftVal, shift32, Nat.mod_eq_of_lt hsh,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod]
    congr 1
    rw [Nat.mod_mul_mod]

/-- Like `r_gen`, for an instruction that also sets the flags. -/
theorem r_genf {i : Instr} {d : BitVec 5} {val : BitVec 64} {ps' : PState} {E : Nat} {C : Bool}
    (hrun : s0.status = .Running) (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some i)
    (hex : execInstWithSvc (evalSvc (prog pl ex).svc) i (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d val) sp ps' m v)
    (hv : val.toNat = E) (hc : ps'.c = C)
    (h : ∀ (w : BitVec 64) (q : PState), w.toNat = E → q.c = C →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp q m v) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.mk hrun hf (by rw [hex]; exact h val ps' hv hc) hg

/-- `adds wd, wn, wm`: the carry flag is the carry out of the 32-bit sum. -/
theorem r_adds32 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W32 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ (w : BitVec 64) (q : PState), w.toNat = ((r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32) % 2 ^ 32 →
      q.c = decide (2 ^ 32 ≤ (r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp q m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_genf (val := ?val) (ps' := ?ps') hrun hf ?hex ?hv ?hc h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, hk, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState, evalAddSub, ↓reduceIte]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false,
      Nat.zero_mod, BitVec.shiftLeft_zero,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega
  case hc =>
    simp only [shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false, if_true,
      Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.msb_eq_decide, ↓reduceIte]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    simp only [decide_eq_decide]
    omega

/-! ## 64-bit arithmetic -/

/-- `mov xd, xn` (`orr xd, xzr, xn`). -/
theorem r_mov64 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_logicalShift]
  simp [State.readReg, State.writeReg, hd, hn, evalLogical, shiftVal, shift64]

/-- `mov xd, sp` (`add xd, sp, #0`). -/
theorem r_movSp {d : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W64 .ADD (.gpr d) .sp 0#12 false))
    (hd : d ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d sp) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp [State.readReg, State.writeReg, hd, evalAddSub, AddWithCarry64]

/-- `add xd, xn, #imm`. -/
theorem r_addImm64 {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (r n + BitVec.ofNat 64 imm.toNat)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp only [execAddSubImm, State.readReg, State.writeReg, mkS_readGpr, hd, hn, if_false,
    Bool.false_eq_true, evalAddSub, mkS_writeGpr, mkS_advancePC]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add]
  omega

/-- `add xd, xn, xm` (addresses: the result as a `BitVec` sum). -/
theorem r_add64 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubShift]
  simp only [execAddSubShift, State.readReg, State.writeReg, mkS_readGpr, hd, hn, hk, if_false,
    Bool.false_eq_true, evalAddSub, mkS_writeGpr, mkS_advancePC, shiftVal, shift64]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add]
  omega

/-- `add xd, xn, xm, lsr #sh` (numbers). -/
theorem r_add64lsr {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR sh))
    (hsh : sh < 64 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + (r k).toNat / 2 ^ sh) % 2 ^ 64 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, hk, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift64, AddWithCarry64, Bool.false_eq_true, if_false,
      Nat.mod_eq_of_lt hsh, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := (r n).isLt; have := (r k).isLt
    have : (r k).toNat / 2 ^ sh ≤ (r k).toNat := Nat.div_le_self _ _
    omega

/-- `add xd, xn, xm` (numbers). -/
theorem r_add64n {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + (r k).toNat) % 2 ^ 64 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  r_add64 hrun hf hd hn hk (h _ (by rw [BitVec.toNat_add]))

/-- `adc xd, xn, xm`. -/
theorem r_adc64 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr k)))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + (r k).toNat + (if ps.c then 1 else 0)) % 2 ^ 64 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubCarry]
    simp only [execAddSubCarry, State.readReg, State.writeReg, mkS_readGpr, hd, hn, hk, if_false,
      mkS_writeGpr, mkS_advancePC, mkS_pstate]
    rfl
  case hv =>
    simp only [evalAddSub, AddWithCarry64, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (r n).isLt; have := (r k).isLt
    cases ps.c <;> simp <;> omega

/-- `and xd, xn, #0x3f`. -/
theorem r_and64_3f {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalImm .W64 .AND (.gpr d) (.gpr n) 0x3f#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 64 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (0x3f : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- `lsr xd, xn, #sh` (`ubfm xd, xn, #sh, #63`). -/
theorem r_lsr64 {d n : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.bitfield .W64 .UBFM (.gpr d) (.gpr n) sh 63))
    (hsh : sh < 64 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat / 2 ^ sh →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_bitfield]
    simp only [execBitfield, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalBitfield, Nat.reduceMod, Nat.reduceAdd, beq_self_eq_true, Bool.and_self, if_true,
      show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, Bool.true_and, Nat.mod_eq_of_lt hsh,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## Control flow -/

theorem r_cbz_t {n : BitVec 5} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.cbz .W64 false (.gpr n) off))
    (hn : n ≠ 31#5 := by decide) (hz : r n = 0#64)
    (h : Run cpu pl ex (mkS s0 (pc + off) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cbz]; simp [State.readReg, hn, hz]

theorem r_cbz_f {n : BitVec 5} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.cbz .W64 false (.gpr n) off))
    (hn : n ≠ 31#5 := by decide) (hz : r n ≠ 0#64)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cbz]; simp [State.readReg, hn, hz]

theorem r_ret {n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.ret (.gpr n)))
    (hn : n ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (r n) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_ret]; simp [hn]

end

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-! ## Lists -/

theorem splice_twice {L K1 K2 : List (BitVec 8)} {i : Nat} (hi : i + K1.length + K2.length ≤ L.length) :
    (L.take i ++ K1 ++ L.drop (i + K1.length)).take (i + K1.length) ++ K2 ++
      (L.take i ++ K1 ++ L.drop (i + K1.length)).drop (i + K1.length + K2.length) =
    L.take i ++ K1 ++ K2 ++ L.drop (i + K1.length + K2.length) := by
  have hP : (L.take i).length = i := by simp; omega
  generalize L.take i = P at hP ⊢
  subst hP
  simp only [List.append_assoc, List.take_append, List.drop_append, List.length_append, List.drop_drop]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (l := P) (by omega),
    List.drop_of_length_le (l := K1) (by omega),
    show P.length + K1.length + (P.length + K1.length + K2.length - P.length - K1.length) =
      P.length + K1.length + K2.length by omega]
  simp

theorem addr_add (A : BitVec 64) (i k : Nat) :
    A + BitVec.ofNat 64 i + BitVec.ofNat 64 k = A + BitVec.ofNat 64 (i + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem toNat_read32_ext (x : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x))).toNat = x.toNat := by
  have := x.isLt
  simp [BitVec.toNat_setWidth]; omega

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `ldr xt, [xb, #off]` inside an owned list. -/
theorem r_ldr64L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldr .W64 .X64 false (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = Poly1305Boringssl.leBytesToNum ((L.drop i).take 8) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r t w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read64_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_ldr]
  simp only [execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, ht, mkS_advancePC]
  exact h _ e1

/-- `ldr wt, [xb, #off]` inside an owned list. -/
theorem r_ldr32L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 4 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = AeadNoLeaksK7.u32At L i →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r t w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read32_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_ldr]
  simp only [execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, ht, mkS_advancePC]
  exact h _ (by rw [toNat_read32_ext, e1])

/-- `ldp wt1, wt2, [xb, #off]` inside an owned list. -/
theorem r_ldp32L {t1 t2 b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldp .W32 false (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ w1 w2 : BitVec 64, w1.toNat = AeadNoLeaksK7.u32At L i →
      w2.toNat = AeadNoLeaksK7.u32At L (i + 4) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd (upd r t1 w1) t2 w2) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read32_at hs (i := i) (by omega)
  obtain ⟨e2, r2, -⟩ := sat_read32_at hs (i := i + 4) (by omega)
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1, r2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC,
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  exact h _ _ (by rw [toNat_read32_ext, e1]) (by rw [toNat_read32_ext, e2])

/-- `str wt, [xb, #off]` inside an owned list. -/
theorem r_str32L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.str .W32 (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 4 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack32 ((r t).setWidth 32) ++ L.drop (i + 4))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read32_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ht, ha, w1,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC, BitVec.truncate_eq_setWidth]
  exact h _ (sat_write32_at hs hi _)

/-- `stp wt1, wt2, [xb, #off]` inside an owned list. -/
theorem r_stp32L {t1 t2 b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.stp .W32 (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack32 ((r t1).setWidth 32) ++ unpack32 ((r t2).setWidth 32) ++
        L.drop (i + 8))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read32_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read32_at hs (i := i + 4) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC,
    BitVec.truncate_eq_setWidth, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  refine h _ ?_
  have s1 := sat_write32_at hs (i := i) (by omega) ((r t1).setWidth 32)
  have s2 := sat_write32_at s1 (i := i + 4) (by simp; omega) ((r t2).setWidth 32)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack32 ((r t1).setWidth 32))
    (K2 := unpack32 ((r t2).setWidth 32)) (by simp; omega)
  simp only [unpack32_length] at e
  rw [e] at s2
  exact s2

/-- `stp xt1, xt2, [sp, #off]` inside an owned list (the stack frame). -/
theorem r_stp64sp {t1 t2 : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.stp .W64 (.gpr t1) (.gpr t2) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 (r t1) ++ unpack64 (r t2) ++ L.drop (i + 16))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read64_at hs (i := i + 8) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, mkS_readGpr, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  refine h _ ?_
  have s1 := sat_write64_at hs (i := i) (by omega) (r t1)
  have s2 := sat_write64_at s1 (i := i + 8) (by simp; omega) (r t2)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack64 (r t1)) (K2 := unpack64 (r t2))
    (by simp; omega)
  simp only [unpack64_length] at e
  rw [e] at s2
  exact s2

/-- `stp xt1, xt2, [sp, #off]!` (pre-index: `sp := sp + off`) inside an owned list. -/
theorem r_stp64spPre {t1 t2 : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.stp .W64 (.gpr t1) (.gpr t2) (.PreIndex .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 (r t1) ++ unpack64 (r t2) ++ L.drop (i + 16))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r (sp + off) ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read64_at hs (i := i + 8) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, mkS_readGpr, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC, mkS_writeSp,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  rw [ha] at h
  refine h _ ?_
  have s1 := sat_write64_at hs (i := i) (by omega) (r t1)
  have s2 := sat_write64_at s1 (i := i + 8) (by simp; omega) (r t2)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack64 (r t1)) (K2 := unpack64 (r t2))
    (by simp; omega)
  simp only [unpack64_length] at e
  rw [e] at s2
  exact s2


/-- `ldp xt1, xt2, [sp, #off]` from bytes known to be `unpack64 v1 ++ unpack64 v2`. -/
theorem r_ldp64sp {t1 t2 : BitVec 5} {off A v1 v2 : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldp .W64 false (.gpr t1) (.gpr t2) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (hv1 : (L.drop i).take 8 = unpack64 v1) (hv2 : (L.drop (i + 8)).take 8 = unpack64 v2)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd (upd r t1 v1) t2 v2) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1⟩ := sat_read64_unpack_at hs (i := i) (by omega) hv1
  obtain ⟨e2, r2⟩ := sat_read64_unpack_at hs (i := i + 8) (by omega) hv2
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, ha, r1, r2, e1, e2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC]
  exact h

/-- `ldp xt1, xt2, [sp], #off` (post-index: `sp := sp + off`). -/
theorem r_ldp64spPost {t1 t2 : BitVec 5} {off A v1 v2 : BitVec 64} {L : List (BitVec 8)}
    {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldp .W64 false (.gpr t1) (.gpr t2) (.PostIndex .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (hv1 : (L.drop i).take 8 = unpack64 v1) (hv2 : (L.drop (i + 8)).take 8 = unpack64 v2)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd (upd r t1 v1) t2 v2) (sp + off) ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1⟩ := sat_read64_unpack_at hs (i := i) (by omega) hv1
  obtain ⟨e2, r2⟩ := sat_read64_unpack_at hs (i := i + 8) (by omega) hv2
  rw [← addr_add] at e2 r2
  rw [← ha] at e1 r1 e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, r1, r2, e1, e2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, mkS_writeSp, h1, h2, mkS_advancePC]
  exact h

end


end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem sl_poly : Slice 10144 [0x29402428#32, 0x2941302b#32, 0x4b0003ea#32, 0x1388692d#32, 0x9240154a#32, 0x12006508#32, 0x13895169#32, 0x138b398b#32, 0x8b0a000a#32, 0x120065ad#32, 0xf900255f#32, 0x121865ad#32, 0x12006529#32, 0xf802c15f#32, 0x29003548#32, 0x12006568#32, 0x53086d8b#32, 0x0b0d09ac#32, 0x12126529#32, 0x120c6508#32, 0x29012149#32, 0x0b090929#32, 0x0b080908#32, 0x2902314b#32, 0x0b0b096b#32, 0x29032149#32, 0xb900214b#32, 0xf802415f#32, 0xb900355f#32, 0x3dc00420#32, 0x3d801540#32, 0xd65f03c0#32, 0xb4000782#32, 0xa9bd7bfd#32, 0x4b0003e8#32, 0xa90157f6#32, 0x910003fd#32, 0x92401508#32, 0xa9024ff4#32, 0xaa0203f3#32, 0x8b080015#32, 0xaa0103f4#32, 0xf94026aa#32, 0xb400038a#32, 0x52800209#32, 0xcb0a0128#32, 0xeb13011f#32, 0x9a933108#32, 0xf100415f#32, 0x54000160#32, 0x9100e2a9#32, 0xaa1403ea#32, 0xaa0803eb#32, 0xf94026ac#32, 0x3840154d#32, 0xf100056b#32, 0x382c692d#32, 0x91000529#32, 0x54ffff61#32, 0xf94026a9#32, 0x8b080129#32, 0xcb080273#32, 0x8b080294#32, 0xf100413f#32, 0xf90026a9#32, 0x540000c1#32, 0x9100e2a1#32, 0xaa1503e0#32, 0x52800202#32, 0x94000000#32, 0xf90026bf#32, 0xf100427f#32, 0x54000103#32, 0x927cee76#32, 0xaa1503e0#32, 0xaa1403e1#32, 0xaa1603e2#32, 0x94000000#32, 0x8b160294#32, 0x92400e73#32, 0xb4000133#32, 0xaa1f03e8#32, 0x9100e2a9#32, 0x38686a8a#32, 0x3828692a#32, 0x91000508#32, 0xeb08027f#32, 0x54ffff81#32, 0xf90026b3#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32, 0xd100c3ff#32, 0xa9024ff4#32, 0xaa0103f3#32, 0xf100405f#32, 0xaa0003f4#32, 0xa9017bfd#32, 0x910043fd#32, 0x54000963#32, 0x2944a688#32, 0x2945ae8a#32, 0xb940368c#32, 0x29403a6d#32, 0x2941426f#32, 0x91004273#32, 0xd1004042#32, 0xaa0e81b1#32, 0x120065ad#32, 0xaa0f81ce#32, 0xaa1081ef#32, 0x0b0d0108#32, 0xd35ace31#32, 0x0b50218c#32, 0xd354b5cd#32, 0xd34e9dee#32, 0x0b090229#32, 0x0b0a01aa#32, 0x52a0200d#32, 0x0b0e016b#32, 0x0b0d018c#32, 0x2904a688#32, 0x2905ae8a#32, 0xb900368c#32, 0x29403a8f#32, 0x2943c280#32, 0x29428683#32, 0x9ba87ded#32, 0xf1003c5f#32, 0x9ba97df1#32, 0x9ba9360d#32, 0x9baa4611#32, 0x9baa340d#32, 0x9bab4411#32, 0x9bab342d#32, 0x9bac4431#32, 0xb9400a81#32, 0x9baa7df2#32, 0x9bac346d#32, 0x9ba845d1#32, 0x9bab4a12#32, 0x9bac4812#32, 0x8b4d6a31#32, 0x9ba949d2#32, 0x120065ad#32, 0x9bab7de3#32, 0x9ba84832#32, 0xd35afe25#32, 0x9bac7def#32, 0x29419280#32, 0x9bac0e0c#32, 0x8b254250#32, 0x9baa31cc#32, 0x9ba9302c#32, 0xd35afe12#32, 0x9ba8300c#32, 0x9bab3dcb#32, 0x9baa2c2a#32, 0x8b32418b#32, 0x9ba92809#32, 0x1200660a#32, 0x9ba82488#32, 0xd35afd69#32, 0x1200656b#32, 0x2905ae8a#32, 0x8b294108#32, 0xd35afd09#32, 0x1200650c#32, 0xb900368c#32, 0x0b090928#32, 0x12006629#32, 0x0b0d0108#32, 0x2904a688#32, 0x54fff748#32, 0xb4000522#32, 0xaa1f03e8#32, 0x910003e9#32, 0x38686a6a#32, 0x3828692a#32, 0x91000508#32, 0xeb08005f#32, 0x54ffff81#32, 0xd100050a#32, 0x910003e9#32, 0xf100355f#32, 0x5280002a#32, 0x3822692a#32, 0x54000128#32, 0x528001ca#32, 0x8b080128#32, 0x2a1f03e1#32, 0xeb02014a#32, 0x91000500#32, 0x9a8a33e9#32, 0x91000522#32, 0x94000000#32, 0x294027e8#32, 0x29412fea#32, 0x2944ba8d#32, 0xaa09810c#32, 0xb9402e92#32, 0x12006508#32, 0xaa0a8129#32, 0xaa0b814a#32, 0xaa1f03e2#32, 0x29463e80#32, 0xd35acd90#32, 0xd354b531#32, 0xd34e9d41#32, 0x0b0801a8#32, 0x0b4b21ec#32, 0x0b0e0209#32, 0x0b12022a#32, 0x0b01000b#32, 0x17ffffa6#32, 0xa9424ff4#32, 0xa9417bfd#32, 0x9100c3ff#32, 0xd65f03c0#32, 0xa9be7bfd#32, 0x4b0003e8#32, 0xa9014ff4#32, 0xaa0103f3#32, 0x92401508#32, 0x910003fd#32, 0x8b080014#32, 0xf9402682#32, 0xb4000082#32, 0x9100e281#32, 0xaa1403e0#32, 0x94000000#32, 0x2944a688#32, 0x2945ae8a#32, 0xb940368c#32, 0x0b486929#32, 0x12006508#32, 0x0b49694a#32, 0x12006529#32, 0x0b4a696b#32, 0x1200654a#32, 0x0b4b698c#32, 0x1200656b#32, 0x531a7d8d#32, 0x32061591#32, 0x0b0d09ad#32, 0x0b0801a8#32, 0x1200650d#32, 0x0b486928#32, 0x110015a9#32, 0x0b49690e#32, 0x0b4e694f#32, 0x0b4f6970#32, 0x0b506a31#32, 0x531f7e20#32, 0x131f7e32#32, 0x51000400#32, 0x0a080248#32, 0x0a0a024a#32, 0x12006401#32, 0x0a0d024d#32, 0x0a0b024b#32, 0x0a0e002e#32, 0x0a0f002f#32, 0x0a090029#32, 0x0a100030#32, 0x2a0f014a#32, 0x2a0e0108#32, 0x0a12018c#32, 0x2a0901a9#32, 0x530c7d4d#32, 0x294a0692#32, 0x2a10016b#32, 0x53067d10#32, 0x0a110011#32, 0x294b3e8e#32, 0x2a086920#32, 0x2a0b39ad#32, 0x2a0a5210#32, 0x2904a289#32, 0x1200658c#32, 0x2b120008#32, 0x8b0e01a9#32, 0x53127d6d#32, 0x9a01020e#32, 0x2905ae8a#32, 0x2a0c022a#32, 0x8b4e8129#32, 0xb900368a#32, 0x2a0a21aa#32, 0x29003a68#32, 0xd360fd28#32, 0x0b0f014a#32, 0x0b080148#32, 0x29012269#32, 0xa9414ff4#32, 0xa8c27bfd#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem seg3 : (bsslAeadText.relocs.all fun r => decide (r.off < 10932 ∨ 10932 + 136 ≤ r.off)) = true := by
  decide +kernel

theorem seg4 : (bsslAeadText.relocs.all fun r => decide (r.off < 11072 ∨ 11072 + 264 ≤ r.off)) = true := by
  decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
include hP

theorem c_11024 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11024) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 220 11024 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11028 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11028) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 221 11028 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11032 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11032) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 222 11032 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11036 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11036) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 223 11036 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11040 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11040) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x000000000000003f#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 224 11040 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11044 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11044) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 225 11044 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11048 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11048) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 226 11048 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11052 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11052) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000048#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 227 11052 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11056 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11056) =
    some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 228 11056 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11060 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11060) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x14#5) 0x038#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 229 11060 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11064 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11064) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 230 11064 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11068 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11068) =
    some (.bl (pl.base + BitVec.ofNat 64 10516 - (pl.base + BitVec.ofNat 64 11068))) := fun hCL => by
  rw [fetch_bl hP hCL (r := { off := 11068, kind := .call26, sym := "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [crypto_poly1305_poly1305_cc]" }) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel),
    target_symbol (o := 10516) rfl rfl (by decide +kernel)]

theorem c_11072 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11072) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000024#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 232 11072 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11076 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11076) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000002c#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 233 11076 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11080 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11080) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000034#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 234 11080 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11084 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11084) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 235 11084 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11088 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11088) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 236 11088 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11092 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11092) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 237 11092 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11096 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11096) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 238 11096 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11100 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11100) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 239 11100 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11104 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11104) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 240 11104 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11108 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11108) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 241 11108 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11112 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11112) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 242 11112 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11116 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11116) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0c#5) 26 31) :=
  fun hCL => fetch_slice hP hCL sl_poly 243 11116 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11120 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11120) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0c#5) 0xfc000000fc000000#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 244 11120 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11124 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11124) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 2) :=
  fun hCL => fetch_slice hP hCL sl_poly 245 11124 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11128 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11128) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 246 11128 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11132 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11132) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x08#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 247 11132 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11136 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11136) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 248 11136 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11140 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11140) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) 0x005#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 249 11140 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11144 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11144) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 250 11144 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11148 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11148) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 251 11148 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11152 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11152) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 252 11152 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11156 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11156) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 253 11156 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11160 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11160) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x11#5) 31 31) :=
  fun hCL => fetch_slice hP hCL sl_poly 254 11160 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11164 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11164) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.SBFM) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x11#5) 31 31) :=
  fun hCL => fetch_slice hP hCL sl_poly 255 11164 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11168 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11168) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) 0x001#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 256 11168 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11172 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11172) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 257 11172 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11176 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11176) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 258 11176 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11180 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11180) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x00#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 259 11180 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11184 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11184) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 260 11184 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11188 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11188) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 261 11188 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11192 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11192) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 262 11192 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11196 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11196) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 263 11196 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11200 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11200) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 264 11200 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11204 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11204) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 265 11204 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11208 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11208) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 266 11208 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11212 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11212) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 267 11212 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11216 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11216) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 268 11216 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11220 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11220) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 269 11220 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11224 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11224) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0a#5) 12 31) :=
  fun hCL => fetch_slice hP hCL sl_poly 270 11224 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11228 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11228) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x01#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000050#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 271 11228 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11232 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11232) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 272 11232 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11236 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11236) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x08#5) 6 31) :=
  fun hCL => fetch_slice hP hCL sl_poly 273 11236 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11240 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11240) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 274 11240 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11244 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11244) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000058#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 275 11244 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11248 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11248) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 276 11248 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11252 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11252) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 14) :=
  fun hCL => fetch_slice hP hCL sl_poly 277 11252 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11256 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11256) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 20) :=
  fun hCL => fetch_slice hP hCL sl_poly 278 11256 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11260 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11260) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000024#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 279 11260 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11264 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11264) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 280 11264 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11268 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11268) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 281 11268 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11272 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11272) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 282 11272 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11276 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11276) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0b#5) 18 31) :=
  fun hCL => fetch_slice hP hCL sl_poly 283 11276 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11280 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11280) =
    some (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x01#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 284 11280 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11284 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11284) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000002c#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 285 11284 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11288 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11288) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 286 11288 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11292 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11292) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSR) 32) :=
  fun hCL => fetch_slice hP hCL sl_poly 287 11292 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11296 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11296) =
    some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000034#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 288 11296 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11300 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11300) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 8) :=
  fun hCL => fetch_slice hP hCL sl_poly 289 11300 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11304 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11304) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000000#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 290 11304 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11308 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11308) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) 32 63) :=
  fun hCL => fetch_slice hP hCL sl_poly 291 11308 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11312 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11312) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 292 11312 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11316 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11316) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 293 11316 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11320 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11320) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000008#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 294 11320 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11324 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11324) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 295 11324 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11328 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11328) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 296 11328 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

theorem c_11332 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11332) =
    some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 297 11332 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg4 (by decide) (by decide)) (by rfl)

end

end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- The representation predicate: with `S` the bytes of `st` from the first 64-byte-aligned
address `a + ((64 - a mod 64) mod 64)`, `R` the clamped `r` of the key and `k` the length of the
whole 16-byte blocks of `m`: `st` has 512 bytes and `key` 32; the first 56 bytes of `S` satisfy
`StateOk`; the `r` limbs have the value `R`; `buf_used` is `|m| mod 16` and `buf` begins with the
last `|m| mod 16` bytes of `m`; the key field holds the last 16 key bytes; and the accumulator
limbs are congruent modulo `2^130 - 5` to RFC 8439's loop run on the whole blocks of `m`. -/
def Rep : PolyRep := fun a st key m =>
  let S := st.drop ((64 - a.toNat % 64) % 64)
  let R := Poly1305Boringssl.clamp (Poly1305Boringssl.leBytesToNum (key.take 16))
  let k := m.length / 16 * 16
  st.length = 512 ∧ key.length = 32 ∧
    StateOk (S.take 56) ∧
    limbVal (rLimb S) = R ∧
    Poly1305Boringssl.leBytesToNum ((S.drop 72).take 8) = m.length % 16 ∧
    (S.drop 56).take (m.length % 16) = m.drop k ∧
    (S.drop 80).take 16 = key.drop 16 ∧
    limbVal (hLimb S) % Poly1305Boringssl.p1305 =
      Poly1305Boringssl.accumulate R 0 (m.take k) % Poly1305Boringssl.p1305

/-- Contract of the block routine `poly1305_update(state, in, len)` (text offset 10516), ghost
`(ro, st, msg)`: entered with `x0 = state` owning the 56 state bytes `st` with `StateOk st`,
`x1 = in` with the bytes `msg` (owned or read-only), `x2 = msg.length`, and `4144` bytes of stack
below `sp` (its own 48 and the 4096 of the `memset` hook), it returns with new state bytes `st'`
that satisfy `StateOk`, keep the first 36 bytes, and whose accumulator is congruent modulo
`2^130 - 5` to `accumulate` run on `msg`; `msg` and the stack handed back. -/
def blkSpec : Spec (Bool × List (BitVec 8) × List (BitVec 8)) where
  pre x s0 :=
    match x with
    | (ro, st, msg) =>
      ⌜StateOk st ∧ (s0.readReg64 Reg.x2).toNat = msg.length⌝ ∗
        (s0.readReg64 Reg.x0 ↦ₛ st) ∗ bytesIn ro (s0.readReg64 Reg.x1) msg ∗ stackFrame s0 4144
  post x s0 sf :=
    match x with
    | (ro, st, msg) =>
      (∃∗ st' : List (BitVec 8), (s0.readReg64 Reg.x0 ↦ₛ st') ∗
          ⌜StateOk st' ∧ st'.take 36 = st.take 36 ∧
            limbVal (hLimb st') % Poly1305Boringssl.p1305 =
              Poly1305Boringssl.accumulate (limbVal (rLimb st)) (limbVal (hLimb st)) msg %
                Poly1305Boringssl.p1305⌝) ∗
        bytesIn ro (s0.readReg64 Reg.x1) msg ∗ stackFrame sf 4144

/-- A final state with the entry trace satisfies the postcondition that keeps the trace. -/
theorem keeps_post {α : Type} {spec : Spec α} {x : α} {s0 sf : State} {m : Memory} {F : SepProp}
    (ht : sf.trace = s0.trace) (h : m ⊨ spec.post x s0 sf ∗ F) :
    m ⊨ spec.keepsTrace.post x s0 sf ∗ F := by
  show m ⊨ (⌜sf.trace = s0.trace⌝ ∗ spec.post x s0 sf) ∗ F
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨ht, h⟩

/-- The entry rule: a judgment `internalOkAll` from a `Run` of the entry state to a normal return. -/
theorem internalOkAll_of_run {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (env.pl.base + BitVec.ofNat 64 off) (spec cpu env) x R s0 →
        Run cpu env.pl ex s0 (Done env.pl (spec cpu env) x R s0)) :
    internalOkAll name spec :=
  internalOkAll_of off hsym hmem (codeOkAll_of fun cpu env ex x R s0 he => h cpu env ex x R s0 he he.2.2.2.2.2)

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Port

open Poly1305Boringssl

theorem accumulate_nil (R a : Nat) : accumulate R a [] = a := rfl

theorem accumulate_short (R a : Nat) (L : List (BitVec 8)) (h0 : 0 < L.length) (h : L.length ≤ 16) :
    accumulate R a L = R * (a + leBytesToNum (L ++ [1#8])) % p1305 := by
  have : (L.length + 15) / 16 = 1 := by omega
  simp [accumulate, this, List.take_of_length_le h]

theorem accumulate_long (R a : Nat) (L : List (BitVec 8)) (h : 16 ≤ L.length) :
    accumulate R a L = accumulate R (R * (a + leBytesToNum (L.take 16 ++ [1#8])) % p1305) (L.drop 16) := by
  have e : (L.length + 15) / 16 = ((L.drop 16).length + 15) / 16 + 1 := by simp; omega
  unfold accumulate
  rw [e, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.mul_zero, List.drop_zero]
  congr 1
  funext x y
  rw [List.drop_drop]
  rw [show 16 * y.succ = 16 + 16 * y by omega]

theorem accumulate_mod (R a a' : Nat) (L : List (BitVec 8)) (h : a % p1305 = a' % p1305) :
    accumulate R a L % p1305 = accumulate R a' L % p1305 := by
  by_cases h0 : L.length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simpa [accumulate_nil] using h
  · have hpos : 0 < L.length := by omega
    have step : ∀ b, R * (a + b) % p1305 = R * (a' + b) % p1305 := by
      intro b; rw [Nat.mul_mod, Nat.add_mod, h, ← Nat.add_mod, ← Nat.mul_mod]
    by_cases hl : 16 ≤ L.length
    · rw [accumulate_long R a L hl, accumulate_long R a' L hl, step]
    · rw [accumulate_short R a L hpos (by omega), accumulate_short R a' L hpos (by omega), step]

end AeadNoLeaksK7.Port

namespace AeadNoLeaksK7.Port

/-- The low halves of `v8`..`v15` of `v'` are those of `v` (what a call keeps, `done_of_mkS` needs). -/
def VKept (v' v : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v' k).truncate 64 = (v k).truncate 64

theorem VKept.refl (v : BitVec 5 → BitVec 128) : VKept v v := fun _ _ _ => rfl

end AeadNoLeaksK7.Port
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

theorem or_add_lo {a b k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 32) :
    (a ||| b * 2 ^ k % 2 ^ 32) = a + b * 2 ^ k % 2 ^ 32 := by
  have e : b * 2 ^ k % 2 ^ 32 = (b % 2 ^ (32 - k)) <<< k := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 32 = 2 ^ (32 - k) * 2 ^ k by
      rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_right]
  rw [e, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha]
  omega

theorem and_ones_l {x : Nat} (hx : x < 2 ^ 32) : (2 ^ 32 - 1) &&& x = x := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem and_ones_r {x : Nat} (hx : x < 2 ^ 32) : x &&& (2 ^ 32 - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem and_m26_l (x : Nat) : (2 ^ 26 - 1) &&& x = x % 2 ^ 26 := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

set_option maxHeartbeats 4000000 in
/-- The select stage: `h` or `h - p` limb by limb. -/
theorem fin_select (x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    x32 x33 x34 x35 x37 x39 x43 x48 : Nat)
    (b6 : x6 < 2 ^ 26) (b7 : x7 < 2 ^ 32) (b8 : x8 < 2 ^ 26) (b13 : x13 < 2 ^ 26) (b14 : x14 < 2 ^ 26)
    (e15 : x15 = x13 + 5)
    (e16 : x16 = x14 + x15 / 2 ^ 26)
    (e17 : x17 = x6 + x16 / 2 ^ 26)
    (e18 : x18 = x8 + x17 / 2 ^ 26)
    (e19 : x19 = (2 ^ 32 - 2 ^ 26 + x7 % 2 ^ 26 + x18 / 2 ^ 26) % 2 ^ 32)
    (h20 : x20 = x19 % 2 ^ 32 / 2 ^ 31)
    (h21 : x21 = if 2 ^ 31 ≤ x19 % 2 ^ 32 then 2 ^ 32 - 1 else 0)
    (h22 : x22 = (x20 % 2 ^ 32 + 2 ^ 32 - 1) % 2 ^ 32)
    (h23 : x23 = (x21 % 2 ^ 32 &&& x14 % 2 ^ 32))
    (h24 : x24 = (x21 % 2 ^ 32 &&& x6 % 2 ^ 32))
    (h25 : x25 = x22 % 2 ^ 26)
    (h26 : x26 = (x21 % 2 ^ 32 &&& x13 % 2 ^ 32))
    (h27 : x27 = (x21 % 2 ^ 32 &&& x8 % 2 ^ 32))
    (h28 : x28 = (x25 % 2 ^ 32 &&& x16 % 2 ^ 32))
    (h29 : x29 = (x25 % 2 ^ 32 &&& x17 % 2 ^ 32))
    (h30 : x30 = (x25 % 2 ^ 32 &&& x15 % 2 ^ 32))
    (h31 : x31 = (x25 % 2 ^ 32 &&& x18 % 2 ^ 32))
    (h32 : x32 = (x24 % 2 ^ 32 ||| x29 * 2 ^ 0 % 2 ^ 32))
    (h33 : x33 = (x23 % 2 ^ 32 ||| x28 * 2 ^ 0 % 2 ^ 32))
    (h34 : x34 = (x7 % 2 ^ 32 &&& x21 % 2 ^ 32))
    (h35 : x35 = (x26 % 2 ^ 32 ||| x30 * 2 ^ 0 % 2 ^ 32))
    (h37 : x37 = (x27 % 2 ^ 32 ||| x31 * 2 ^ 0 % 2 ^ 32))
    (h39 : x39 = (x22 % 2 ^ 32 &&& x19 % 2 ^ 32))
    (h43 : x43 = x34 % 2 ^ 26)
    (h48 : x48 = (x39 % 2 ^ 32 ||| x43 * 2 ^ 0 % 2 ^ 32)) :
    x35 < 2 ^ 26 ∧ x33 < 2 ^ 26 ∧ x32 < 2 ^ 26 ∧ x37 < 2 ^ 26 ∧ x48 < 2 ^ 26 ∧
    x35 + 2 ^ 26 * x33 + 2 ^ 52 * x32 + 2 ^ 78 * x37 + 2 ^ 104 * x48 =
      (x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26)) % (2 ^ 130 - 5) := by
  simp only [Nat.pow_zero, Nat.mul_one] at h32 h33 h35 h37 h48
  have m : ∀ x : Nat, x < 2 ^ 26 → x % 2 ^ 32 = x := fun x hx => Nat.mod_eq_of_lt (by omega)
  rw [m _ b14] at h23; rw [m _ b6] at h24; rw [m _ b13] at h26; rw [m _ b8] at h27
  rw [Nat.mod_eq_of_lt b7] at h34
  have hg : x13 + 5 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) =
      x15 % 2 ^ 26 + 2 ^ 26 * (x16 % 2 ^ 26) + 2 ^ 52 * (x17 % 2 ^ 26) + 2 ^ 78 * (x18 % 2 ^ 26) +
        2 ^ 104 * (x7 % 2 ^ 26 + x18 / 2 ^ 26) := by
    clear * - e15 e16 e17 e18; omega
  by_cases hs : 2 ^ 31 ≤ x19 % 2 ^ 32
  · -- h is below p: keep h
    have hx21 : x21 = 2 ^ 32 - 1 := by rw [h21, if_pos hs]
    have hx20 : x20 = 1 := by clear * - h20 hs; omega
    have hx22 : x22 = 0 := by rw [h22, hx20]; rfl
    have hx25 : x25 = 0 := by rw [h25, hx22]; rfl
    rw [hx21, show (2 ^ 32 - 1) % 2 ^ 32 = 2 ^ 32 - 1 from rfl] at h23 h24 h26 h27 h34
    rw [and_ones_l (by omega)] at h23 h24 h26 h27
    rw [and_ones_r b7] at h34
    rw [hx25, Nat.zero_mod, Nat.zero_and] at h28 h29 h30 h31
    rw [hx22, Nat.zero_mod, Nat.zero_and] at h39
    rw [h28, Nat.zero_mod, Nat.or_zero, h23, m _ b14] at h33
    rw [h29, Nat.zero_mod, Nat.or_zero, h24, m _ b6] at h32
    rw [h30, Nat.zero_mod, Nat.or_zero, h26, m _ b13] at h35
    rw [h31, Nat.zero_mod, Nat.or_zero, h27, m _ b8] at h37
    rw [h39, Nat.zero_mod, Nat.zero_or, h43, h34] at h48
    have h48' : x48 = x7 % 2 ^ 26 := by rw [h48]; omega
    rw [h33, h32, h35, h37, h48']
    clear * - hs e15 e16 e17 e18 e19 b6 b7 b8 b13 b14 hg
    refine ⟨b13, b14, b6, b8, by omega, ?_⟩
    have hlt : x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) < 2 ^ 130 - 5 := by
      omega
    rw [Nat.mod_eq_of_lt hlt]
  · -- h is at least p: take g = h - p
    have hx21 : x21 = 0 := by rw [h21, if_neg hs]
    have hx20 : x20 = 0 := by clear * - h20 hs; omega
    have hx22 : x22 = 2 ^ 32 - 1 := by rw [h22, hx20]; rfl
    have hx25 : x25 = 2 ^ 26 - 1 := by rw [h25, hx22]; rfl
    rw [hx21, Nat.zero_mod, Nat.zero_and] at h23 h24 h26 h27
    rw [hx21, Nat.zero_mod, Nat.and_zero] at h34
    rw [hx25, show (2 ^ 26 - 1) % 2 ^ 32 = 2 ^ 26 - 1 from rfl, and_m26_l] at h28 h29 h30 h31
    rw [hx22, show (2 ^ 32 - 1) % 2 ^ 32 = 2 ^ 32 - 1 from rfl, and_ones_l (Nat.mod_lt _ (by decide))] at h39
    rw [h23, Nat.zero_mod, Nat.zero_or, h28] at h33
    rw [h24, Nat.zero_mod, Nat.zero_or, h29] at h32
    rw [h26, Nat.zero_mod, Nat.zero_or, h30] at h35
    rw [h27, Nat.zero_mod, Nat.zero_or, h31] at h37
    rw [h43, h34, Nat.zero_mod, Nat.zero_mod, Nat.or_zero, h39] at h48
    rw [h33, h32, h35, h37, h48]
    clear * - hs e15 e16 e17 e18 e19 b6 b7 b8 b13 b14 hg
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    have hge : 2 ^ 130 - 5 ≤ x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) := by
      omega
    have hlt : x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) < 2 * (2 ^ 130 - 5) := by
      omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxHeartbeats 4000000 in
/-- The packing stage: limbs to 32-bit words, plus the key with carries. -/
theorem fin_pack (s0 s1 s2 s3 s4 K0 K1 K2 K3 x36 x38 x40 x41 x42 x44 x45 x46 x47 x49 x50 x51 x52 x53 : Nat)
    (C : Bool) (b0 : s0 < 2 ^ 26) (b1 : s1 < 2 ^ 26) (b2 : s2 < 2 ^ 26) (b3 : s3 < 2 ^ 26)
    (b4 : s4 < 2 ^ 26) (bK0 : K0 < 2 ^ 32) (bK1 : K1 < 2 ^ 32) (bK2 : K2 < 2 ^ 32) (bK3 : K3 < 2 ^ 32)
    (h36 : x36 = s2 / 2 ^ 12) (h38 : x38 = s1 / 2 ^ 6)
    (h40 : x40 = s0 + s1 * 2 ^ 26 % 2 ^ 32)
    (h41 : x41 = x36 + s3 * 2 ^ 14 % 2 ^ 32)
    (h42 : x42 = x38 + s2 * 2 ^ 20 % 2 ^ 32)
    (h44 : x44 = (x40 % 2 ^ 32 + K0 % 2 ^ 32) % 2 ^ 32)
    (hC : C = decide (2 ^ 32 ≤ x40 % 2 ^ 32 + K0 % 2 ^ 32))
    (h45 : x45 = (x41 + K2) % 2 ^ 64)
    (h46 : x46 = s3 / 2 ^ 18)
    (h47 : x47 = (x42 + K1 + (if C then 1 else 0)) % 2 ^ 64)
    (h49 : x49 = (x45 + x47 / 2 ^ 32) % 2 ^ 64)
    (h50 : x50 = x46 + s4 * 2 ^ 8 % 2 ^ 32)
    (h51 : x51 = x49 / 2 ^ 32)
    (h52 : x52 = (x50 % 2 ^ 32 + K3 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (h53 : x53 = (x52 % 2 ^ 32 + x51 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32) :
    let N := s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4 +
      (K0 + 2 ^ 32 * K1 + 2 ^ 64 * K2 + 2 ^ 96 * K3)
    x44 % 2 ^ 32 = N % 2 ^ 32 ∧ x47 % 2 ^ 32 = N / 2 ^ 32 % 2 ^ 32 ∧
      x49 % 2 ^ 32 = N / 2 ^ 64 % 2 ^ 32 ∧ x53 % 2 ^ 32 = N / 2 ^ 96 % 2 ^ 32 := by
  intro N
  have c : (if C then 1 else 0) = (s0 + s1 * 2 ^ 26 % 2 ^ 32 + K0) / 2 ^ 32 := by
    rw [hC, h40]; split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
  rw [c, ← h40] at h47
  -- words of the packed value
  have w0 : s0 + s1 * 2 ^ 26 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) % 2 ^ 32 := by
    omega
  have w1 : x38 + s2 * 2 ^ 20 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) / 2 ^ 32 % 2 ^ 32 := by
    omega
  have w2 : x36 + s3 * 2 ^ 14 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) / 2 ^ 64 % 2 ^ 32 := by
    omega
  have w3 : x46 + s4 * 2 ^ 8 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) / 2 ^ 96 % 2 ^ 32 := by
    omega
  rw [← h40] at w0
  rw [← h42] at w1
  rw [← h41] at w2
  rw [← h50] at w3
  obtain ⟨S, hSdef⟩ : ∃ S, S = s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4 := ⟨_, rfl⟩
  rw [← hSdef] at w0 w1 w2 w3
  simp only [N]
  rw [← hSdef]
  have bx40 : x40 < 2 ^ 32 := by omega
  have bx41 : x41 < 2 ^ 32 := by omega
  have bx42 : x42 < 2 ^ 32 := by omega
  have bx50 : x50 < 2 ^ 32 := by omega
  rw [← h40] at c
  clear h36 h38 h40 h41 h42 h46 h50 hC c b0 b1 b2 b3 b4 hSdef
  have hS : S = x40 + 2 ^ 32 * x42 + 2 ^ 64 * x41 + 2 ^ 96 * x50 + 2 ^ 128 * (S / 2 ^ 128) := by
    clear * - w0 w1 w2 w3; omega
  have e47 : x47 = x42 + K1 + (x40 + K0) / 2 ^ 32 := by clear * - h47 bx42 bK1 bx40 bK0; omega
  have e45 : x45 = x41 + K2 := by clear * - h45 bx41 bK2; omega
  have e49 : x49 = x41 + K2 + x47 / 2 ^ 32 := by clear * - h49 e45 e47 bx41 bK2 bx42 bK1 bx40 bK0; omega
  have hN : S + (K0 + 2 ^ 32 * K1 + 2 ^ 64 * K2 + 2 ^ 96 * K3) = x44 % 2 ^ 32 + 2 ^ 32 * (x47 % 2 ^ 32) + 2 ^ 64 * (x49 % 2 ^ 32) + 2 ^ 96 * (x53 % 2 ^ 32) +
      2 ^ 128 * (S / 2 ^ 128 + (x50 + K3 + x49 / 2 ^ 32) / 2 ^ 32) := by
    clear * - hS h44 e47 e49 h51 h52 h53 bx40 bx41 bx42 bx50 bK0 bK1 bK2 bK3
    omega
  rw [hN]
  have ba0 := Nat.mod_lt x44 (show 0 < 2 ^ 32 by decide)
  have ba1 := Nat.mod_lt x47 (show 0 < 2 ^ 32 by decide)
  have ba2 := Nat.mod_lt x49 (show 0 < 2 ^ 32 by decide)
  have ba3 := Nat.mod_lt x53 (show 0 < 2 ^ 32 by decide)
  generalize x44 % 2 ^ 32 = A0 at *
  generalize x47 % 2 ^ 32 = A1 at *
  generalize x49 % 2 ^ 32 = A2 at *
  generalize x53 % 2 ^ 32 = A3 at *
  generalize S / 2 ^ 128 + (x50 + K3 + x49 / 2 ^ 32) / 2 ^ 32 = Z
  clear * - ba0 ba1 ba2 ba3
  refine ⟨by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
/-- The straight-line part of `CRYPTO_poly1305_finish`. -/
theorem fin_math (H0 H1 H2 H3 H4 K0 K1 K2 K3 : Nat)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48
      x49 x50 x51 x52 x53 : Nat) (C : Bool)
    (bH0 : H0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (bH1 : H1 < 2 ^ 26) (bH2 : H2 < 2 ^ 26) (bH3 : H3 < 2 ^ 26)
    (bH4 : H4 < 2 ^ 26) (bK0 : K0 < 2 ^ 32) (bK1 : K1 < 2 ^ 32) (bK2 : K2 < 2 ^ 32) (bK3 : K3 < 2 ^ 32)
    (h1 : x1 = (H1 % 2 ^ 32 + H0 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h2 : x2 = H0 % 2 ^ 26)
    (h3 : x3 = (H2 % 2 ^ 32 + x1 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h4 : x4 = x1 % 2 ^ 26)
    (h5 : x5 = (H3 % 2 ^ 32 + x3 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h6 : x6 = x3 % 2 ^ 26)
    (h7 : x7 = (H4 % 2 ^ 32 + x5 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h8 : x8 = x5 % 2 ^ 26)
    (h9 : x9 = x7 % 2 ^ 32 / 2 ^ 26)
    (h10 : x10 = 0xfc000000 + x7 % 2 ^ 26)
    (h11 : x11 = (x9 % 2 ^ 32 + x9 % 2 ^ 32 * 2 ^ 2) % 2 ^ 32)
    (h12 : x12 = (x11 % 2 ^ 32 + x2 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (h13 : x13 = x12 % 2 ^ 26)
    (h14 : x14 = (x4 % 2 ^ 32 + x12 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h15 : x15 = (x13 % 2 ^ 32 + 5) % 2 ^ 32)
    (h16 : x16 = (x14 % 2 ^ 32 + x15 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h17 : x17 = (x6 % 2 ^ 32 + x16 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h18 : x18 = (x8 % 2 ^ 32 + x17 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h19 : x19 = (x10 % 2 ^ 32 + x18 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h20 : x20 = x19 % 2 ^ 32 / 2 ^ 31)
    (h21 : x21 = if 2 ^ 31 ≤ x19 % 2 ^ 32 then 2 ^ 32 - 1 else 0)
    (h22 : x22 = (x20 % 2 ^ 32 + 2 ^ 32 - 1) % 2 ^ 32)
    (h23 : x23 = (x21 % 2 ^ 32 &&& x14 % 2 ^ 32))
    (h24 : x24 = (x21 % 2 ^ 32 &&& x6 % 2 ^ 32))
    (h25 : x25 = x22 % 2 ^ 26)
    (h26 : x26 = (x21 % 2 ^ 32 &&& x13 % 2 ^ 32))
    (h27 : x27 = (x21 % 2 ^ 32 &&& x8 % 2 ^ 32))
    (h28 : x28 = (x25 % 2 ^ 32 &&& x16 % 2 ^ 32))
    (h29 : x29 = (x25 % 2 ^ 32 &&& x17 % 2 ^ 32))
    (h30 : x30 = (x25 % 2 ^ 32 &&& x15 % 2 ^ 32))
    (h31 : x31 = (x25 % 2 ^ 32 &&& x18 % 2 ^ 32))
    (h32 : x32 = (x24 % 2 ^ 32 ||| x29 * 2 ^ 0 % 2 ^ 32))
    (h33 : x33 = (x23 % 2 ^ 32 ||| x28 * 2 ^ 0 % 2 ^ 32))
    (h34 : x34 = (x7 % 2 ^ 32 &&& x21 % 2 ^ 32))
    (h35 : x35 = (x26 % 2 ^ 32 ||| x30 * 2 ^ 0 % 2 ^ 32))
    (h36 : x36 = x32 % 2 ^ 32 / 2 ^ 12)
    (h37 : x37 = (x27 % 2 ^ 32 ||| x31 * 2 ^ 0 % 2 ^ 32))
    (h38 : x38 = x33 % 2 ^ 32 / 2 ^ 6)
    (h39 : x39 = (x22 % 2 ^ 32 &&& x19 % 2 ^ 32))
    (h40 : x40 = (x35 % 2 ^ 32 ||| x33 * 2 ^ 26 % 2 ^ 32))
    (h41 : x41 = (x36 % 2 ^ 32 ||| x37 * 2 ^ 14 % 2 ^ 32))
    (h42 : x42 = (x38 % 2 ^ 32 ||| x32 * 2 ^ 20 % 2 ^ 32))
    (h43 : x43 = x34 % 2 ^ 26)
    (h44 : x44 = (x40 % 2 ^ 32 + K0 % 2 ^ 32) % 2 ^ 32)
    (hC : C = decide (2 ^ 32 ≤ x40 % 2 ^ 32 + K0 % 2 ^ 32))
    (h45 : x45 = (x41 + K2) % 2 ^ 64)
    (h46 : x46 = x37 % 2 ^ 32 / 2 ^ 18)
    (h47 : x47 = (x42 + K1 + (if C then 1 else 0)) % 2 ^ 64)
    (h48 : x48 = (x39 % 2 ^ 32 ||| x43 * 2 ^ 0 % 2 ^ 32))
    (h49 : x49 = (x45 + x47 / 2 ^ 32) % 2 ^ 64)
    (h50 : x50 = (x46 % 2 ^ 32 ||| x48 * 2 ^ 8 % 2 ^ 32))
    (h51 : x51 = x49 / 2 ^ 32)
    (h52 : x52 = (x50 % 2 ^ 32 + K3 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (h53 : x53 = (x52 % 2 ^ 32 + x51 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32) :
    let N := (H0 + 2 ^ 26 * H1 + 2 ^ 52 * H2 + 2 ^ 78 * H3 + 2 ^ 104 * H4) % (2 ^ 130 - 5) +
      (K0 + 2 ^ 32 * K1 + 2 ^ 64 * K2 + 2 ^ 96 * K3)
    x44 % 2 ^ 32 = N % 2 ^ 32 ∧ x47 % 2 ^ 32 = N / 2 ^ 32 % 2 ^ 32 ∧
      x49 % 2 ^ 32 = N / 2 ^ 64 % 2 ^ 32 ∧ x53 % 2 ^ 32 = N / 2 ^ 96 % 2 ^ 32 := by
  intro N
  -- the carry chain, in plain arithmetic
  have e1 : x1 = H1 + H0 / 2 ^ 26 := by clear * - h1 bH0 bH1; omega
  have e3 : x3 = H2 + x1 / 2 ^ 26 := by clear * - h3 e1 bH0 bH1 bH2; omega
  have e5 : x5 = H3 + x3 / 2 ^ 26 := by clear * - h5 e3 e1 bH0 bH1 bH2 bH3; omega
  have e7 : x7 = H4 + x5 / 2 ^ 26 := by clear * - h7 e5 e3 e1 bH0 bH1 bH2 bH3 bH4; omega
  have b7 : x7 < 2 ^ 27 := by clear * - e7 e5 e3 e1 bH0 bH1 bH2 bH3 bH4; omega
  have e9 : x9 = x7 / 2 ^ 26 := by clear * - h9 b7; omega
  have e12 : x12 = 5 * x9 + x2 := by clear * - h11 h12 e9 b7 h2; omega
  have b4 : x4 < 2 ^ 6 ∨ x9 = 0 := by clear * - h4 e1 e3 e5 e7 e9 bH0 bH1 bH2 bH3 bH4; omega
  have b12 : x12 < 2 ^ 27 := by clear * - e12 e9 b7 h2; omega
  have b4' : x4 < 2 ^ 26 := by clear * - h4; omega
  have e14 : x14 = x4 + x12 / 2 ^ 26 := by
    clear * - h14 b12 b4'
    rw [Nat.mod_eq_of_lt (a := x12) (by omega), Nat.mod_eq_of_lt (a := x4) (by omega)] at h14
    omega
  have b14 : x14 < 2 ^ 26 := by clear * - e14 b4 e12 e9 b7 h2 h4; omega
  have e15 : x15 = x13 + 5 := by clear * - h15 h13; omega
  have e16 : x16 = x14 + x15 / 2 ^ 26 := by clear * - h16 e15 h13 b14; omega
  have e17 : x17 = x6 + x16 / 2 ^ 26 := by clear * - h17 e16 e15 h13 b14 h6; omega
  have e18 : x18 = x8 + x17 / 2 ^ 26 := by clear * - h18 e17 e16 e15 h13 b14 h6 h8; omega
  have e19 : x19 = (2 ^ 32 - 2 ^ 26 + x7 % 2 ^ 26 + x18 / 2 ^ 26) % 2 ^ 32 := by
    clear * - h19 h10 e18 e17 e16 e15 h13 b14 h6 h8; omega
  -- the value after the carry chain
  have hval : (x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26)) % (2 ^ 130 - 5) =
      (H0 + 2 ^ 26 * H1 + 2 ^ 52 * H2 + 2 ^ 78 * H3 + 2 ^ 104 * H4) % (2 ^ 130 - 5) := by
    clear * - e1 e3 e5 e7 e9 e12 e14 h13 h2 h4 h6 h8 bH0 bH1 bH2 bH3 bH4; omega
  have b6 : x6 < 2 ^ 26 := by rw [h6]; exact Nat.mod_lt _ (by decide)
  have b8 : x8 < 2 ^ 26 := by rw [h8]; exact Nat.mod_lt _ (by decide)
  have b13 : x13 < 2 ^ 26 := by rw [h13]; exact Nat.mod_lt _ (by decide)
  obtain ⟨s0b, s1b, s2b, s3b, s4b, hsel⟩ := fin_select x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x37 x39 x43 x48 b6 (by omega) b8 b13 b14
    e15 e16 e17 e18 e19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h37 h39 h43 h48
  have m : ∀ x : Nat, x < 2 ^ 26 → x % 2 ^ 32 = x := fun x hx => Nat.mod_eq_of_lt (by omega)
  rw [m _ s2b] at h36
  rw [m _ s1b] at h38
  rw [m _ s0b, or_add_lo s0b (by decide)] at h40
  have b36 : x36 < 2 ^ 14 := by rw [h36]; omega
  have b38 : x38 < 2 ^ 20 := by rw [h38]; omega
  rw [m _ s3b] at h46
  have b46 : x46 < 2 ^ 8 := by rw [h46]; omega
  rw [Nat.mod_eq_of_lt (a := x36) (by omega), or_add_lo b36 (by decide)] at h41
  rw [Nat.mod_eq_of_lt (a := x38) (by omega), or_add_lo b38 (by decide)] at h42
  rw [Nat.mod_eq_of_lt (a := x46) (by omega), or_add_lo b46 (by decide)] at h50
  have P := fin_pack x35 x33 x32 x37 x48 K0 K1 K2 K3 x36 x38 x40 x41 x42 x44 x45 x46 x47 x49 x50 x51
    x52 x53 C s0b s1b s2b s3b s4b bK0 bK1 bK2 bK3 h36 h38 h40 h41 h42 h44 hC h45 h46 h47 h49 h50 h51
    h52 h53
  simp only at P
  rw [hsel, hval] at P
  exact P

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem pc_step (b : BitVec 64) (k : Nat) : b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  addr_add b k 4

theorem u32At_drop (L : List (BitVec 8)) (off k : Nat) : u32At (L.drop off) k = u32At L (off + k) := by
  simp [u32At, List.drop_drop, Nat.add_comm]

theorem u32At_lt (L : List (BitVec 8)) (k : Nat) : u32At L k < 2 ^ 32 := by
  unfold u32At
  generalize (L.drop k) = X
  have : ∀ Y : List (BitVec 8), leBytesToNum Y < 256 ^ Y.length := by
    intro Y; induction Y with
    | nil => simp [leBytesToNum]
    | cons y Y ih =>
      simp only [leBytesToNum, List.foldr_cons, List.length_cons] at ih ⊢
      have := y.isLt
      rw [Nat.pow_succ]; nlinarith
  have h := this (X.take 4)
  have hl : (X.take 4).length ≤ 4 := by simp
  calc leBytesToNum (X.take 4) < 256 ^ (X.take 4).length := h
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) hl
    _ = 2 ^ 32 := by norm_num

theorem le16 (X : List (BitVec 8)) (h : 16 ≤ X.length) :
    leBytesToNum (X.take 16) = u32At X 0 + 2 ^ 32 * u32At X 4 + 2 ^ 64 * u32At X 8 + 2 ^ 96 * u32At X 12 := by
  match X, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest, _ =>
    simp only [u32At, leBytesToNum, List.take, List.drop, List.foldr]
    ring

theorem unpack32_bytes (w : BitVec 32) (N : Nat) (k : Nat) (hw : w.toNat = N / 2 ^ (32 * k) % 2 ^ 32) :
    unpack32 w = [BitVec.ofNat 8 (N / 256 ^ (4 * k)), BitVec.ofNat 8 (N / 256 ^ (4 * k + 1)),
      BitVec.ofNat 8 (N / 256 ^ (4 * k + 2)), BitVec.ofNat 8 (N / 256 ^ (4 * k + 3))] := by
  simp only [unpack32, List.cons.injEq, and_true]
  have p0 : (256 : Nat) ^ (4 * k) = 2 ^ (32 * k) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.mul_assoc]
  have p1 : (256 : Nat) ^ (4 * k + 1) = 2 ^ (32 * k) * 2 ^ 8 := by rw [Nat.pow_succ, p0]; norm_num
  have p2 : (256 : Nat) ^ (4 * k + 2) = 2 ^ (32 * k) * 2 ^ 16 := by
    rw [show 4 * k + 2 = 4 * k + 1 + 1 from rfl, Nat.pow_succ, p1, Nat.mul_assoc]; norm_num
  have p3 : (256 : Nat) ^ (4 * k + 3) = 2 ^ (32 * k) * 2 ^ 24 := by
    rw [show 4 * k + 3 = 4 * k + 2 + 1 from rfl, Nat.pow_succ, p2, Nat.mul_assoc]; norm_num
  rw [p0, p1, p2, p3]
  generalize hP : 2 ^ (32 * k) = P at hw
  have hPpos : 0 < P := by rw [← hP]; exact Nat.pos_of_ne_zero (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hw] <;>
    (try simp only [← Nat.div_div_eq_div_mul]) <;> omega

theorem words_to_bytes (w0 w1 w2 w3 : BitVec 32) (N : Nat) (h0 : w0.toNat = N % 2 ^ 32)
    (h1 : w1.toNat = N / 2 ^ 32 % 2 ^ 32) (h2 : w2.toNat = N / 2 ^ 64 % 2 ^ 32)
    (h3 : w3.toNat = N / 2 ^ 96 % 2 ^ 32) :
    unpack32 w0 ++ unpack32 w1 ++ unpack32 w2 ++ unpack32 w3 = numTo16LeBytes N := by
  rw [unpack32_bytes w0 N 0 (by simpa using h0), unpack32_bytes w1 N 1 (by simpa using h1),
    unpack32_bytes w2 N 2 (by simpa using h2), unpack32_bytes w3 N 3 (by simpa using h3)]
  simp [numTo16LeBytes, List.range_succ]

theorem upd_out (r : BitVec 5 → BitVec 64) (i : BitVec 5) (v : BitVec 64) {k : BitVec 5}
    (hk1 : 21 ≤ k.toNat) (hk2 : k.toNat < 29) (hi : i.toNat < 21 ∨ 29 ≤ i.toNat) :
    upd r i v k = r k := by
  rw [upd_apply, if_neg]
  intro e; subst e; omega

theorem sat_name {m : Memory} {A : BitVec 64} {L : List (BitVec 8)} {R : SepProp}
    (h : m ⊨ (A ↦ₛ L) ∗ R) : ∃ L', L' = L ∧ m ⊨ (A ↦ₛ L') ∗ R := ⟨L, rfl, h⟩

theorem rot12 {m : Memory} {X Y R : SepProp} (h : m ⊨ X ∗ Y ∗ R) : m ⊨ Y ∗ X ∗ R :=
  Satisfies.of_eq h

theorem rot13 {m : Memory} {X Y Z R : SepProp} (h : m ⊨ X ∗ Y ∗ Z ∗ R) : m ⊨ Z ∗ X ∗ Y ∗ R :=
  Satisfies.of_eq h

theorem rot13' {m : Memory} {X Y Z R : SepProp} (h : m ⊨ Z ∗ X ∗ Y ∗ R) : m ⊨ X ∗ Y ∗ Z ∗ R :=
  Satisfies.of_eq h

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

open Poly1305Boringssl

theorem accumulate_append (R : Nat) : ∀ (n : Nat) (a : Nat) (m1 m2 : List (BitVec 8)),
    m1.length = 16 * n →
    accumulate R a (m1 ++ m2) = accumulate R (accumulate R a m1) m2
  | 0, a, m1, m2, h => by
    rw [List.length_eq_zero_iff.mp (show m1.length = 0 by omega)]; rfl
  | n + 1, a, m1, m2, h => by
    rw [Port.accumulate_long R a (m1 ++ m2) (by simp; omega),
      Port.accumulate_long R a m1 (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact accumulate_append R n _ (m1.drop 16) m2 (by simp; omega)

theorem accumulate_lt (R : Nat) : ∀ (n : Nat) (a : Nat) (L : List (BitVec 8)),
    L.length ≤ 16 * n → a < p1305 → accumulate R a L < p1305
  | 0, a, L, h, ha => by
    rw [List.length_eq_zero_iff.mp (show L.length = 0 by omega)]; exact ha
  | n + 1, a, L, h, ha => by
    by_cases h0 : L.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; exact ha
    by_cases h16 : L.length ≤ 16
    · rw [Port.accumulate_short R a L (by omega) h16]
      exact Nat.mod_lt _ (by unfold p1305; norm_num)
    · rw [Port.accumulate_long R a L (by omega)]
      exact accumulate_lt R n _ _ (by simp; omega) (Nat.mod_lt _ (by unfold p1305; norm_num))

theorem accumulate_zero_lt (R : Nat) (L : List (BitVec 8)) : accumulate R 0 L < p1305 :=
  accumulate_lt R L.length 0 L (by omega) (by unfold p1305; norm_num)

theorem u32At_append_left (X Y : List (BitVec 8)) (k : Nat) (h : k + 4 ≤ X.length) :
    u32At (X ++ Y) k = u32At X k := by
  unfold u32At
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem limbVal_hLimb_append (X Y : List (BitVec 8)) (h : X.length = 56) :
    limbVal (hLimb (X ++ Y)) = limbVal (hLimb X) := by
  simp only [limbVal, hLimb]
  rw [u32At_append_left _ _ _ (by omega), u32At_append_left _ _ _ (by omega),
    u32At_append_left _ _ _ (by omega), u32At_append_left _ _ _ (by omega),
    u32At_append_left _ _ _ (by omega)]

/-- The value `fin_tail` stores is the tag, for a state split as `A ++ B ++ CD` (`A` the bytes
before the aligned struct, `B` its first 56 bytes). -/
theorem mac_eq {A B CD m key : List (BitVec 8)} {off : Nat} (hA : A.length = off)
    (hB : B.length = 56)
    (hacc : limbVal (hLimb B) % p1305 =
      accumulate (clamp (leBytesToNum (key.take 16))) 0 m % p1305)
    (hkey : (CD.drop 24).take 16 = key.drop 16) (hk : key.length = 32) :
    numTo16LeBytes (limbVal (hLimb ((A ++ B ++ CD).drop off)) % p1305 +
      leBytesToNum ((((A ++ B ++ CD).drop off).drop 80).take 16)) = poly1305Mac m key := by
  have e1 : (A ++ B ++ CD).drop off = B ++ CD := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), ← hA, List.drop_length,
      List.nil_append]
  have e2 : (B ++ CD).drop 80 = CD.drop 24 := by
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hB]
  rw [e1, e2, limbVal_hLimb_append B CD hB, hacc, hkey,
    Nat.mod_eq_of_lt (accumulate_zero_lt _ _)]
  unfold poly1305Mac
  rw [List.take_of_length_le (l := key.drop 16) (by simp [hk])]

/-- The value `fin_tail` must store, in terms of the words of the state bytes. -/
theorem tail_value (L : List (BitVec 8)) (off : Nat) (hL : L.length = 512) (hoff : off < 64) :
    limbVal (hLimb (L.drop off)) % p1305 + leBytesToNum (((L.drop off).drop 80).take 16) =
      (u32At L (off + 36) + 2 ^ 26 * u32At L (off + 40) + 2 ^ 52 * u32At L (off + 44) +
        2 ^ 78 * u32At L (off + 48) + 2 ^ 104 * u32At L (off + 52)) % (2 ^ 130 - 5) +
      (u32At L (off + 80) + 2 ^ 32 * u32At L (off + 84) + 2 ^ 64 * u32At L (off + 88) +
        2 ^ 96 * u32At L (off + 92)) := by
  rw [le16 _ (by simp only [List.length_drop, hL]; omega)]
  simp only [limbVal, hLimb, p1305, u32At_drop]

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Fin

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem mac_splice (mac : List (BitVec 8)) (hm : mac.length = 16) (A B C D : BitVec 32) :
    (mac.take 0 ++ unpack32 A ++ unpack32 B ++ mac.drop (0 + 8)).take 8 ++ unpack32 C ++ unpack32 D ++
      (mac.take 0 ++ unpack32 A ++ unpack32 B ++ mac.drop (0 + 8)).drop (8 + 8) =
    unpack32 A ++ unpack32 B ++ unpack32 C ++ unpack32 D := by
  have h8 : (mac.drop 8).length = 8 := by simp [hm]
  simp only [unpack32, List.take_zero, List.nil_append, Nat.zero_add, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons]
  rw [List.drop_drop, List.drop_of_length_le (by omega)]

set_option maxHeartbeats 8000000 in
theorem fin_tail {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {a o sp0 : BitVec 64} {off : Nat} {L mac T : List (BitVec 8)} {F : SepProp} {Q : State → Prop}
    {y19 y20 y29 y30 : BitVec 64}
    (hrun : s1.status = .Running)
    (hL : L.length = 512) (hoff : off < 64) (hmac : mac.length = 16) (hT : T.length = 4176)
    (h20 : r 20#5 = a + BitVec.ofNat 64 off) (h19 : r 19#5 = o)
    (hal : (sp0 - 32#64) &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (a ↦ₛ L) ∗ (o ↦ₛ mac) ∗ ((sp0 - 4176#64) ↦ₛ T) ∗ F)
    (hT29 : (T.drop 4144).take 8 = unpack64 y29) (hT30 : (T.drop 4152).take 8 = unpack64 y30)
    (hT20 : (T.drop 4160).take 8 = unpack64 y20) (hT19 : (T.drop 4168).take 8 = unpack64 y19)
    (hb0 : u32At L (off + 36) < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (hb1 : u32At L (off + 40) < 2 ^ 26)
    (hb2 : u32At L (off + 44) < 2 ^ 26) (hb3 : u32At L (off + 48) < 2 ^ 26)
    (hb4 : u32At L (off + 52) < 2 ^ 26)
    (hQ : ∀ (m' : Memory) (r' : BitVec 5 → BitVec 64) (ps' : PState) (L' : List (BitVec 8)),
      L'.length = 512 →
      (m' ⊨ (a ↦ₛ L') ∗ (o ↦ₛ numTo16LeBytes (limbVal (hLimb (L.drop off)) % p1305 +
          leBytesToNum (((L.drop off).drop 80).take 16))) ∗ ((sp0 - 4176#64) ↦ₛ T) ∗ F) →
      r' 19#5 = y19 → r' 20#5 = y20 → r' 29#5 = y29 → r' 30#5 = y30 →
      (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r' k = r k) →
      Q (mkS s1 y30 r' sp0 ps' m' v)) :
    Run cpu pl ex (mkS s1 (pl.base + BitVec.ofNat 64 11072) r (sp0 - 32#64) ps m v) Q := by
  -- 11072
  refine r_ldp32L hrun (c_11072 hP) hs (i := off + 36) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun H0 H1 hH0 hH1 => ?_)
  rw [show off + 36 + 4 = off + 40 from by omega] at hH1
  -- 11076
  rw [pc_step]
  refine r_ldp32L hrun (c_11076 hP) hs (i := off + 44) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun H2 H3 hH2 hH3 => ?_)
  rw [show off + 44 + 4 = off + 48 from by omega] at hH3
  -- 11080
  rw [pc_step]
  refine r_ldr32L hrun (c_11080 hP) hs (i := off + 52) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun H4 hH4 => ?_)
  -- 11084
  rw [pc_step]
  refine r_add32lsr hrun (c_11084 hP) (h := fun x1 h1 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h1
  -- 11088
  rw [pc_step]
  refine r_and32m26 hrun (c_11088 hP) (h := fun x2 h2 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h2
  -- 11092
  rw [pc_step]
  refine r_add32lsr hrun (c_11092 hP) (h := fun x3 h3 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h3
  -- 11096
  rw [pc_step]
  refine r_and32m26 hrun (c_11096 hP) (h := fun x4 h4 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h4
  -- 11100
  rw [pc_step]
  refine r_add32lsr hrun (c_11100 hP) (h := fun x5 h5 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h5
  -- 11104
  rw [pc_step]
  refine r_and32m26 hrun (c_11104 hP) (h := fun x6 h6 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h6
  -- 11108
  rw [pc_step]
  refine r_add32lsr hrun (c_11108 hP) (h := fun x7 h7 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h7
  -- 11112
  rw [pc_step]
  refine r_and32m26 hrun (c_11112 hP) (h := fun x8 h8 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h8
  -- 11116
  rw [pc_step]
  refine r_lsr32 hrun (c_11116 hP) (h := fun x9 h9 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h9
  -- 11120
  rw [pc_step]
  refine r_orr32fc hrun (c_11120 hP) (h := fun x10 h10 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h10
  -- 11124
  rw [pc_step]
  refine r_add32lsl hrun (c_11124 hP) (h := fun x11 h11 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h11
  -- 11128
  rw [pc_step]
  refine r_add32lsl hrun (c_11128 hP) (h := fun x12 h12 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h12
  -- 11132
  rw [pc_step]
  refine r_and32m26 hrun (c_11132 hP) (h := fun x13 h13 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h13
  -- 11136
  rw [pc_step]
  refine r_add32lsr hrun (c_11136 hP) (h := fun x14 h14 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h14
  -- 11140
  rw [pc_step]
  refine r_add32imm hrun (c_11140 hP) (h := fun x15 h15 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h15
  -- 11144
  rw [pc_step]
  refine r_add32lsr hrun (c_11144 hP) (h := fun x16 h16 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h16
  -- 11148
  rw [pc_step]
  refine r_add32lsr hrun (c_11148 hP) (h := fun x17 h17 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h17
  -- 11152
  rw [pc_step]
  refine r_add32lsr hrun (c_11152 hP) (h := fun x18 h18 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h18
  -- 11156
  rw [pc_step]
  refine r_add32lsr hrun (c_11156 hP) (h := fun x19 h19v => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h19v
  -- 11160
  rw [pc_step]
  refine r_lsr32 hrun (c_11160 hP) (h := fun x20 h20v => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h20v
  -- 11164
  rw [pc_step]
  refine r_asr32_31 hrun (c_11164 hP) (h := fun x21 h21 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h21
  -- 11168
  rw [pc_step]
  refine r_sub32imm hrun (c_11168 hP) (h := fun x22 h22 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h22
  -- 11172
  rw [pc_step]
  refine r_and32 hrun (c_11172 hP) (h := fun x23 h23 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h23
  -- 11176
  rw [pc_step]
  refine r_and32 hrun (c_11176 hP) (h := fun x24 h24 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h24
  -- 11180
  rw [pc_step]
  refine r_and32m26 hrun (c_11180 hP) (h := fun x25 h25 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h25
  -- 11184
  rw [pc_step]
  refine r_and32 hrun (c_11184 hP) (h := fun x26 h26 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h26
  -- 11188
  rw [pc_step]
  refine r_and32 hrun (c_11188 hP) (h := fun x27 h27 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h27
  -- 11192
  rw [pc_step]
  refine r_and32 hrun (c_11192 hP) (h := fun x28 h28 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h28
  -- 11196
  rw [pc_step]
  refine r_and32 hrun (c_11196 hP) (h := fun x29 h29 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h29
  -- 11200
  rw [pc_step]
  refine r_and32 hrun (c_11200 hP) (h := fun x30 h30 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h30
  -- 11204
  rw [pc_step]
  refine r_and32 hrun (c_11204 hP) (h := fun x31 h31 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h31
  -- 11208
  rw [pc_step]
  refine r_orr32lsl hrun (c_11208 hP) (h := fun x32 h32 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h32
  -- 11212
  rw [pc_step]
  refine r_orr32lsl hrun (c_11212 hP) (h := fun x33 h33 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h33
  -- 11216
  rw [pc_step]
  refine r_and32 hrun (c_11216 hP) (h := fun x34 h34 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h34
  -- 11220
  rw [pc_step]
  refine r_orr32lsl hrun (c_11220 hP) (h := fun x35 h35 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h35
  -- 11224
  rw [pc_step]
  refine r_lsr32 hrun (c_11224 hP) (h := fun x36 h36 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h36
  -- 11228
  rw [pc_step]
  refine r_ldp32L hrun (c_11228 hP) hs (i := off + 80) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun K0 K1 hK0 hK1 => ?_)
  rw [show off + 80 + 4 = off + 84 from by omega] at hK1
  -- 11232
  rw [pc_step]
  refine r_orr32lsl hrun (c_11232 hP) (h := fun x37 h37 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h37
  -- 11236
  rw [pc_step]
  refine r_lsr32 hrun (c_11236 hP) (h := fun x38 h38 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h38
  -- 11240
  rw [pc_step]
  refine r_and32 hrun (c_11240 hP) (h := fun x39 h39 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h39
  -- 11244
  rw [pc_step]
  refine r_ldp32L hrun (c_11244 hP) hs (i := off + 88) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun K2 K3 hK2 hK3 => ?_)
  rw [show off + 88 + 4 = off + 92 from by omega] at hK3
  -- 11248
  rw [pc_step]
  refine r_orr32lsl hrun (c_11248 hP) (h := fun x40 h40 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h40
  -- 11252
  rw [pc_step]
  refine r_orr32lsl hrun (c_11252 hP) (h := fun x41 h41 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h41
  -- 11256
  rw [pc_step]
  refine r_orr32lsl hrun (c_11256 hP) (h := fun x42 h42 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h42
  -- 11260
  rw [pc_step]
  refine r_stp32L hrun (c_11260 hP) hs (i := off + 36) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by rw [hL]; omega) (h := fun m1 hs1' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs1'
  obtain ⟨L1, eL1, hs1⟩ := sat_name hs1'
  clear hs1'
  have lL1 : L1.length = 512 := by rw [eL1]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, hL]; omega
  -- 11264
  rw [pc_step]
  refine r_and32m26 hrun (c_11264 hP) (h := fun x43 h43 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h43
  -- 11268
  rw [pc_step]
  refine r_adds32 hrun (c_11268 hP) (h := fun x44 q h44 hC => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h44
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hC
  -- 11272
  rw [pc_step]
  refine r_add64n hrun (c_11272 hP) (h := fun x45 h45 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h45
  -- 11276
  rw [pc_step]
  refine r_lsr32 hrun (c_11276 hP) (h := fun x46 h46 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h46
  -- 11280
  rw [pc_step]
  refine r_adc64 hrun (c_11280 hP) (h := fun x47 h47 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h47
  -- 11284
  rw [pc_step]
  refine r_stp32L hrun (c_11284 hP) hs1 (i := off + 44) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by rw [lL1]; omega) (h := fun m2 hs2' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs2'
  obtain ⟨L2, eL2, hs2⟩ := sat_name hs2'
  clear hs2'
  have lL2 : L2.length = 512 := by rw [eL2]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, lL1]; omega
  -- 11288
  rw [pc_step]
  refine r_orr32lsl hrun (c_11288 hP) (h := fun x48 h48 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h48
  -- 11292
  rw [pc_step]
  refine r_add64lsr hrun (c_11292 hP) (h := fun x49 h49 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h49
  -- 11296
  rw [pc_step]
  refine r_str32L hrun (c_11296 hP) hs2 (i := off + 52) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by rw [lL2]; omega) (h := fun m3 hs3' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs3'
  obtain ⟨L3, eL3, hs3⟩ := sat_name hs3'
  clear hs3'
  have lL3 : L3.length = 512 := by rw [eL3]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, lL2]; omega
  -- 11300
  rw [pc_step]
  refine r_orr32lsl hrun (c_11300 hP) (h := fun x50 h50 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h50
  -- 11304
  rw [pc_step]
  refine r_stp32L hrun (c_11304 hP) (rot12 hs3) (i := 0) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h19]; try rfl) (by omega) (h := fun m4 hs4' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs4'
  obtain ⟨M1, eM1, hs4''⟩ := sat_name hs4'
  have hs4 := rot12 hs4''
  clear hs4' hs4''
  have lM1 : M1.length = 16 := by rw [eM1]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, hmac]; try omega
  -- 11308
  rw [pc_step]
  refine r_lsr64 hrun (c_11308 hP) (h := fun x51 h51 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h51
  -- 11312
  rw [pc_step]
  refine r_add32lsl hrun (c_11312 hP) (h := fun x52 h52 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h52
  -- 11316
  rw [pc_step]
  refine r_add32lsl hrun (c_11316 hP) (h := fun x53 h53 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h53
  -- 11320
  rw [pc_step]
  refine r_stp32L hrun (c_11320 hP) (rot12 hs4) (i := 8) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h19]; try rfl) (by omega) (h := fun m5 hs5' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs5'
  obtain ⟨M2, eM2, hs5''⟩ := sat_name hs5'
  have hs5 := rot12 hs5''
  clear hs5' hs5''
  have lM2 : M2.length = 16 := by rw [eM2]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, lM1]; try omega
  -- 11324: ldp x20, x19, [sp, #16]
  rw [pc_step]
  refine r_ldp64sp hrun (c_11324 hP) hal (rot13 hs5) (i := 4160) (by bv_omega) (by omega) hT20 hT19 (h := ?_)
  -- 11328: ldp x29, x30, [sp], #32
  rw [pc_step]
  refine r_ldp64spPost hrun (c_11328 hP) hal (rot13 hs5) (i := 4144) (by bv_omega) (by omega) hT29 hT30 (h := ?_)
  -- 11332: ret
  rw [pc_step]
  refine r_ret hrun (c_11332 hP) (h := ?_)
  apply Run.done
  have esp : sp0 - 32#64 + 0x20#64 = sp0 := by bv_omega
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, esp]
  have hfin := fin_math H0.toNat H1.toNat H2.toNat H3.toNat H4.toNat K0.toNat K1.toNat K2.toNat K3.toNat
    x1.toNat x2.toNat x3.toNat x4.toNat x5.toNat x6.toNat x7.toNat x8.toNat x9.toNat x10.toNat x11.toNat x12.toNat x13.toNat x14.toNat x15.toNat x16.toNat x17.toNat x18.toNat x19.toNat x20.toNat x21.toNat x22.toNat x23.toNat x24.toNat x25.toNat x26.toNat x27.toNat x28.toNat x29.toNat x30.toNat x31.toNat x32.toNat x33.toNat x34.toNat x35.toNat x36.toNat x37.toNat x38.toNat x39.toNat x40.toNat x41.toNat x42.toNat x43.toNat x44.toNat x45.toNat x46.toNat x47.toNat x48.toNat x49.toNat x50.toNat x51.toNat x52.toNat x53.toNat q.c
    (by rw [hH0]; exact hb0) (by rw [hH1]; exact hb1) (by rw [hH2]; exact hb2) (by rw [hH3]; exact hb3)
    (by rw [hH4]; exact hb4) (by rw [hK0]; exact u32At_lt _ _) (by rw [hK1]; exact u32At_lt _ _) (by rw [hK2]; exact u32At_lt _ _) (by rw [hK3]; exact u32At_lt _ _)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 (by rw [h15]; rfl) h16 h17 h18 h19v h20v h21 (by rw [h22]; rfl) h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 hC h45 h46 h47 h48 h49 h50 h51 h52 h53
  obtain ⟨f0, f1, f2, f3⟩ := hfin
  have hN := tail_value L off hL hoff
  rw [← hH0, ← hH1, ← hH2, ← hH3, ← hH4, ← hK0, ← hK1, ← hK2, ← hK3] at hN
  have hM2 : M2 = numTo16LeBytes (limbVal (hLimb (L.drop off)) % p1305 +
      leBytesToNum (((L.drop off).drop 80).take 16)) := by
    rw [eM2, eM1, mac_splice mac hmac, hN]
    apply words_to_bytes <;> simp only [BitVec.toNat_setWidth]
    · exact f0
    · exact f1
    · exact f2
    · exact f3
  rw [hM2] at hs5
  refine hQ m5 _ q L3 lL3 hs5 ?_ ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  · intro k hk1 hk2
    repeat rw [upd_out _ _ _ hk1 hk2 (by decide)]

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem u32At_take' (L : List (BitVec 8)) (n off : Nat) (h : off + 4 ≤ n) :
    u32At (L.take n) off = u32At L off := by
  unfold u32At
  rw [List.drop_take, List.take_take, show min 4 (n - off) = 4 by omega]

theorem limbVal_hLimb_take (S : List (BitVec 8)) :
    limbVal (hLimb (S.take 56)) = limbVal (hLimb S) := by
  simp only [limbVal, hLimb]
  rw [u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega),
    u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega)]

theorem limbVal_rLimb_take (S : List (BitVec 8)) :
    limbVal (rLimb (S.take 56)) = limbVal (rLimb S) := by
  simp only [limbVal, rLimb]
  rw [u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega),
    u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega)]

theorem u32At_mid (A X Y : List (BitVec 8)) (k : Nat) (h : k + 4 ≤ X.length) :
    u32At (A ++ X ++ Y) (A.length + k) = u32At X k := by
  unfold u32At
  rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left, List.drop_append, List.take_append_of_le_length (by simp; omega)]

/-- The accumulator bounds of `fin_tail` from `StateOk` of the struct bytes `B` sitting at
`A.length` in `A ++ B ++ Y`. -/
theorem tail_bounds (A B Y : List (BitVec 8)) (off : Nat) (hA : A.length = off) (hok : StateOk B) :
    u32At (A ++ B ++ Y) (off + 36) < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧
    u32At (A ++ B ++ Y) (off + 40) < 2 ^ 26 ∧ u32At (A ++ B ++ Y) (off + 44) < 2 ^ 26 ∧
    u32At (A ++ B ++ Y) (off + 48) < 2 ^ 26 ∧ u32At (A ++ B ++ Y) (off + 52) < 2 ^ 26 := by
  obtain ⟨hl, -, -, -, -, -, -, h0, hi⟩ := hok
  subst hA
  rw [u32At_mid _ _ _ _ (by omega), u32At_mid _ _ _ _ (by omega), u32At_mid _ _ _ _ (by omega),
    u32At_mid _ _ _ _ (by omega), u32At_mid _ _ _ _ (by omega)]
  exact ⟨h0, hi 1 (by omega) (by omega), hi 2 (by omega) (by omega), hi 3 (by omega) (by omega),
    hi 4 (by omega) (by omega)⟩

/-- The 4176-byte frame (own 32 bytes at 4144) after the two pair stores of the prologue. -/
theorem frame_eq (T : List (BitVec 8)) (hT : T.length = 4176) (u1 u2 u3 u4 : BitVec 64) :
    (T.take 4144 ++ unpack64 u1 ++ unpack64 u2 ++ T.drop (4144 + 16)).take 4160 ++ unpack64 u3 ++
        unpack64 u4 ++ (T.take 4144 ++ unpack64 u1 ++ unpack64 u2 ++ T.drop (4144 + 16)).drop (4160 + 16) =
      T.take 4144 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4) := by
  have e1 : (T.take 4144 ++ unpack64 u1 ++ unpack64 u2 ++ T.drop (4144 + 16)).take 4160 =
      T.take 4144 ++ unpack64 u1 ++ unpack64 u2 := List.take_left' (by simp [hT])
  have e2 : (T.take 4144 ++ unpack64 u1 ++ unpack64 u2 ++ T.drop (4144 + 16)).drop (4160 + 16) = [] :=
    List.drop_of_length_le (by simp [hT])
  rw [e1, e2]
  simp only [List.append_assoc, List.append_nil]

theorem slots (T0 : List (BitVec 8)) (h : T0.length = 4144) (u1 u2 u3 u4 : BitVec 64) :
    (T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).length = 4176 ∧
    ((T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).drop 4144).take 8 = unpack64 u1 ∧
    ((T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).drop 4152).take 8 = unpack64 u2 ∧
    ((T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).drop 4160).take 8 = unpack64 u3 ∧
    ((T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).drop 4168).take 8 = unpack64 u4 := by
  refine ⟨by simp [h], ?_, ?_, ?_, ?_⟩ <;>
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, h] <;> rfl

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false
namespace AeadNoLeaksK7.Frozen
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

end AeadNoLeaksK7.Frozen
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- The placement `pl` and hook table `ex` are those of an environment with `EnvOk`. -/
def EnvAt (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) : Prop :=
  ∃ env : LibEnv, env.pl = pl ∧ EnvOk cpu env ex

/-- The frame `F` holds the lent data of `pl`. -/
def HasLent (pl : Placement) (F : SepProp) : Prop := ∃ G : SepProp, F = Lent pl ∗ G

theorem hasLent_sep {pl : Placement} {F : SepProp} (X : SepProp) (h : HasLent pl F) :
    HasLent pl (X ∗ F) := by
  obtain ⟨G, rfl⟩ := h
  exact ⟨X ∗ G, by rw [sepConj_left_comm]⟩

theorem blocks_name_lookup :
    lookup "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [crypto_poly1305_poly1305_cc]"
      bsslAeadText.symbols = some 10516 := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- **The call rule of the block routine.** A `bl` at `pc` to the block routine, with the
caller's remaining heap as frame `F` (holding the lent data): it suffices to continue from every
returned state. -/
theorem Run.callBlk {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex)
    (hms : EnvAt cpu pl ex)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (x : Bool × List (BitVec 8) × List (BitVec 8)) (F : SepProp) (hFL : HasLent pl F)
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.bl (pl.base + BitVec.ofNat 64 10516 - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hpre : m ⊨ blkSpec.pre x (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.trace = s0.trace → sf.pc = pc + 4#64 → sf.sp = sp →
      KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (sf.mem ⊨ blkSpec.post x (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Run cpu pl ex sf Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨env, rfl, hE⟩ := hms
  obtain ⟨G, rfl⟩ := hFL
  refine Run.mk hrun hf ?_
  rw [ex_bl, show pc + (env.pl.base + BitVec.ofNat 64 10516 - pc) = env.pl.base + BitVec.ofNat 64 10516 by
    bv_omega]
  intro hCL
  have hI := AeadNoLeaksBoringssl.internalOkAll_poly1305_blocks.2
  refine call_codeOkAll (spec := fun _ _ => polyBlocksSpec.keepsTrace) x hI hE (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fnAddr_of blocks_name_lookup).symm G hrun hal hCL
    (fun sf hs => Frozen.steps_cl hs _ hCL) ?_ ?_
  · exact Satisfies.of_eq hpre (by rw [sepConj_assoc]; rfl)
  · intro sf hret hpost
    have h2 : sf.mem ⊨ ⌜sf.trace = s0.trace⌝ ∗ (blkSpec.post x (mkS s0 (env.pl.base + BitVec.ofNat 64 10516)
          (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ (Lent env.pl ∗ G)) :=
      Satisfies.of_eq hpost (by simp only [Arm64.Spec.keepsTrace, sepConj_assoc]; rfl)
    rw [sat_pure_sep] at h2
    refine hcont sf hret.running h2.1 (by rw [hret.pc, upd_same]) hret.sp
      (fun k h1 h2 => by rw [hret.kept k h1 h2, upd_apply, if_neg]; intro e; subst e; simp at h2)
      hret.vkept h2.2 hret.code

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

set_option maxHeartbeats 4000000 in
/-- From offset 868 (`buf_used ≠ 0`): `add x1, x20, #0x38; mov x0, x20; bl poly1305_update`, the
call taken through `blocksSpecRw` on the 56 struct bytes `B` and the `j` buffered bytes `C`. -/
theorem fin_call {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex)
    (hms : EnvAt cpu pl ex)
    {s0 : State} {R : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {sp0 a o : BitVec 64} {off j : Nat} {A B C D mac T0 W : List (BitVec 8)} {F : SepProp}
    {Q : State → Prop}
    (hrun : s0.status = .Running) (hal : (sp0 - 32#64) &&& 0b1111#64 = 0#64)
    (hR20 : R 20#5 = a + BitVec.ofNat 64 off) (hx2 : (R 2#5).toNat = j)
    (hA : A.length = off) (hB : B.length = 56) (hC : C.length = j) (hT0 : T0.length = 4144)
    (hok : StateOk B)
    (hFL : HasLent pl F)
    (hs : m ⊨ (a ↦ₛ (A ++ B ++ (C ++ D))) ∗ (o ↦ₛ mac) ∗ ((sp0 - 4176#64) ↦ₛ (T0 ++ W)) ∗ F)
    (hK : ∀ (sf : State) (T0' B' : List (BitVec 8)), sf.status = .Running → sf.trace = s0.trace →
      VKept sf.vregs.regs v → KeptRegs sf R → T0'.length = 4144 →
      B'.length = 56 → StateOk B' →
      limbVal (hLimb B') % p1305 =
        accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) C % p1305 →
      (sf.mem ⊨ (a ↦ₛ (A ++ B' ++ (C ++ D))) ∗ (o ↦ₛ mac) ∗ ((sp0 - 4176#64) ↦ₛ (T0' ++ W)) ∗ F) →
      Run cpu pl ex (mkS sf (pl.base + BitVec.ofNat 64 11072) sf.regs.regs (sp0 - 32#64) sf.pstate sf.mem
        sf.vregs.regs) Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 11060) R (sp0 - 32#64) ps m v) Q := by
  -- 11060: add x1, x20, #0x38
  refine r_addImm64 hrun (c_11060 hP) (h := ?_)
  rw [pc_step]
  -- 11064: mov x0, x20
  refine r_mov64 hrun (c_11064 hP) (h := ?_)
  rw [pc_step]
  -- 11068: bl
  set R2 := upd (upd R 1#5 (R 20#5 + BitVec.ofNat 64 (0x038#12 : BitVec 12).toNat)) 0#5
    (upd R 1#5 (R 20#5 + BitVec.ofNat 64 (0x038#12 : BitVec 12).toNat) 20#5) with hR2
  -- the heap, split for the callee
  have hsplit : (a ↦ₛ (A ++ B ++ (C ++ D))) = (a ↦ₛ A) ∗ ((a + BitVec.ofNat 64 off) ↦ₛ B) ∗
      ((a + BitVec.ofNat 64 (off + 56)) ↦ₛ C) ∗ ((a + BitVec.ofNat 64 (off + 56 + j)) ↦ₛ D) := by
    rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
    simp only [List.length_append, hA, hB, hC, addr_add, sepConj_assoc]
  have hTs : ((sp0 - 4176#64) ↦ₛ (T0 ++ W)) =
      ((sp0 - 4176#64) ↦ₛ T0) ∗ ((sp0 - 4176#64 + BitVec.ofNat 64 4144) ↦ₛ W) := by
    rw [pointsToBytes_append, hT0]
  rw [hsplit, hTs] at hs
  set Fc := (a ↦ₛ A) ∗ ((a + BitVec.ofNat 64 (off + 56 + j)) ↦ₛ D) ∗ (o ↦ₛ mac) ∗
    ((sp0 - 4176#64 + BitVec.ofNat 64 4144) ↦ₛ W) ∗ F with hFc
  have h1 : m ⊨ ((sp0 - 4176#64) ↦ₛ T0) ∗ ((a + BitVec.ofNat 64 off) ↦ₛ B) ∗
      ((a + BitVec.ofNat 64 (off + 56)) ↦ₛ C) ∗ Fc := by
    rw [hFc]; exact Satisfies.of_eq hs
  have h2 := sat_sep_mono h1 (bytes_entails_memRegion _ _)
  rw [hT0] at h2
  set S1 := mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd R2 30#5 (pl.base + BitVec.ofNat 64 11068 + 4#64))
    (sp0 - 32#64) ps m v with hS1
  have e0 : S1.readReg64 Reg.x0 = a + BitVec.ofNat 64 off := by
    simp [hS1, hR2, Reg.x0, upd_apply, hR20]
  have e1 : S1.readReg64 Reg.x1 = a + BitVec.ofNat 64 (off + 56) := by
    simp only [hS1, hR2, Reg.x1, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, hR20]
    rw [← addr_add]; rfl
  have e2 : (S1.readReg64 Reg.x2).toNat = C.length := by
    simp only [hS1, hR2, Reg.x2, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, hx2, hC]
  have esf : stackFrame S1 4144 = memRegion (sp0 - 4176#64) 4144 := by
    show memRegion (sp0 - 32#64 - BitVec.ofNat 64 4144) 4144 = _
    rw [show sp0 - 32#64 - BitVec.ofNat 64 4144 = sp0 - 4176#64 by bv_omega]
  refine Run.callBlk hP hL hms (false, B, C) Fc (by rw [hFc]; repeat (first | exact hFL | apply hasLent_sep)) hrun (c_11068 hP) hal ?_ ?_
  · show m ⊨ (⌜StateOk B ∧ (S1.readReg64 Reg.x2).toNat = C.length⌝ ∗
      (S1.readReg64 Reg.x0 ↦ₛ B) ∗ (S1.readReg64 Reg.x1 ↦ₛ C) ∗ stackFrame S1 4144) ∗ Fc
    rw [e0, e1, esf, sepConj_assoc, sat_pure_sep]
    exact ⟨⟨hok, e2⟩, Satisfies.of_eq h2⟩
  · intro sf hrunf htrf hpcf hspf hkept hvf hpost
    change sf.mem ⊨ ((∃∗ st' : List (BitVec 8), (S1.readReg64 Reg.x0 ↦ₛ st') ∗
          ⌜StateOk st' ∧ st'.take 36 = B.take 36 ∧
            limbVal (hLimb st') % p1305 =
              accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) C % p1305⌝) ∗
        (S1.readReg64 Reg.x1 ↦ₛ C) ∗ stackFrame sf 4144) ∗ Fc at hpost
    rw [e0, e1, sepConj_assoc, sepExists_sepConj, sat_sepExists] at hpost
    obtain ⟨B', hpost⟩ := hpost
    have hp1 := Satisfies.of_eq hpost (Q := ⌜StateOk B' ∧ B'.take 36 = B.take 36 ∧
            limbVal (hLimb B') % p1305 =
              accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) C % p1305⌝ ∗
      (stackFrame sf 4144 ∗ ((a + BitVec.ofNat 64 off) ↦ₛ B') ∗
        ((a + BitVec.ofNat 64 (off + 56)) ↦ₛ C) ∗ Fc))
    rw [sat_pure_sep] at hp1
    obtain ⟨⟨hok', -, hacc'⟩, hp2⟩ := hp1
    have esf' : stackFrame sf 4144 = memRegion (sp0 - 4176#64) 4144 := by
      show memRegion (sf.sp - BitVec.ofNat 64 4144) 4144 = _
      rw [hspf, show sp0 - 32#64 - BitVec.ofNat 64 4144 = sp0 - 4176#64 by bv_omega]
    rw [esf'] at hp2
    have hp3 := sat_sep_mono hp2 (memRegion_entails_bytes _ 4144 (by norm_num))
    rw [sepExists_sepConj, sat_sepExists] at hp3
    obtain ⟨T0', hp3⟩ := hp3
    rw [sepConj_assoc, sat_pure_sep] at hp3
    obtain ⟨hT0', hp3⟩ := hp3
    have hB' : B'.length = 56 := hok'.1
    have hrb : mkS sf (pl.base + BitVec.ofNat 64 11072) sf.regs.regs (sp0 - 32#64) sf.pstate sf.mem
        sf.vregs.regs = sf := by
      rw [show pl.base + BitVec.ofNat 64 11072 = sf.pc by rw [hpcf, pc_add], ← hspf]; rfl
    refine Run.congr hrb (hK sf T0' B' hrunf htrf hvf ?_ hT0' hB' hok' hacc' ?_)
    · intro k hk1 hk2
      rw [hkept k hk1 hk2, hR2, upd_ne, upd_ne]
      · intro e; subst e; simp at hk1
      · intro e; subst e; simp at hk1
    · have hsplit' : (a ↦ₛ (A ++ B' ++ (C ++ D))) = (a ↦ₛ A) ∗ ((a + BitVec.ofNat 64 off) ↦ₛ B') ∗
          ((a + BitVec.ofNat 64 (off + 56)) ↦ₛ C) ∗ ((a + BitVec.ofNat 64 (off + 56 + j)) ↦ₛ D) := by
        rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
        simp only [List.length_append, hA, hB', hC, addr_add, sepConj_assoc]
      have hTs' : ((sp0 - 4176#64) ↦ₛ (T0' ++ W)) =
          ((sp0 - 4176#64) ↦ₛ T0') ∗ ((sp0 - 4176#64 + BitVec.ofNat 64 4144) ↦ₛ W) := by
        rw [pointsToBytes_append, hT0']
      rw [hsplit', hTs']
      rw [hFc] at hp3
      exact Satisfies.of_eq hp3

end AeadNoLeaksK7.Fin
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Fin

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK7.Port
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

set_option maxHeartbeats 8000000 in
/-- `CRYPTO_poly1305_finish` from its entry (text offset 832) to `ret`, on the abstract state. -/
theorem fin_run {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex)
    (hms : EnvAt cpu pl ex)
    {s0 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {sp0 a o : BitVec 64} {st key msg mac T : List (BitVec 8)} {F : SepProp} {Q : State → Prop}
    (hrun : s0.status = .Running) (hal : sp0 &&& 0b1111#64 = 0#64)
    (hr0 : r 0#5 = a) (hr1 : r 1#5 = o)
    (hst : st.length = 512) (hkey : key.length = 32) (hmac : mac.length = 16) (hT : T.length = 4176)
    (hrep : AeadNoLeaksK7.Rep a st key msg)
    (hFL : HasLent pl F)
    (hs : m ⊨ (a ↦ₛ st) ∗ (o ↦ₛ mac) ∗ ((sp0 - 4176#64) ↦ₛ T) ∗ F)
    (hQ : ∀ (s1 : State) (v' : BitVec 5 → BitVec 128) (m' : Memory) (r' : BitVec 5 → BitVec 64)
      (ps' : PState) (L' T' : List (BitVec 8)), s1.status = .Running → s1.trace = s0.trace →
      VKept v' v → L'.length = 512 → T'.length = 4176 →
      (m' ⊨ (a ↦ₛ L') ∗ (o ↦ₛ poly1305Mac msg key) ∗ ((sp0 - 4176#64) ↦ₛ T') ∗ F) →
      r' 19#5 = r 19#5 → r' 20#5 = r 20#5 → r' 29#5 = r 29#5 →
      (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r' k = r k) →
      Q (mkS s1 (r 30#5) r' sp0 ps' m' v')) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 11024) r sp0 ps m v) Q := by
  obtain ⟨-, -, hok, hrv, hbu, hbuf, hkf, hacc⟩ := hrep
  generalize hoffdef : (64 - a.toNat % 64) % 64 = off at hok hrv hbu hbuf hkf hacc
  have hoff : off < 64 := by omega
  generalize hSdef : st.drop off = S at hok hrv hbu hbuf hkf hacc
  have hSl : S.length = 512 - off := by rw [← hSdef]; simp [hst]
  have hal32 : (sp0 - 32#64) &&& 0b1111#64 = 0#64 := by
    have e : ∀ y : BitVec 64, (y &&& 0b1111#64).toNat = y.toNat % 16 := by
      intro y
      rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hal
    rw [e] at this ⊢
    simp [BitVec.toNat_sub] at this ⊢
    omega
  -- 11024: stp x29, x30, [sp, #-32]!
  refine r_stp64spPre hrun (c_11024 hP) hal (rot13 hs) (i := 4144) (by bv_omega) (by omega)
    (h := fun m1 hs1 => ?_)
  rw [show sp0 + 0xffffffffffffffe0#64 = sp0 - 32#64 by bv_omega, pc_step]
  -- 11028: neg w8, w0
  refine r_neg32 hrun (c_11028 hP) (h := fun x8 h8 => ?_)
  rw [hr0] at h8
  rw [pc_step]
  -- 11032: stp x20, x19, [sp, #16]
  refine r_stp64sp hrun (c_11032 hP) hal32 hs1 (i := 4160) (by bv_omega) (by simp [hT])
    (h := fun m2 hs2 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs2
  rw [frame_eq T hT] at hs2
  rw [pc_step]
  -- 11036: mov x19, x1
  refine r_mov64 hrun (c_11036 hP) (h := ?_)
  rw [pc_step]
  -- 11040: and x8, x8, #0x3f
  refine r_and64_3f hrun (c_11040 hP) (h := fun x8' h8' => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h8'
  have hx8 : x8' = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [h8', h8, BitVec.toNat_ofNat]
    omega
  rw [pc_step]
  -- 11044: mov x29, sp
  refine r_movSp hrun (c_11044 hP) (h := ?_)
  rw [pc_step]
  -- 11048: add x20, x0, x8
  refine r_add64 hrun (c_11048 hP) (h := ?_)
  rw [pc_step]
  -- 11052: ldr x2, [x20, #0x48]
  refine r_ldr64L hrun (c_11052 hP) (rot12 hs2) (A := a) (L := st) (i := off + 72)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hx8]; exact addr_add _ _ _)
    (by omega) (h := fun x2 h2 => ?_)
  have hdd : (st.drop off).drop 72 = st.drop (off + 72) := by
    rw [List.drop_drop]; try (congr 1; omega)
  rw [← hdd, hSdef, hbu] at h2
  rw [pc_step]
  -- the facts `fin_tail` and `fin_call` need about the registers
  have hT2 := slots (T.take 4144) (by simp [hT]) (r 29#5) (r 30#5) (r 20#5) (r 19#5)
  obtain ⟨hT2l, hT29, hT30, hT20, hT19⟩ := hT2
  have hA : (st.take off).length = off := by simp [hst]; omega
  have hB : (S.take 56).length = 56 := by simp [hSl]; omega
  have hsplit : st = st.take off ++ S.take 56 ++ S.drop 56 := by
    rw [List.append_assoc, List.take_append_drop, ← hSdef, List.take_append_drop]
  have hkey' : ((S.drop 56).drop 24).take 16 = key.drop 16 := by
    rw [List.drop_drop]; exact hkf
  have hRv : limbVal (rLimb (S.take 56)) = clamp (leBytesToNum (key.take 16)) := by
    rw [limbVal_rLimb_take]; exact hrv
  -- 11056: cbz x2, 880
  by_cases hz : msg.length % 16 = 0
  · refine r_cbz_t hrun (c_11056 hP) (hz := ?_) (h := ?_)
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [h2, hz]; rfl
    rw [pc_add]
    have hk : msg.length / 16 * 16 = msg.length := by omega
    rw [hk, List.take_of_length_le (le_refl _)] at hacc
    have hacc' : limbVal (hLimb (S.take 56)) % p1305 =
        accumulate (clamp (leBytesToNum (key.take 16))) 0 msg % p1305 := by
      rw [limbVal_hLimb_take]; exact hacc
    have hb := tail_bounds (st.take off) (S.take 56) (S.drop 56) off hA hok
    rw [← hsplit] at hb
    obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
    refine fin_tail hP hrun hst hoff hmac hT2l
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hx8])
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr1]) hal32 (rot13' hs2)
      hT29 hT30 hT20 hT19 hb0 hb1 hb2 hb3 hb4 ?_
    intro m' r' ps' L' hL' hm' h19 h20 h29 h30 hk'
    rw [hsplit, mac_eq hA hB hacc' hkey' hkey] at hm'
    refine hQ s0 v m' r' ps' L' _ hrun rfl (VKept.refl v) hL' hT2l hm' h19 h20 h29 ?_
    intro k hk1 hk2
    rw [hk' k hk1 hk2]
    repeat rw [upd_out _ _ _ hk1 hk2 (by decide)]
  · refine r_cbz_f hrun (c_11056 hP) (hz := ?_) (h := ?_)
    · intro e
      have := congrArg BitVec.toNat e
      simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h2] at this
      exact hz this
    rw [pc_step]
    set j := msg.length % 16 with hj
    have hC : ((S.drop 56).take j).length = j := by simp [hSl]; omega
    have hst' : st = st.take off ++ S.take 56 ++ ((S.drop 56).take j ++ (S.drop 56).drop j) := by
      rw [List.take_append_drop]; exact hsplit
    rw [hst'] at hs2
    refine fin_call hP hL hms (hFL := by repeat (first | exact hFL | apply hasLent_sep)) (A := st.take off) (B := S.take 56) (C := (S.drop 56).take j)
      (D := (S.drop 56).drop j) (T0 := T.take 4144) hrun hal32
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hx8])
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h2])
      hA hB hC (by simp [hT]) hok (rot13' hs2) ?_
    intro sf T0' B' hrunf htrf hvf hkept hT0' hB' hok' hacc' hm
    have hT3 := slots T0' hT0' (r 29#5) (r 30#5) (r 20#5) (r 19#5)
    obtain ⟨hT3l, hT29', hT30', hT20', hT19'⟩ := hT3
    have hL3 : (st.take off ++ B' ++ ((S.drop 56).take j ++ (S.drop 56).drop j)).length = 512 := by
      simp only [List.length_append, hA, hB', List.take_append_drop]; simp [hSl]; omega
    have hb := tail_bounds (st.take off) B' ((S.drop 56).take j ++ (S.drop 56).drop j) off hA hok'
    obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
    -- the accumulator after the call
    have hacc2 : limbVal (hLimb B') % p1305 =
        accumulate (clamp (leBytesToNum (key.take 16))) 0 msg % p1305 := by
      rw [hacc', hRv, limbVal_hLimb_take,
        Port.accumulate_mod _ _ _ _ hacc, hbuf,
        ← accumulate_append _ (msg.length / 16) 0 _ _ (by simp; omega), List.take_append_drop]
    refine fin_tail hP (s1 := sf) (r := sf.regs.regs) hrunf hL3 hoff hmac hT3l
      (by rw [hkept 20#5 (by decide) (by decide)]
          simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hx8])
      (by rw [hkept 19#5 (by decide) (by decide)]
          simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr1])
      hal32 hm hT29' hT30' hT20' hT19' hb0 hb1 hb2 hb3 hb4 ?_
    intro m' r' ps' L' hL' hm' h19 h20 h29 h30 hk'
    rw [List.take_append_drop, mac_eq hA hB' hacc2 hkey' hkey] at hm'
    refine hQ sf sf.vregs.regs m' r' ps' L' _ hrunf htrf hvf hL' hT3l hm' h19 h20 h29 ?_
    intro k hk1 hk2
    rw [hk' k hk1 hk2, hkept k (by omega) (by omega)]
    repeat rw [upd_out _ _ _ hk1 hk2 (by decide)]

theorem fr_finish : fr "CRYPTO_poly1305_finish" = 4176 := rfl

set_option maxHeartbeats 4000000 in
/-- The judgment from `fin_run`. -/
theorem finish_ok_aux : internalOkAll "CRYPTO_poly1305_finish"
    (fun _ _ => (polyFinishSpec (fr "CRYPTO_poly1305_finish") AeadNoLeaksK7.Rep).keepsTrace) := by
  refine internalOkAll_of_run 11024 (by decide +kernel) (by decide +kernel)
    fun cpu env ex x R s0 he => ?_
  obtain ⟨hE, hpc, hrun, hpre, hal, -⟩ := he
  obtain ⟨st, key, msg, mac⟩ := x
  have hP := placeable hE
  simp only [polyFinishSpec, fr_finish] at hpre ⊢
  change s0.mem ⊨ _ at hpre
  simp only [Arm64.Spec.keepsTrace] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hlen, hrep, hmac⟩, hpre⟩ := hpre
  have hkey : key.length = 32 := hrep.2.1
  have h1 := Satisfies.of_eq hpre (Q := stackFrame s0 4176 ∗
    (s0.readReg64 Reg.x0 ↦ₛ st) ∗ (s0.readReg64 Reg.x1 ↦ₛ mac) ∗ (Lent env.pl ∗ R))
  have h2 := sat_sep_mono h1 (memRegion_entails_bytes _ 4176 (by norm_num))
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨T, h2⟩ := h2
  rw [sepConj_assoc, sat_pure_sep] at h2
  obtain ⟨hT, h2⟩ := h2
  refine Run.congr (s' := mkS s0 (env.pl.base + BitVec.ofNat 64 11024) s0.regs.regs s0.sp s0.pstate
    s0.mem s0.vregs.regs) (by rw [← hpc]; rfl) ?_
  refine fin_run hP (linkOk hE) ⟨env, rfl, hE⟩ (hFL := ⟨R, rfl⟩) (a := s0.readReg64 Reg.x0)
    (o := s0.readReg64 Reg.x1) (F := Lent env.pl ∗ R) hrun hal
    (by simp [readGpr_unfold, Reg.x0]) (by simp [readGpr_unfold, Reg.x1]) hlen hkey hmac hT hrep
    (Satisfies.of_eq h2) ?_
  intro s1 v' m' r' ps' L' T' hrun1 htr1 hv hL' hT' hm h19 h20 h29 hk
  refine done_of_mkS hrun1 rfl rfl ?_ hv ?_
  · intro k hk1 hk2
    by_cases e19 : k = 19#5
    · subst e19; exact h19
    by_cases e20 : k = 20#5
    · subst e20; exact h20
    by_cases e29 : k = 29#5
    · subst e29; exact h29
    refine hk k ?_ ?_
    · have : k.toNat ≠ 19 := fun h => e19 (BitVec.eq_of_toNat_eq h)
      have : k.toNat ≠ 20 := fun h => e20 (BitVec.eq_of_toNat_eq h)
      omega
    · have : k.toNat ≠ 29 := fun h => e29 (BitVec.eq_of_toNat_eq h)
      omega
  · refine keeps_post htr1 ?_
    show m' ⊨ ((∃∗ st' : List (BitVec 8), ⌜st'.length = 512⌝ ∗ (s0.readReg64 Reg.x0 ↦ₛ st')) ∗
        (s0.readReg64 Reg.x1 ↦ₛ poly1305Mac msg key) ∗ memRegion (s0.sp - BitVec.ofNat 64 4176) 4176) ∗ Lent env.pl ∗ R
    rw [sepConj_assoc, sepExists_sepConj, sat_sepExists]
    refine ⟨L', ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨hL', ?_⟩
    have h1 := Satisfies.of_eq hm (Q := ((s0.sp - 4176#64) ↦ₛ T') ∗ (s0.readReg64 Reg.x0 ↦ₛ L') ∗
      (s0.readReg64 Reg.x1 ↦ₛ poly1305Mac msg key) ∗ (Lent env.pl ∗ R))
    have h2 := sat_sep_mono h1 (bytes_entails_memRegion _ _)
    rw [hT'] at h2
    exact Satisfies.of_eq h2

end AeadNoLeaksK7.Fin

namespace AeadNoLeaksK7

open ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- **`CRYPTO_poly1305_finish` meets its contract under `Rep`** (the block routine through `Run.callBlk`). -/
theorem finish_ok :
    internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => (polyFinishSpec (fr "CRYPTO_poly1305_finish") AeadNoLeaksK7.Rep).keepsTrace) :=
  Fin.finish_ok_aux

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem finish_pub :
    internalOkAll "CRYPTO_poly1305_finish"
      (fun _ _ => (polyFinishSpec (fr "CRYPTO_poly1305_finish") bsslPolyRep).keepsTrace) :=
  finish_ok

end AeadNoLeaksK7
end

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (polyFinishSpec bsslPolyRep)

theorem solution :
    internalOkAll "CRYPTO_poly1305_finish"
      (fun _ _ => (polyFinishSpec (fr "CRYPTO_poly1305_finish") bsslPolyRep).keepsTrace) :=
  AeadNoLeaksK7.finish_pub
