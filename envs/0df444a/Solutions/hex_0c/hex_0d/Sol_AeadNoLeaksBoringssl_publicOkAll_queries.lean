-- Prove2me | solution 1 for AeadNoLeaksBoringssl.publicOkAll_queries
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-09T16:32:47.304559+00:00
-- url     : https://prove2.me/submissions/4b68ca47-b4e6-432d-a010-e400ce06682d

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr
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

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Flags of `cmp` -/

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

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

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

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AeadNoLeaksFw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
set_option autoImplicit false
namespace AeadNoLeaksQu.Frozen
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

end AeadNoLeaksQu.Frozen
end

section
/-! Shared pieces of the `aead.h` queries and life-cycle proofs. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksQu

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw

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

@[simp] theorem mkS_trace' (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) : (mkS s0 pc r sp ps m v).trace = s0.trace := rfl

/-! ## `ERR_put_error` -/

/-- A call of `ERR_put_error` (at `0x14bc`): the library's blocks grow as by a lookup of the error state
(`libAfter`, `.create`), or, when there is no room, the process may end for lack of memory. -/
theorem call_put {env : LibEnv} (hE : EnvOk cpu env ex) (o : TlBlocks)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (hm : m ⊨ libState repC env o (Libc.AllocLog.allocLog sb.trace) ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ libAfter repC env .create o [] [] sb sf ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : NoRoom env sb o.missing → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x14bc) r sp ps m v) Q := by
  have hok := AeadNoLeaksBoringssl.internalOkAll_ERR_put_error.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "ERR_put_error" = A env.pl 0x14bc := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hok : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x14bc)
      (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) := by
    rw [← hfn]; exact hok
  have hfr : fr "ERR_put_error" = 4256 := rfl
  refine call_entry_gen (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) o hok
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => AeadNoLeaksQu.Frozen.steps_cl h _ hC) ?_ ?_ ?_
  · refine Satisfies.of_eq hm ?_
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
    rfl
  · intro sf hret hpost
    refine hcont sf hret (Satisfies.of_eq hpost ?_)
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
    rfl
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · have ho' : sf.mem ⊨ ⌜NoRoom env (mkS sb (A env.pl 0x14bc) r sp ps m v) o.missing⌝ ∗ (SepProp.emp ∗ F) := ho
      rw [sat_pure_sep, emp_sepConj] at ho'
      exact hoom ho'.1 sf hs ho'.2

end AeadNoLeaksQu

namespace AeadNoLeaksQu

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw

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

theorem ex_adds_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp (AddWithCarry64 (r n) (r k) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

end exec

theorem ex_mov_wzr {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

theorem adds_carry (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  simp only [AddWithCarry64, Bool.false_eq_true, if_false, BitVec.msb_eq_decide,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  congr 1
  apply propext
  omega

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

end AeadNoLeaksQu

namespace AeadNoLeaksQu

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw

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

end AeadNoLeaksQu

namespace AeadNoLeaksQu

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw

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

end AeadNoLeaksQu

namespace AeadNoLeaksQu

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw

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

end AeadNoLeaksQu
end

section
/-! `include/openssl/aead.h`, the queries. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksQu

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw

/-- Writing a caller-saved register keeps the callee-saved ones. -/
theorem keep {r r0 : BitVec 5 → BitVec 64} (i : BitVec 5) (x : BitVec 64)
    (h : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = r0 k)
    (hi : i.toNat < 19 ∨ 30 ≤ i.toNat := by decide) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → upd r i x k = r0 k := by
  intro k h1 h2
  have : k ≠ i := by rintro rfl; omega
  rw [upd_ne r x this]; exact h k h1 h2

/-! ## The getters -/

theorem sl_get_chacha : Slice 0x0 [0x90000000#32, 0x91000000#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel
theorem sl_get_xchacha : Slice 0xc [0x90000000#32, 0x91000000#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem getter (k : Kind) (name sym : String) (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hexp : name ∈ bsslAeadLib.exports) (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (S : Slice off [0x90000000#32, 0x91000000#32, 0xd65f03c0#32])
    (h1 : (bsslAeadText.relocAt? off).isSome = true)
    (h2 : (bsslAeadText.relocAt? (off + 4)).isSome = true)
    (hg : bsslAeadText.relaxableAt off = true)
    (hre : ∀ r, bsslAeadText.relocAt? off = some r → r.sym = sym ∧ r.addend = 0)
    (hx : lookup sym bsslAeadText.symbols = none)
    (htab : ∀ pl : Placement, k.table pl = pl.ρ sym)
    (hoff : off % 4 = 0 ∧ off + 12 ≤ 28888) (hr3 : bsslAeadText.relocAt? (off + 8) = none) :
    publicOkAll name (getAeadSpec k) := by
  refine publicOkAll_of off hexp hsym hmem (codeOkAll_of fun cpu env ex x R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, _, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  obtain ⟨r1, e1⟩ := reloc_some h1
  obtain ⟨r2, e2⟩ := reloc_some h2
  have a1 : bsslAeadText.wordAt off = 0x90000000#32 := by
    simpa using wordAt_of_slice S 0 (by simp)
  have a2 : bsslAeadText.wordAt (off + 4) = 0x91000000#32 := by
    simpa using wordAt_of_slice S 1 (by simp)
  refine adrp_add (n := 0#5) hP e1 e2 hg a1 a2 (by decide) hrun hCL ?_
  rw [target_extern (hre r1 e1).1 (hre r1 e1).2 hx, ← htab]
  refine go hP hrun hCL S 2 _ (by decide) ex_ret ?_ (by omega) hr3
  refine Reach.done (done_of_mkS hrun ?_ rfl (keep 0#5 _ (fun _ _ _ => rfl)) (fun _ _ _ => rfl) ?_)
  · rfl
  · refine Satisfies.of_eq (P := ⌜k.table env.pl = k.table env.pl ∧ s0.trace = s0.trace⌝ ∗ (Lent env.pl ∗ R)) ?_ ?_
    · rw [sat_pure_sep]
      simp only [getAeadSpec] at hpre
      rw [emp_sepConj] at hpre
      exact ⟨⟨rfl, rfl⟩, hpre⟩
    · simp only [getAeadSpec, mkS_trace', and_self, mkS_readGpr, Reg.x0, upd_same, if_neg (show (0#5 : BitVec 5) ≠ 31#5 by decide)]

theorem get_chacha : publicOkAll "EVP_aead_chacha20_poly1305" (getAeadSpec .chacha) :=
  getter .chacha _ chachaTableSym 0x0 (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel) sl_get_chacha
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro r h
      have : (bsslAeadText.relocAt? 0x0).map (fun r => (r.sym, r.addend)) = some (chachaTableSym, 0) := by
        decide +kernel
      rw [h] at this; simpa using this)
    (by unfold bsslAeadText chachaTableSym; decide +kernel) (fun _ => rfl) (by omega) (by decide +kernel)

theorem get_xchacha : publicOkAll "EVP_aead_xchacha20_poly1305" (getAeadSpec .xchacha) :=
  getter .xchacha _ xchachaTableSym 0xc (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel) sl_get_xchacha
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by
      intro r h
      have : (bsslAeadText.relocAt? 0xc).map (fun r => (r.sym, r.addend)) = some (xchachaTableSym, 0) := by
        decide +kernel
      rw [h] at this; simpa using this)
    (by unfold bsslAeadText xchachaTableSym; decide +kernel) (fun _ => rfl) (by omega) (by decide +kernel)

/-! ## The length queries -/

theorem query (k : Kind) (name : String) (off j : Nat) (w : BitVec 32)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hexp : name ∈ bsslAeadLib.exports) (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (S : Slice off [w, 0xd65f03c0#32])
    (hd : decode w = some (.ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 0#5) (BitVec.ofNat 64 j))))
    (hoff : off % 4 = 0 ∧ off + 8 ≤ 28888) (hr1 : bsslAeadText.relocAt? off = none)
    (hr2 : bsslAeadText.relocAt? (off + 4) = none) (hj : j < 72)
    :
    publicOkAll name (aeadQuerySpec k) := by
  refine publicOkAll_of off hexp hsym hmem (codeOkAll_of fun cpu env ex x R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, _, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  simp only [aeadQuerySpec] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨h0, hm⟩ := hpre
  change s0.regs.regs 0#5 = k.table env.pl at h0
  have hT := table_readable (R := R) k hm
  have hlen := (tableFacts k env.pl).len
  have hcr : s0.mem.canRead (s0.regs.regs 0#5 + BitVec.ofNat 64 j) 1 = true := by
    rw [h0]; exact canRead_at hT j 1 (by omega)
  refine go hP hrun hCL S 0 _ (by simpa using hd)
    (ex_ldrb_off 0#5 0#5 (by decide) (by decide) _ hcr) ?_ (by omega) hr1
  rw [A4]
  refine go hP hrun hCL S 1 _ (by rfl) ex_ret ?_ (by omega) hr2
  refine Reach.done (done_of_mkS hrun ?_ rfl (keep 0#5 _ (fun _ _ _ => rfl)) (fun _ _ _ => rfl) ?_)
  · rfl
  · refine Satisfies.of_eq (P := ⌜s0.trace = s0.trace⌝ ∗ (Lent env.pl ∗ R)) ?_ ?_
    · rw [sat_pure_sep]; exact ⟨rfl, hm⟩
    · simp only [aeadQuerySpec, mkS_trace', mkS_readGpr, Reg.x0, upd_same,
        if_neg (show (0#5 : BitVec 5) ≠ 31#5 by decide)]


theorem q_key (k : Kind) : publicOkAll "EVP_AEAD_key_length" (aeadQuerySpec k) :=
  query k _ 0x16cc 0 0x39400000#32 (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (by unfold Slice; decide +kernel) (by decide) (by omega) (by decide +kernel) (by decide +kernel)
    (by omega)

theorem q_nonce (k : Kind) : publicOkAll "EVP_AEAD_nonce_length" (aeadQuerySpec k) :=
  query k _ 0x16d4 1 0x39400400#32 (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (by unfold Slice; decide +kernel) (by decide) (by omega) (by decide +kernel) (by decide +kernel)
    (by omega)

theorem q_overhead (k : Kind) : publicOkAll "EVP_AEAD_max_overhead" (aeadQuerySpec k) :=
  query k _ 0x16dc 2 0x39400800#32 (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (by unfold Slice; decide +kernel) (by decide) (by omega) (by decide +kernel) (by decide +kernel)
    (by omega)

theorem q_tag (k : Kind) : publicOkAll "EVP_AEAD_max_tag_len" (aeadQuerySpec k) :=
  query k _ 0x16e4 3 0x39400c00#32 (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (by unfold Slice; decide +kernel) (by decide) (by omega) (by decide +kernel) (by decide +kernel)
    (by omega)

/-! ## `EVP_AEAD_CTX_aead` -/

theorem ctx_aead : publicOkAll "EVP_AEAD_CTX_aead" ctxAeadSpec := by
  refine publicOkAll_of 0x250c (by unfold bsslAeadLib; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (codeOkAll_of fun cpu env ex x R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, _, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  obtain ⟨c, ro⟩ := x
  simp only [ctxAeadSpec] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hlen, hm⟩ := hpre
  change c.length = 576 at hlen
  have hR : Readable s0.mem (s0.regs.regs 0#5) c := readable_of_bytesIn hm
  have S : Slice 0x250c [0xf9400000#32, 0xd65f03c0#32] := by unfold Slice; decide +kernel
  have z : s0.regs.regs 0#5 + BitVec.ofNat 64 0 = s0.regs.regs 0#5 := BitVec.add_zero _
  have hcr : s0.mem.canRead (s0.regs.regs 0#5 + 0#64) 8 = true := canRead_at hR 0 8 (by omega)
  refine go hP hrun hCL S 0 _ (by decide) (ex_ldr64_gpr 0#5 0#5 (by decide) (by decide) 0#64 hcr) ?_
  rw [A4]
  refine go hP hrun hCL S 1 _ (by decide) ex_ret ?_
  refine Reach.done (done_of_mkS hrun ?_ rfl (keep 0#5 _ (fun _ _ _ => rfl)) (fun _ _ _ => rfl) ?_)
  · rfl
  · skip
    refine Satisfies.of_eq (P := ⌜s0.trace = s0.trace⌝ ∗
      (bytesIn ro (s0.regs.regs 0#5) c ∗ (Lent env.pl ∗ R))) ?_ ?_
    · rw [sat_pure_sep]; exact ⟨rfl, hm⟩
    · simp only [ctxAeadSpec, mkS_trace', mkS_readGpr, Reg.x0, upd_same, sepConj_assoc,
        if_neg (show (0#5 : BitVec 5) ≠ 31#5 by decide)]
      rfl


end AeadNoLeaksQu
end

section
set_option autoImplicit false
namespace AeadNoLeaksEf.Frozen
open Arm64


/-! ## The other extension groups write no memory -/


/-! ## One v2 step keeps the code loaded -/

end AeadNoLeaksEf.Frozen
end

section
/-! # Rules shared by the error and allocation layer proofs: 32-bit memory, `ldst32` and
non-adjacent GOT relocations, a few instructions, and calls to functions that may end the process
for lack of memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksEf

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl

variable {cpu : V2.Cpu}

/-! ## 32-bit points-to -/

def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

/-! ## Regions -/

/-! ## `ldr w` / `str w` against `:lo12:` -/

section reloc
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}

end reloc

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Calls to hooks that may end the process for lack of memory -/

end AeadNoLeaksEf
end

section
section
/-! # Log arithmetic and block facts for `OPENSSL_malloc` and `OPENSSL_free`

The trace round trip of one allocator event, the net-log relation for the three shapes of call
(nothing, one free, one malloc), and the facts that the library's blocks are distinct from each other
and from a block owned beside them. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksEf

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

/-! ## Sizes of block lists -/

/-! ## The trace round trip -/

/-! ## The net log of a call -/

/-- No event: the blocks are the same. -/
theorem logsNet_nil {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup)
    (h : sf.trace = s0.trace) : LogsNet s0 sf B B := by
  refine ⟨[], by simp [h], by simp, ?_, hnd, hnd, ?_⟩
  · intro i p n hi; simp at hi
  · simp [Replays]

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

/-! ## Composing two stretches of a log -/

/-! ## The same, the new block first -/

end AeadNoLeaksEf

end
end

section
/-! Writing a doubleword inside a block held under `UserSpace.within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksEf.W

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw ProofLib

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1

end AeadNoLeaksEf.W
end

section
section
/-! # The library's blocks are distinct from each other and from any block owned beside them -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksEf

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

end AeadNoLeaksEf

end
end

section
/-! `EVP_AEAD_CTX_get_iv` and `EVP_AEAD_CTX_tag_len`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksQu

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw

/-! ## Facts about the library state -/

theorem sat_region8 {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 8 ∗ F) :
    ∃ cell : List (BitVec 8), cell.length = 8 ∧ m ⊨ (a ↦ₛ cell) ∗ F := by
  have h1 := sat_sep_mono h (memRegion_entails_bytes a 8 (by norm_num))
  rw [sepExists_sepConj, sat_sepExists] at h1
  obtain ⟨cell, hc⟩ := h1
  rw [sepConj_assoc, sat_pure_sep] at hc
  exact ⟨cell, hc.1, hc.2⟩

theorem libState_nodup {m : Memory} {env : LibEnv} {o : TlBlocks} {L : List Libc.AllocLog.AllocEv}
    {F : SepProp} (h : m ⊨ libState repC env o L ∗ F) : (o.blocks.map Prod.fst).Nodup := by
  unfold libState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨made, h⟩ := h
  exact AeadNoLeaksEf.repC_nodup (F := tsdView env o made ∗ env.A.pool L ∗ Libc.errnoAny env.ea ∗ F)
    (Satisfies.of_eq h (by unfold repC; ac_rfl))

theorem region_of_bytes {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {n : Nat}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs.length = n) : m ⊨ memRegion a n ∗ F := by
  subst hl
  exact sat_sep_mono h (bytes_entails_memRegion a bs)

/-- A call that allocates nothing: the library's blocks stay. -/
theorem libAfter_keep {m : Memory} {env : LibEnv} {o : TlBlocks} {s0 sf : State} {F : SepProp}
    (hnd : (o.blocks.map Prod.fst).Nodup) (ht : sf.trace = s0.trace)
    (h : m ⊨ libState repC env o (Libc.AllocLog.allocLog s0.trace) ∗ F) :
    m ⊨ libAfter repC env .grow o [] [] s0 sf ∗ F := by
  unfold libAfter
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨o, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  refine ⟨⟨?_, AeadNoLeaksEf.logsNet_nil _ (by simpa using hnd) ht⟩, by rw [ht]; exact h⟩
  cases o <;> simp [Growth.Ok, TlBlocks.Le]

theorem libAfter_grow {m : Memory} {env : LibEnv} {o : TlBlocks} {s0 sf : State} {F : SepProp}
    (h : m ⊨ libAfter repC env .create o [] [] s0 sf ∗ F) :
    m ⊨ libAfter repC env .grow o [] [] s0 sf ∗ F := by
  unfold libAfter at h ⊢
  rw [sepExists_sepConj, sat_sepExists] at h ⊢
  obtain ⟨o', h⟩ := h
  refine ⟨o', ?_⟩
  rw [sepConj_assoc, sat_pure_sep] at h ⊢
  exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

/-! ## `EVP_AEAD_CTX_get_iv` -/

def wGetIv : List (BitVec 32) :=
  [0xf9400008#32, 0xf9401d03#32, 0xb4000043#32, 0xd61f0060#32, 0xa9bf7bfd#32, 0x90000003#32,
   0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800842#32, 0x528049e4#32, 0x910003fd#32,
   0x94000000#32, 0x2a1f03e0#32, 0xa8c17bfd#32, 0xd65f03c0#32]

theorem sl_getIv : Slice 0x2514 wGetIv := by unfold Slice wGetIv; decide +kernel

/-- The address of the context's method table, from its first eight bytes. -/
theorem ctx_table {m : Memory} {a : BitVec 64} {c : List (BitVec 8)} (hR : Readable m a c)
    (k : Kind) (pl : Placement) (hlen : 8 ≤ c.length) (ht : c.take 8 = leN 8 (k.table pl).toNat) :
    m.read64 (a + BitVec.ofNat 64 0) = k.table pl :=
  read64_leN hR 0 (by omega) _ (by simpa using ht)

theorem get_iv (k : Kind) :
    publicOkAll "EVP_AEAD_CTX_get_iv" (ctxGetIvSpec (fr "EVP_AEAD_CTX_get_iv") repC k) := by
  refine publicOkAll_of 0x2514 (by unfold bsslAeadLib; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (codeOkAll_of' fun cpu env ex x R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  obtain ⟨g, q⟩ := x
  have hfr : fr "EVP_AEAD_CTX_get_iv" = 4272 := rfl
  simp only [ctxGetIvSpec, Spec.allowOomWhen, hfr, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hctx, hm⟩ := hpre
  obtain ⟨hclen, htake, _, _, _, _, _⟩ := hctx
  change g.c.length = 576 at hclen
  have z0 : ∀ a : BitVec 64, a + 0#64 = a := fun a => BitVec.add_zero a
  have S := sl_getIv
  -- the context and the table
  have hm1 : s0.mem ⊨ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ (libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗
      memRegion (s0.sp - 4272#64) 4272 ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm (by simp only [sepConj_assoc]; rfl)
  have hC1 : Readable s0.mem (s0.regs.regs 0#5) g.c := readable_of_bytesIn hm1
  have hL1 : s0.mem ⊨ Lent env.pl ∗ (bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗
      memRegion (s0.sp - 4272#64) 4272 ∗ R) := Satisfies.of_eq hm1 (by ac_rfl)
  have hT := table_readable k hL1
  have TF := tableFacts k env.pl
  have hTl := TF.len
  have x8 : s0.mem.read64 (s0.regs.regs 0#5 + 0#64) = k.table env.pl := by
    simpa using ctx_table hC1 k env.pl (by omega) htake
  have c0 : s0.mem.canRead (s0.regs.regs 0#5 + 0#64) 8 = true := canRead_at hC1 0 8 (by omega)
  refine go hP hrun hCL S 0 _ (by rfl) (ex_ldr64_gpr 8#5 0#5 (by decide) (by decide) 0#64 c0) ?_
  rw [A4, x8]
  have c1 : s0.mem.canRead (k.table env.pl + 56#64) 8 = true := canRead_at hT 56 8 (by omega)
  have x3 : s0.mem.read64 (k.table env.pl + 56#64) = 0#64 :=
    read64_leN hT 56 (by omega) 0#64 TF.getIv
  refine go hP hrun hCL S 1 _ (by rfl)
    (ex_ldr64_gpr 3#5 8#5 (by decide) (by decide) 56#64 (by simpa [upd] using c1)) ?_
  rw [A4]
  simp only [upd_same, x3]
  refine go hP hrun hCL S 2 _ (by rfl) (ex_cbz 3#5 (by decide) 8#64) ?_
  rw [if_pos (by simp [upd]), Abr env.pl (0x2514 + 4 + 4) 0x2524 8#64 (by decide)]
  -- the frame
  have hsplit : memRegion (s0.sp - 4272#64) 4272 ⊢
      memRegion (s0.sp - 4272#64) 4256 ∗ memRegion (s0.sp - 16#64) 16 := by
    have := memRegion_split (s0.sp - 4272#64) 4256 16 (by omega)
    rwa [show s0.sp - 4272#64 + BitVec.ofNat 64 4256 = s0.sp - 16#64 by bv_omega] at this
  have hm2 : s0.mem ⊨ memRegion (s0.sp - 4272#64) 4272 ∗ (bytesIn g.ro (s0.regs.regs 0#5) g.c ∗
      libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm1 (by ac_rfl)
  have hm3 := sat_sep_mono hm2 hsplit
  have hm4 : s0.mem ⊨ memRegion (s0.sp - 16#64) 16 ∗ (memRegion (s0.sp - 4272#64) 4256 ∗
      bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm3 (by ac_rfl)
  obtain ⟨u, w, hm5⟩ := sat_region16 hm4
  have hsp : s0.sp + 0xfffffffffffffff0#64 = s0.sp - 16#64 := by bv_omega
  have hal' : (s0.sp - 16#64) &&& 0b1111#64 = 0#64 := align_sub _ 16 (by decide) (by decide) hal
  obtain ⟨-, -, w1⟩ := sat64_read hm5
  have m6 := sat64_write hm5 (s0.regs.regs 29#5)
  have m6' : (s0.mem.write64 (s0.sp - 16#64) (s0.regs.regs 29#5)) ⊨
      ((s0.sp - 16#64 + 8#64) ↦₆₄ w) ∗ (((s0.sp - 16#64) ↦₆₄ s0.regs.regs 29#5) ∗
      (memRegion (s0.sp - 4272#64) 4256 ∗ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗
        libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ Lent env.pl ∗ R)) := Satisfies.of_eq m6 (by ac_rfl)
  obtain ⟨-, -, w2⟩ := sat64_read m6'
  have m7 := sat64_write m6' (s0.regs.regs 30#5)
  have w0 : s0.mem.canWrite (s0.sp - 16#64) 8 = true := w1
  have w2' : s0.mem.canWrite (s0.sp - 16#64 + 8#64) 8 = true := by
    have h : s0.mem ⊨ ((s0.sp - 16#64 + 8#64) ↦₆₄ w) ∗ (((s0.sp - 16#64) ↦₆₄ u) ∗
        (memRegion (s0.sp - 4272#64) 4256 ∗ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗
          libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ Lent env.pl ∗ R)) := Satisfies.of_eq hm5 (by ac_rfl)
    exact (sat64_read h).2.2
  refine goC hP hrun hCL S 4 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xfffffffffffffff0#64 hal
      (by rw [hsp]; exact w0) (by rw [hsp]; exact w2')) (fun hCL' => ?_)
  rw [hsp] at hCL'
  rw [A4, hsp]
  have e29 : upd (upd s0.regs.regs 8#5 (k.table env.pl)) 3#5 0#64 29#5 = s0.regs.regs 29#5 := by
    simp [upd]
  have e30 : upd (upd s0.regs.regs 8#5 (k.table env.pl)) 3#5 0#64 30#5 = s0.regs.regs 30#5 := by
    simp [upd]
  rw [e29, e30] at hCL' ⊢
  generalize hM : (s0.mem.write64 (s0.sp - 16#64) (s0.regs.regs 29#5)).write64
      (s0.sp - 16#64 + 8#64) (s0.regs.regs 30#5) = M at m7 hCL' ⊢
  refine go_adrp hP hrun hCL' S 5 _ 3#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun t => ?_
  refine go hP hrun hCL' S 7 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hCL' S 8 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hCL' S 9 _ (by rfl) (ex_movz32 2#5 (by decide) 0x42#16) ?_
  rw [A4]
  refine go hP hrun hCL' S 10 _ (by rfl) (ex_movz32 4#5 (by decide) 0x24f#16) ?_
  rw [A4]
  refine go hP hrun hCL' S 11 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  refine go_call hP hrun hCL' S 12 0x2544 0x14bc "ERR_put_error" (by decide +kernel) (by decide +kernel)
    (by unfold bsslAeadText; decide +kernel) ?_
  have hsp2 : s0.sp - 16#64 - 4256#64 = s0.sp - 4272#64 := by bv_omega
  refine call_put hEnv q
    (((s0.sp - 16#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ ((s0.sp - 16#64) ↦₆₄ s0.regs.regs 29#5) ∗
      bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ R)
    hrun hal' hCL' ?_ ?_ ?_
  · rw [hsp2]
    exact Satisfies.of_eq m7 (by ac_rfl)
  · intro sf hret hpost
    rw [hsp2] at hpost
    have h29 : sf.mem ⊨ ((s0.sp - 16#64) ↦₆₄ s0.regs.regs 29#5) ∗
        (((s0.sp - 16#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
        (libAfter repC env .create q [] [] s0 sf ∗ memRegion (s0.sp - 4272#64) 4256 ∗
          Lent env.pl ∗ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ R)) :=
      Satisfies.of_eq hpost (by ac_rfl)
    have h30 : sf.mem ⊨ ((s0.sp - 16#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
        (((s0.sp - 16#64) ↦₆₄ s0.regs.regs 29#5) ∗
        (libAfter repC env .create q [] [] s0 sf ∗ memRegion (s0.sp - 4272#64) 4256 ∗
          Lent env.pl ∗ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ R)) :=
      Satisfies.of_eq hpost (by ac_rfl)
    obtain ⟨v29, c29, -⟩ := sat64_read h29
    obtain ⟨v30, c30, -⟩ := sat64_read h30
    have hs : sf = mkS sf (A env.pl (0x2544 + 4)) sf.regs.regs (s0.sp - 16#64) sf.pstate sf.mem
        sf.vregs.regs := by
      conv => lhs; rw [← mkS_self sf]
      rw [hret.pc, hret.sp, upd_same]
    refine Reach.congr hs.symm ?_
    have hrunf := hret.running
    have hCf := hret.code
    refine go hP hrunf hCf S 13 _ (by rfl) (ex_mov_wzr 0#5 (by decide)) ?_
    rw [A4]
    refine go hP hrunf hCf S 14 _ (by rfl)
      (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x10#64 hal' c29 c30) ?_
    rw [A4, v29, v30]
    refine go hP hrunf hCf S 15 _ (by rfl) ex_ret ?_
    refine Reach.done (outcome_of_done (done_of_mkS hrunf ?_ ?_ ?_ ?_ ?_))
    · simp [upd]
    · bv_omega
    · intro k h1 h2
      have n0 : k ≠ 0#5 := by rintro rfl; simp at h1
      have n29 : k ≠ 29#5 ∨ k = 29#5 := (Classical.em _).symm
      by_cases e29' : k = 29#5
      · subst e29'; simp [upd]
      have n30 : k ≠ 30#5 := by rintro rfl; simp at h2
      have n1 : k ≠ 1#5 := by rintro rfl; simp at h1
      have n2 : k ≠ 2#5 := by rintro rfl; simp at h1
      have n3 : k ≠ 3#5 := by rintro rfl; simp at h1
      have n4 : k ≠ 4#5 := by rintro rfl; simp at h1
      have n8 : k ≠ 8#5 := by rintro rfl; simp at h1
      rw [upd_ne _ _ n30, upd_ne _ _ e29', upd_ne _ _ n0, hret.kept k h1 h2]
      simp only [upd_ne _ _ n30, upd_ne _ _ e29', upd_ne _ _ n0, upd_ne _ _ n1, upd_ne _ _ n2,
        upd_ne _ _ n3, upd_ne _ _ n4, upd_ne _ _ n8]
    · intro k h1 h2
      exact hret.vkept k h1 h2
    · simp only [ctxGetIvSpec, Spec.allowOomWhen, hfr, frame, stackFrame]
      have hjoin : (((s0.sp - 16#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 16#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗ memRegion (s0.sp - 4272#64) 4256 ⊢
          memRegion (s0.sp - 4272#64) 4272 := by
        refine Entails.trans (sepConj_mono (words16 _ _ _) (Entails.refl _)) ?_
        rw [sepConj_comm]
        exact memRegion_merge (s0.sp - 4272#64) (s0.sp - 16#64) 4256 16 (by bv_omega) (by omega)
          (by omega)
      have hp1 : sf.mem ⊨ ((((s0.sp - 16#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 16#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗ memRegion (s0.sp - 4272#64) 4256) ∗
          (bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ libAfter repC env .create q [] [] s0 sf ∗
            Lent env.pl ∗ R) := Satisfies.of_eq hpost (by ac_rfl)
      have hp2 := sat_sep_mono hp1 hjoin
      have hx0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
      rw [sepConj_assoc, sepConj_assoc, hx0]
      exact Satisfies.of_eq hp2 (by ac_rfl)
  · intro hq sf hs hF
    refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
    show sf.mem ⊨ ⌜NoRoom env s0 q.missing⌝ ∗ R
    rw [sat_pure_sep]
    refine ⟨hq, ?_⟩
    have hF' : sf.mem ⊨ R ∗ (((s0.sp - 16#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
        ((s0.sp - 16#64) ↦₆₄ s0.regs.regs 29#5) ∗ bytesIn g.ro (s0.regs.regs 0#5) g.c) :=
      Satisfies.of_eq hF (by ac_rfl)
    exact sat_left hF'

/-! ## `EVP_AEAD_CTX_tag_len` -/

def wTagLen : List (BitVec 32) :=
  [0xa9be7bfd#32, 0xf9400008#32, 0xa9014ff4#32, 0xaa0103f3#32, 0x910003fd#32, 0xf9402108#32,
   0xb40000a8#32, 0xab020061#32, 0x54000203#32, 0x52804b64#32, 0x14000005#32, 0x3948e000#32,
   0xab030008#32, 0x54000203#32, 0x52804ca4#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32,
   0x2a1f03e1#32, 0x528008a2#32, 0x94000000#32, 0xaa1f03e8#32, 0x2a1f03e0#32, 0x14000007#32,
   0xaa0303f4#32, 0xd63f0100#32, 0xaa1403e3#32, 0xab030008#32, 0x54fffe42#32, 0x52800020#32,
   0xf9000268#32, 0xa9414ff4#32, 0xa8c27bfd#32, 0xd65f03c0#32]

theorem sl_tagLen : Slice 0x2554 wTagLen := by unfold Slice wTagLen; decide +kernel

/-- The common end of `EVP_AEAD_CTX_tag_len`: store the length, restore, return. -/
theorem tag_tail {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s1 : State} (hrun : s1.status = .Running) {M : Memory}
    (hC : (P pl ex).CodeLoaded M) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64)
    {out val a29 a30 a20 a19 : BitVec 64} {cell : List (BitVec 8)} {F : SepProp}
    (hcell : cell.length = 8) (h19 : r 19#5 = out) (h8 : r 8#5 = val)
    (hm : M ⊨ (out ↦ₛ cell) ∗ ((sp + 16#64) ↦₆₄ a20) ∗ ((sp + 16#64 + 8#64) ↦₆₄ a19) ∗
      (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ F)
    (h : ∀ M' : Memory, (M' ⊨ (out ↦ₛ unpack64 val) ∗ ((sp + 16#64) ↦₆₄ a20) ∗
        ((sp + 16#64 + 8#64) ↦₆₄ a19) ∗ (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ F) →
      Q (mkS s1 a30 (upd (upd (upd (upd r 20#5 a20) 19#5 a19) 29#5 a29) 30#5 a30) (sp + 32#64) ps
        M' v)) :
    Reach cpu (P pl ex) (St pl s1 0x25cc r sp ps M v) Q := by
  have S := sl_tagLen
  have z0 : out + BitVec.ofNat 64 0 = out := by simp
  obtain ⟨cw, m1⟩ := sat_write64' hm 0 (by omega) val
  rw [z0] at cw m1
  have hsplice : splice cell 0 (unpack64 val) = unpack64 val := by
    simp [splice, hcell]
  rw [hsplice] at m1
  have z1 : r 19#5 + 0#64 = out := by rw [h19]; simp
  refine goC hP hrun hC S 30 _ (by rfl)
    (ex_str64_gpr 8#5 19#5 (by decide) (by decide) 0#64 (by rw [z1]; exact cw)) (fun hC' => ?_)
  rw [z1, h8] at hC' ⊢
  rw [A4]
  generalize M.write64 out val = M' at m1 hC' ⊢
  have p1 := pop2 (a := sp + 16#64) (v := a20) (w := a19) (m := M') (F := (out ↦ₛ unpack64 val) ∗
    (sp ↦₆₄ a29) ∗ ((sp + 8#64) ↦₆₄ a30) ∗ F) (Satisfies.of_eq m1 (by ac_rfl))
  have p2 := pop2 (a := sp) (v := a29) (w := a30) (m := M') (F := (out ↦ₛ unpack64 val) ∗
    ((sp + 16#64) ↦₆₄ a20) ∗ ((sp + 16#64 + 8#64) ↦₆₄ a19) ∗ F) (Satisfies.of_eq m1 (by ac_rfl))
  obtain ⟨v20, c20, v19, c19⟩ := p1
  obtain ⟨v29, c29, v30, c30⟩ := p2
  refine go hP hrun hC' S 31 _ (by rfl)
    (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 16#64 hal c20 c19) ?_
  rw [A4, v20, v19]
  refine go hP hrun hC' S 32 _ (by rfl)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x20#64 hal c29 c30) ?_
  rw [A4, v29, v30]
  refine go hP hrun hC' S 33 _ (by rfl) ex_ret ?_
  rw [show upd (upd (upd (upd r 20#5 a20) 19#5 a19) 29#5 a29) 30#5 a30 30#5 = a30 from upd_same _ _ _]
  exact Reach.done (h M' m1)

theorem tag_len (k : Kind) :
    publicOkAll "EVP_AEAD_CTX_tag_len" (ctxTagLenSpec (fr "EVP_AEAD_CTX_tag_len") repC k) := by
  refine publicOkAll_of 0x2554 (by unfold bsslAeadLib; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (codeOkAll_of' fun cpu env ex x R s0 hE => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  obtain ⟨g, q⟩ := x
  have hfr : fr "EVP_AEAD_CTX_tag_len" = 4288 := rfl
  simp only [ctxTagLenSpec, Spec.allowOomWhen, hfr, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hctx, hm0⟩ := hpre
  obtain ⟨hclen, htake, _, _, htlb, htl1, htl16⟩ := hctx
  change g.c.length = 576 at hclen
  have S := sl_tagLen
  have hx1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  rw [hx1] at hm0
  have hx0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  rw [hx0] at hm0
  have hmA : s0.mem ⊨ memRegion (s0.regs.regs 1#5) 8 ∗ (bytesIn g.ro (s0.regs.regs 0#5) g.c ∗
      libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ memRegion (s0.sp - 4288#64) 4288 ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm0 (by ac_rfl)
  obtain ⟨cell, hcell, hm⟩ := sat_region8 hmA
  have hnd : (q.blocks.map Prod.fst).Nodup :=
    libState_nodup (F := memRegion (s0.regs.regs 1#5) 8 ∗ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ memRegion (s0.sp - 4288#64) 4288 ∗ Lent env.pl ∗ R)
      (Satisfies.of_eq hmA (by ac_rfl))
  have hsplit : memRegion (s0.sp - 4288#64) 4288 ⊢ memRegion (s0.sp - 4288#64) 4256 ∗
      (memRegion (s0.sp - 32#64) 16 ∗ memRegion (s0.sp - 32#64 + 16#64) 16) := by
    have h1 := memRegion_split (s0.sp - 4288#64) 4256 32 (by omega)
    rw [show s0.sp - 4288#64 + BitVec.ofNat 64 4256 = s0.sp - 32#64 by bv_omega] at h1
    have h2 := memRegion_split (s0.sp - 32#64) 16 16 (by omega)
    exact Entails.trans h1 (sepConj_mono (Entails.refl _) h2)
  have hm2 : s0.mem ⊨ memRegion (s0.sp - 4288#64) 4288 ∗ (bytesIn g.ro (s0.regs.regs 0#5) g.c ∗
      (s0.regs.regs 1#5 ↦ₛ cell) ∗ libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have hm3 := sat_sep_mono hm2 hsplit
  have hm4 : s0.mem ⊨ memRegion (s0.sp - 32#64) 16 ∗ (memRegion (s0.sp - 32#64 + 16#64) 16 ∗
      memRegion (s0.sp - 4288#64) 4256 ∗ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗
      (s0.regs.regs 1#5 ↦ₛ cell) ∗ libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm3 (by ac_rfl)
  have hsp : s0.sp + 0xffffffffffffffe0#64 = s0.sp - 32#64 := by bv_omega
  have hal' : (s0.sp - 32#64) &&& 0b1111#64 = 0#64 := align_sub _ 32 (by decide) (by decide) hal
  obtain ⟨w1, w2, m5⟩ := push2 hm4 (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  refine goC hP hrun hCL S 0 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffe0#64 hal
      (by rw [hsp]; exact w1) (by rw [hsp]; exact w2)) (fun hC1 => ?_)
  rw [hsp] at hC1
  rw [A4, hsp]
  generalize (s0.mem.write64 (s0.sp - 32#64) (s0.regs.regs 29#5)).write64
      (s0.sp - 32#64 + 8#64) (s0.regs.regs 30#5) = M1 at m5 hC1 ⊢
  -- the context pointer's table
  have hm6 : M1 ⊨ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ (memRegion (s0.sp - 32#64 + 16#64) 16 ∗
      ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      memRegion (s0.sp - 4288#64) 4256 ∗ (s0.regs.regs 1#5 ↦ₛ cell) ∗ libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗
      Lent env.pl ∗ R) := Satisfies.of_eq m5 (by ac_rfl)
  have hC : Readable M1 (s0.regs.regs 0#5) g.c := readable_of_bytesIn hm6
  have x8 : M1.read64 (s0.regs.regs 0#5 + 0#64) = k.table env.pl := by
    simpa using ctx_table hC k env.pl (by omega) htake
  have c0 : M1.canRead (s0.regs.regs 0#5 + 0#64) 8 = true := canRead_at hC 0 8 (by omega)
  refine go hP hrun hC1 S 1 _ (by rfl) (ex_ldr64_gpr 8#5 0#5 (by decide) (by decide) 0#64 c0) ?_
  rw [A4, x8]
  -- the second pair
  have hm7 : M1 ⊨ memRegion (s0.sp - 32#64 + 16#64) 16 ∗ (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗
      memRegion (s0.sp - 4288#64) 4256 ∗ (s0.regs.regs 1#5 ↦ₛ cell) ∗ libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗
      Lent env.pl ∗ R) := Satisfies.of_eq hm6 (by ac_rfl)
  obtain ⟨w3, w4, m8⟩ := push2 hm7 (s0.regs.regs 20#5) (s0.regs.regs 19#5)
  have e20 : upd s0.regs.regs 8#5 (k.table env.pl) 20#5 = s0.regs.regs 20#5 := by simp [upd]
  have e19 : upd s0.regs.regs 8#5 (k.table env.pl) 19#5 = s0.regs.regs 19#5 := by simp [upd]
  refine goC hP hrun hC1 S 2 _ (by rfl)
    (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 16#64 hal' w3 w4) (fun hC2 => ?_)
  rw [e20, e19] at hC2 ⊢
  rw [A4]
  generalize (M1.write64 (s0.sp - 32#64 + 16#64) (s0.regs.regs 20#5)).write64
      (s0.sp - 32#64 + 16#64 + 8#64) (s0.regs.regs 19#5) = M at m8 hC2 ⊢
  have hC' : Readable M (s0.regs.regs 0#5) g.c := readable_of_bytesIn
    (show M ⊨ bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
      ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      memRegion (s0.sp - 4288#64) 4256 ∗ (s0.regs.regs 1#5 ↦ₛ cell) ∗ libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗
      Lent env.pl ∗ R) from Satisfies.of_eq m8 (by ac_rfl))
  refine go hP hrun hC2 S 3 _ (by rfl) (ex_mov 19#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 4 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  -- the table's `tag_len` method is NULL
  have hL : M ⊨ Lent env.pl ∗ (bytesIn g.ro (s0.regs.regs 0#5) g.c ∗
      ((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
      ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      memRegion (s0.sp - 4288#64) 4256 ∗ (s0.regs.regs 1#5 ↦ₛ cell) ∗ libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ R) :=
    Satisfies.of_eq m8 (by ac_rfl)
  have hT := table_readable k hL
  have TF := tableFacts k env.pl
  have hTl := TF.len
  have c1 : M.canRead (k.table env.pl + 64#64) 8 = true := canRead_at hT 64 8 (by omega)
  have x40 : M.read64 (k.table env.pl + 64#64) = 0#64 :=
    read64_leN hT 64 (by omega) 0#64 TF.tagLen
  refine go hP hrun hC2 S 5 _ (by rfl)
    (ex_ldr64_gpr 8#5 8#5 (by decide) (by decide) 64#64 (by simpa [upd] using c1)) ?_
  rw [A4]
  simp only [upd_same, upd_ne _ _ (show (8#5 : BitVec 5) ≠ 29#5 by decide),
    upd_ne _ _ (show (8#5 : BitVec 5) ≠ 19#5 by decide), x40]
  refine go hP hrun hC2 S 6 _ (by rfl) (ex_cbz 8#5 (by decide) 20#64) ?_
  rw [if_pos (by simp [upd]), Abr env.pl (0x2554 + 4 + 4 + 4 + 4 + 4 + 4) 0x2580 20#64 (by decide)]
  -- the tag length byte
  have c2 : M.canRead (s0.regs.regs 0#5 + 568#64) 1 = true := canRead_at hC' 568 1 (by omega)
  have b568 : M.read8 (s0.regs.regs 0#5 + 568#64) = BitVec.ofNat 8 g.tl := by
    have h := read8_of hC' 568 (by omega)
    rw [show (BitVec.ofNat 64 568 : BitVec 64) = 568#64 from rfl] at h
    rw [h, ← htlb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have tl64 : (BitVec.ofNat 8 g.tl).zeroExtend 64 = BitVec.ofNat 64 g.tl := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have r0 : upd (upd (upd (upd s0.regs.regs 8#5 (k.table env.pl)) 19#5
      (upd s0.regs.regs 8#5 (k.table env.pl) 1#5)) 29#5 (s0.sp - 32#64 + (0#12).zeroExtend 64)) 8#5 0#64
      0#5 = s0.regs.regs 0#5 := by simp [upd]
  refine go hP hrun hC2 S 11 _ (by rfl)
    (ex_ldrb_off 0#5 0#5 (by decide) (by decide) 568#64 (by rw [r0]; exact c2)) ?_
  rw [A4, r0, b568, tl64]
  refine go hP hrun hC2 S 12 _ (by rfl)
    (ex_adds_shift0 8#5 0#5 3#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  have a3 : ∀ (a b c d e : BitVec 64), upd (upd (upd (upd (upd s0.regs.regs 8#5 a) 19#5 b) 29#5 c) 8#5 d)
      0#5 e 3#5 = s0.regs.regs 3#5 := by intro a b c d e; simp [upd]
  simp only [upd_same, a3, upd_ne _ _ (show (19#5 : BitVec 5) ≠ 1#5 by decide),
    upd_ne _ _ (show (1#5 : BitVec 5) ≠ 8#5 by decide)]
  have hn : (BitVec.ofNat 64 g.tl).toNat = g.tl := by
    rw [BitVec.toNat_ofNat]; omega
  have hx3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  have hjoin : ∀ a b c d : BitVec 64,
      (((s0.sp - 32#64) ↦₆₄ a) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ b)) ∗
        (((s0.sp - 32#64 + 16#64) ↦₆₄ c) ∗ ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ d)) ∗
        memRegion (s0.sp - 4288#64) 4256 ⊢ memRegion (s0.sp - 4288#64) 4288 := by
    intro a b c d
    have h32 : memRegion (s0.sp - 32#64) 16 ∗ memRegion (s0.sp - 32#64 + 16#64) 16 ⊢
        memRegion (s0.sp - 32#64) 32 :=
      memRegion_merge _ _ 16 16 (by bv_omega) (by omega) (by omega)
    have h4288 : memRegion (s0.sp - 4288#64) 4256 ∗ memRegion (s0.sp - 32#64) 32 ⊢
        memRegion (s0.sp - 4288#64) 4288 :=
      memRegion_merge _ _ 4256 32 (by bv_omega) (by omega) (by omega)
    rw [← sepConj_assoc, sepConj_comm]
    refine Entails.trans (sepConj_mono (Entails.refl _)
      (Entails.trans (sepConj_mono (words16 _ _ _) (words16 _ _ _)) h32)) h4288
  refine go hP hrun hC2 S 13 _ (by rfl) (ex_bcond .CC 64#64) ?_
  by_cases hov : (s0.regs.regs 3#5).toNat + g.tl < 2 ^ 64
  · rw [if_pos (by
      simp only [ConditionHolds, adds_carry, hn]
      simp; omega), Abr env.pl (0x2554 + 4 * 13) 0x25c8 64#64 (by decide)]
    refine go hP hrun hC2 S 29 _ (by rfl) (ex_movz32 0#5 (by decide) 1#16) ?_
    rw [A4]
    have hval : unpack64 (BitVec.ofNat 64 g.tl + s0.regs.regs 3#5) =
        leN 8 ((s0.regs.regs 3#5).toNat + g.tl) := by
      rw [unpack64_leN, BitVec.toNat_add, hn, Nat.add_comm, Nat.mod_eq_of_lt hov]
    refine tag_tail hP hrun hC2 hal' (out := s0.regs.regs 1#5)
      (val := BitVec.ofNat 64 g.tl + s0.regs.regs 3#5) (a29 := s0.regs.regs 29#5)
      (a30 := s0.regs.regs 30#5) (a20 := s0.regs.regs 20#5) (a19 := s0.regs.regs 19#5)
      (F := bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ memRegion (s0.sp - 4288#64) 4256 ∗
        libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ Lent env.pl ∗ R) hcell (by simp [upd]) (by simp [upd])
      (Satisfies.of_eq m8 (by ac_rfl)) (fun M' hM' => ?_)
    refine outcome_of_done (done_of_mkS hrun rfl (by bv_omega) ?_ (fun _ _ _ => rfl) ?_)
    · intro j h1 h2
      by_cases e19' : j = 19#5
      · subst e19'; simp [upd]
      by_cases e20' : j = 20#5
      · subst e20'; simp [upd]
      by_cases e29' : j = 29#5
      · subst e29'; simp [upd]
      have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
      simp only [upd_ne _ _ n30, upd_ne _ _ e29', upd_ne _ _ e19', upd_ne _ _ e20',
        upd_low 0#5 _ j h1, upd_low 8#5 _ j h1]
    · simp only [ctxTagLenSpec, Spec.allowOomWhen, hfr, frame, stackFrame, hx0, hx1, hx3, if_pos hov]
      rw [hval] at hM'
      have hp := sat_sep_mono (show M' ⊨ ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
            ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
          (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 20#5) ∗
            ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ s0.regs.regs 19#5)) ∗
          memRegion (s0.sp - 4288#64) 4256) ∗
          (bytesIn g.ro (s0.regs.regs 0#5) g.c ∗
            (s0.regs.regs 1#5 ↦ₛ leN 8 ((s0.regs.regs 3#5).toNat + g.tl)) ∗
            libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ Lent env.pl ∗ R) from Satisfies.of_eq hM' (by ac_rfl)) (hjoin _ _ _ _)
      have hq0 : M' ⊨ (s0.regs.regs 1#5 ↦ₛ leN 8 ((s0.regs.regs 3#5).toNat + g.tl)) ∗
          (libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗ memRegion (s0.sp - 4288#64) 4288 ∗
            bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ Lent env.pl ∗ R) := Satisfies.of_eq hp (by ac_rfl)
      have hq1 := region_of_bytes hq0 (leN_length 8 _)
      have hq2 := libAfter_keep (sf := s0) hnd rfl
        (Satisfies.of_eq hq1 (by ac_rfl : _ = libState repC env q (Libc.AllocLog.allocLog s0.trace) ∗
          (memRegion (s0.regs.regs 1#5) 8 ∗ memRegion (s0.sp - 4288#64) 4288 ∗
            bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ Lent env.pl ∗ R)))
      exact Satisfies.of_eq hq2 (by ac_rfl)
  · rw [if_neg (by
      simp only [ConditionHolds, adds_carry, hn]
      simp; omega)]
    rw [A4]
    refine go hP hrun hC2 S 14 _ (by rfl) (ex_movz32 4#5 (by decide) 0x265#16) ?_
    rw [A4]
    refine go_adrp hP hrun hC2 S 15 _ 3#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      fun t => ?_
    refine go hP hrun hC2 S 17 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
    rw [A4]
    refine go hP hrun hC2 S 18 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
    rw [A4]
    refine go hP hrun hC2 S 19 _ (by rfl) (ex_movz32 2#5 (by decide) 0x45#16) ?_
    rw [A4]
    refine go_call hP hrun hC2 S 20 0x25a4 0x14bc "ERR_put_error" (by decide +kernel)
      (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
    have hsp2 : s0.sp - 32#64 - 4256#64 = s0.sp - 4288#64 := by bv_omega
    refine call_put hEnv q
      (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 20#5) ∗
        ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
        ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
        bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ (s0.regs.regs 1#5 ↦ₛ cell) ∗ R)
      hrun hal' hC2 ?_ ?_ ?_
    · rw [hsp2]
      exact Satisfies.of_eq m8 (by ac_rfl)
    · intro sf hret hpost
      rw [hsp2] at hpost
      have hpost' : sf.mem ⊨ libAfter repC env .grow q [] [] s0 sf ∗
          (memRegion (s0.sp - 4288#64) 4256 ∗ Lent env.pl ∗
            (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 20#5) ∗
            ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
            ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
            bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ (s0.regs.regs 1#5 ↦ₛ cell) ∗ R)) :=
        libAfter_grow hpost
      have hrunf := hret.running
      have hCf := hret.code
      refine Reach.congr (mkS_of_ret hret (pc := A env.pl (0x25a4 + 4)) (upd_same _ _ _)) ?_
      refine go hP hrunf hCf S 21 _ (by rfl) (ex_mov_xzr 8#5 (by decide)) ?_
      rw [A4]
      refine go hP hrunf hCf S 22 _ (by rfl) (ex_mov_wzr 0#5 (by decide)) ?_
      rw [A4]
      refine go hP hrunf hCf S 23 _ (by rfl) (ex_b 28#64) ?_
      rw [Abr env.pl (0x25a4 + 4 + 4 + 4) 0x25cc 28#64 (by decide)]
      have k19 : sf.regs.regs 19#5 = s0.regs.regs 1#5 := by
        rw [hret.kept 19#5 (by decide) (by decide)]; simp [upd]
      refine tag_tail hP hrunf hCf hal' (out := s0.regs.regs 1#5) (val := 0#64)
        (a29 := s0.regs.regs 29#5) (a30 := s0.regs.regs 30#5) (a20 := s0.regs.regs 20#5)
        (a19 := s0.regs.regs 19#5)
        (F := bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ memRegion (s0.sp - 4288#64) 4256 ∗
          libAfter repC env .grow q [] [] s0 sf ∗ Lent env.pl ∗ R) hcell
        (by simp only [upd_ne _ _ (show (19#5 : BitVec 5) ≠ 0#5 by decide),
              upd_ne _ _ (show (19#5 : BitVec 5) ≠ 8#5 by decide), k19])
        (by simp [upd])
        (Satisfies.of_eq hpost' (by ac_rfl)) (fun M' hM' => ?_)
      refine outcome_of_done (done_of_mkS hrunf rfl (by bv_omega) ?_
        (fun j h1 h2 => hret.vkept j h1 h2) ?_)
      · intro j h1 h2
        by_cases e19' : j = 19#5
        · subst e19'; simp [upd]
        by_cases e20' : j = 20#5
        · subst e20'; simp [upd]
        by_cases e29' : j = 29#5
        · subst e29'; simp [upd]
        have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
        simp only [upd_ne _ _ n30, upd_ne _ _ e29', upd_ne _ _ e19', upd_ne _ _ e20',
          upd_low 0#5 _ j h1, upd_low 8#5 _ j h1]
        rw [hret.kept j h1 h2]
        simp only [upd_ne _ _ n30, upd_ne _ _ e29', upd_ne _ _ e19', upd_ne _ _ e20',
          upd_low 0#5 _ j h1, upd_low 1#5 _ j h1, upd_low 2#5 _ j h1, upd_low 3#5 _ j h1,
          upd_low 4#5 _ j h1, upd_low 8#5 _ j h1]
      · simp only [ctxTagLenSpec, Spec.allowOomWhen, hfr, frame, stackFrame, hx0, hx1, hx3]
        rw [show unpack64 0#64 = zeros 8 from by decide] at hM'
        have hp := sat_sep_mono (show M' ⊨ ((((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
              ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
            (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 20#5) ∗
              ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ s0.regs.regs 19#5)) ∗
            memRegion (s0.sp - 4288#64) 4256) ∗
            (bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ (s0.regs.regs 1#5 ↦ₛ zeros 8) ∗
              libAfter repC env .grow q [] [] s0 sf ∗ Lent env.pl ∗ R) from
          Satisfies.of_eq hM' (by ac_rfl)) (hjoin _ _ _ _)
        have hq0 : M' ⊨ (s0.regs.regs 1#5 ↦ₛ zeros 8) ∗ (memRegion (s0.sp - 4288#64) 4288 ∗
            bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ libAfter repC env .grow q [] [] s0 sf ∗ Lent env.pl ∗ R) :=
          Satisfies.of_eq hp (by ac_rfl)
        have hq1 := region_of_bytes (n := 8) hq0 (by simp [zeros])
        exact Satisfies.of_eq hq1 (by ac_rfl)
    · intro hq sf hs hF
      refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
      show sf.mem ⊨ ⌜NoRoom env s0 q.missing⌝ ∗ R
      rw [sat_pure_sep]
      refine ⟨hq, ?_⟩
      exact sat_left (Satisfies.of_eq hF (show _ = R ∗
        (((s0.sp - 32#64 + 16#64) ↦₆₄ s0.regs.regs 20#5) ∗
          ((s0.sp - 32#64 + 16#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
          ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 32#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
          bytesIn g.ro (s0.regs.regs 0#5) g.c ∗ (s0.regs.regs 1#5 ↦ₛ cell)) by ac_rfl))

end AeadNoLeaksQu
end

section
set_option autoImplicit false

namespace AeadNoLeaksQu

open ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem queries_dev :
    ∀ k : Kind,
      publicOkAll (match k with | .chacha => "EVP_aead_chacha20_poly1305" | .xchacha => "EVP_aead_xchacha20_poly1305")
        (getAeadSpec k) ∧
      publicOkAll "EVP_AEAD_key_length" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_nonce_length" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_max_overhead" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_max_tag_len" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_CTX_aead" ctxAeadSpec ∧
      publicOkAll "EVP_AEAD_CTX_get_iv" (ctxGetIvSpec (fr "EVP_AEAD_CTX_get_iv") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_tag_len" (ctxTagLenSpec (fr "EVP_AEAD_CTX_tag_len") repC k) :=
  fun k => ⟨by cases k; exacts [get_chacha, get_xchacha], q_key k, q_nonce k, q_overhead k,
    q_tag k, ctx_aead, get_iv k, tag_len k⟩

end AeadNoLeaksQu

end

open AeadNoLeaksBoringssl in
theorem solution :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkAll (match k with | .chacha => "EVP_aead_chacha20_poly1305" | .xchacha => "EVP_aead_xchacha20_poly1305")
        (getAeadSpec k) ∧
      publicOkAll "EVP_AEAD_key_length" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_nonce_length" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_max_overhead" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_max_tag_len" (aeadQuerySpec k) ∧
      publicOkAll "EVP_AEAD_CTX_aead" ctxAeadSpec ∧
      publicOkAll "EVP_AEAD_CTX_get_iv" (ctxGetIvSpec (fr "EVP_AEAD_CTX_get_iv") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_tag_len" (ctxTagLenSpec (fr "EVP_AEAD_CTX_tag_len") repC k) :=
  AeadNoLeaksQu.queries_dev
