-- Prove2me | solution 1 for AesGcmDebianAll.gcm_aad_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:43:45.552719+00:00
-- url     : https://prove2.me/submissions/9e157d9a-08f0-45c9-9da1-85adb0d71749

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Theorems.hex_d0.hex_a5.Thm_AesGcmDebianAll_publicOk_gcm_gmult_v8
import Theorems.hex_55.hex_f1.Thm_AesGcmDebianAll_publicOk_gcm_ghash_v8
import Theorems.hex_ac.hex_95.Thm_AesGcmDebianAll_internalOk_gcm_gmult_4bit
import Theorems.hex_3b.hex_64.Thm_AesGcmDebianAll_internalOk_gcm_ghash_4bit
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

/-- Left commutativity of separating conjunction: `P ∗ (Q ∗ R) = Q ∗ (P ∗ R)`. -/
theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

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
theorem pointsToBytesRO_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ᵣ (b :: bs)) = (a ↦₈ᵣ b) ∗ ((a + 1#64) ↦ᵣ bs) := rfl
theorem pointsToBytesRO_nil (a : BitVec 64) : (a ↦ᵣ ([] : List (BitVec 8))) = emp := rfl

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

theorem pointsToBytesRO_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ᵣ (xs ++ ys)) = (a ↦ᵣ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ᵣ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytesRO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytesRO_cons, pointsToBytesRO_cons, ih, sepConj_assoc]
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

namespace AesGcmAllFw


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

end AesGcmAllFw

end
end

section
section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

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

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmAllFw

end
end

section
section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmAllLib.program pl ex

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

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
    (opensslDebianAesGcmAllLib.text.patched pl).length = 79792 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmAllLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmAllLib.Placeable pl := h.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    opensslDebianAesGcmAllText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat + 79792 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmAllText.externs) : 79792 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmAllText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmAllText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 79792) :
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmAllLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 79792 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmAllLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmAllLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmAllText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmAllText.relocAt? off = none) :
    opensslDebianAesGcmAllText.patchedWord pl off = opensslDebianAesGcmAllText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmAllPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : opensslDebianAesGcmAllText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmAllText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmAllText.symbols = some off) :
    opensslDebianAesGcmAllLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmAllFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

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

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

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

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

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
theorem hi_cmp (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h]; omega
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

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AesGcmAllFw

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

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AesGcmAllFw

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

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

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

end AesGcmAllFw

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

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll VerifiedLibraries.Musl

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ roData pl ∗ R) :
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

/-- A call to a function of the library through its `internalOk` judgment, at its entry: the
callee's precondition (with `UserSpace.within`) and the read-only data objects, with caller frame
`F`. -/
theorem call_internal {α : Type} {cpu : V2.Cpu} {name : String} {spec : V2.Cpu → Placement → Spec α}
    (x : α)
    (hI : internalOk name spec) {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {off : Nat} (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hpan : ∀ x s s', (spec cpu pl).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu pl).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec cpu pl).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.base + BitVec.ofNat 64 off)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem)
    (hpre : m ⊨ UserSpace.within ((spec cpu pl).pre x (mkS sb tgt r sp ps m v) ∗ roData pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu pl).post x (mkS sb tgt r sp ps m v) sf ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI.2 cpu pl ex hE
  rw [fnAddr_of hsym, ← htgt] at hOk
  refine call_entry (UserSpace.Spec.within (withData pl (spec cpu pl))) x hOk hpan hexit hoom F hrun
    hal hCL hpres hpre fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, sepConj_assoc]))

/-! ## Hooks -/

end AesGcmAllFw

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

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

end AesGcmAllFw

end
end

section
section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian

end AesGcmAllFw

end
end

section
section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (P)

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

end AesGcmPort

end
end

section
section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj
open AesGcmAllFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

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
  have _ := (@AesGcmAllFw.lo, @AesGcmAllFw.hi, @AesGcmAllFw.pm, @AesGcmAllFw.revD)
  have _ := @AesGcmAllFw.trunc64_eq_lo
  have _ := @AesGcmAllFw.ext8_eq
  have _ := @AesGcmAllFw.lo_append
  have _ := @AesGcmAllFw.hi_append
  have _ := @AesGcmAllFw.hi_lo_self
  ⟨()⟩

end AesGcmPort

end
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (lo hi revD lo_append hi_append)

end AesGcmPort

end
end

section
section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AesGcmAllFw` (heap and separation-logic lemmas are in `Arm64`). -/

end
end

section
section
/-! # Helpers for the `gcm128.c` proofs (prover A): stack cells, fields, extra instructions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

/-! ## Stack cells (copied from `AesGcmDebianUpdate/Sep`) -/

theorem eight_bytes (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem region_cell (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a 8 (by omega) h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  obtain ⟨v, hv⟩ := eight_bytes bs hl
  refine ⟨v, ?_⟩
  show (a ↦₆₄ v).holds h
  rw [pointsTo64_eq_bytes, hv]; exact hb

theorem cell_region (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := by
  rw [pointsTo64_eq_bytes]
  have := bytes_entails_memRegion a (unpack64 v)
  rwa [unpack64_length] at this

/-- Take the first 8 bytes of a region as a cell. -/
theorem sat_cell {m : Memory} {a b : BitVec 64} {n k : Nat} {F : SepProp}
    (h : m ⊨ memRegion a n ∗ F) (hn : n = 8 + k) (hk : n < 2 ^ 64) (hb : b = a + 8#64) :
    ∃ v : BitVec 64, m ⊨ memRegion b k ∗ (a ↦₆₄ v) ∗ F := by
  subst hn hb
  have h1 := sat_sep_mono h (memRegion_split a 8 k hk)
  have h2 := sat_sep_mono (Satisfies.of_eq h1
    (Q := memRegion a 8 ∗ (memRegion (a + BitVec.ofNat 64 8) k ∗ F)) (by ac_rfl)) (region_cell a)
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨v, h2⟩ := h2
  exact ⟨v, Satisfies.of_eq h2 (by ac_rfl)⟩


/-! ## Stores to pairs of cells -/

theorem sat_stp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      (m.write64 a x).write64 b y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat64_read h).2.2, (sat64_read h2).2.2, ?_⟩
  have h3 := sat64_write h x
  have h4 := sat64_write (Satisfies.of_eq h3 (Q := (b ↦₆₄ w) ∗ ((a ↦₆₄ x) ∗ F)) (by ac_rfl)) y
  exact Satisfies.of_eq h4 (by ac_rfl)

theorem sat_ldp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) :
    m.canRead a 8 = true ∧ m.canRead b 8 = true ∧ m.read64 a = u ∧ m.read64 b = w := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  exact ⟨(sat64_read h).2.1, (sat64_read h2).2.1, (sat64_read h).1, (sat64_read h2).1⟩


/-! ## Little-endian fields and slices -/

theorem read64_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat = uAt 8 bs off := by
  have e : ∀ j < 8, (bs.getD (off + j) 0).toNat =
      (m.read64 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read64_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read64 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem read32_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) :
    (m.read32 (a + BitVec.ofNat 64 off)).toNat = uAt 4 bs off := by
  have e : ∀ j < 4, (bs.getD (off + j) 0).toNat =
      (m.read32 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read32_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read32 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem uAt8_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  have e : ∀ j < 8, ((unpack64 v).getD (0 + j) 0).toNat = v.toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
      Option.getD_some, unpack64_getElem v j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := v.isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem uAt8_inj (l : List (BitVec 8)) (hl : l.length = 8) (v : BitVec 64)
    (h : uAt 8 l 0 = v.toNat) : l = unpack64 v := by
  obtain ⟨w, hw⟩ := eight_bytes l hl
  rw [← hw, uAt8_unpack] at h
  rw [← hw, BitVec.eq_of_toNat_eq h]

theorem uAt_take_drop (n : Nat) (bs : List (BitVec 8)) (off k : Nat) (hk : n ≤ k) :
    uAt n ((bs.drop off).take k) 0 = uAt n bs off := by
  have : ∀ i < n, ((bs.drop off).take k).getD (0 + i) 0 = bs.getD (off + i) 0 := by
    intro i hi
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take,
      if_pos (show i < k by omega), List.getElem?_drop]
  unfold uAt
  suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + (((bs.drop off).take k).getD (0 + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (bs.getD (off + i) 0).toNat) 0 from
    this _ (fun i hi => List.mem_range.mp hi)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), this c (hl c (by simp))]

/-! ## Carving a slice out of owned bytes -/


/-! ## Narrow stores -/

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

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbnz64 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_cbzW (nz : Bool) (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 nz (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (decide ((r t).truncate 32 = 0#32) != nz) = true then pc + off else pc + 4#64)
        r sp ps m v := by
  have e : (BitVec.setWidth 64 (BitVec.setWidth 32 (r t)) = 0#64) ↔ (r t).truncate 32 = 0#32 := by
    simp only [← BitVec.toNat_inj, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  by_cases h : (r t).truncate 32 = 0#32 <;> cases nz <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, e, h]

theorem ex_adds (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp (AddWithCarry64 (r n) (r k) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    hd, hn, hk, awc_false_fst]

theorem ex_ccmpR (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareReg .W64 true (.gpr n) (.gpr k) f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then (AddWithCarry64 (r n) (~~~(r k)) true).2
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, hk, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_ccmpI0 (n : BitVec 5) (hn : n ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) 0x00#5 f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then (AddWithCarry64 (r n) (~~~(0#64)) true).2
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_movz64hw (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (hw : Nat) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm hw) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64 <<< hw)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrb_post1 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n)
    (off : BitVec 64) (hr : m.canRead (r n) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r t ((m.read8 (r n)).zeroExtend 64)) n (r n + off))
        sp ps m v := by
  have : upd (upd r n (r n + off)) t ((m.read8 (r n)).zeroExtend 64) =
      upd (upd r t ((m.read8 (r n)).zeroExtend 64)) n (r n + off) := by
    funext j
    simp only [upd_apply]
    by_cases h1 : j = t
    · subst h1; simp [htn]
    · by_cases h2 : j = n <;> simp [h1, h2, Ne.symm htn]
  rw [← this]
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ^^^ (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn, hk]

theorem ex_mov32 (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hk]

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

theorem ex_ands32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp
        { n := ((r n).truncate 32 &&& mask.truncate 32).msb,
          z := (r n).truncate 32 &&& mask.truncate 32 == 0#32, c := false, v := false } m v := by
  have e : ∀ x : BitVec 64,
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& mask) =
        BitVec.setWidth 32 x &&& BitVec.setWidth 32 mask := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 64 by omega]
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn,
    State.setPState, mkS, State.advancePC, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, e]
  try rfl

theorem ex_ands64 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp
        { n := (r n &&& mask).msb, z := r n &&& mask == 0#64, c := false, v := false } m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn,
    State.setPState, mkS, State.advancePC, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write]
  try rfl

theorem ex_add_uxtw (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .UXTW 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + ((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, extendVal, awc_false_fst, hd,
    hn, hk]

end exec

/-! ## Runs of `mov xk, #0` -/

theorem zero_run {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hrun : s0.status = .Running) (ks : List (BitVec 5)) :
    ∀ (off : Nat) (r : BitVec 5 → BitVec 64),
      (∀ j (h : j < ks.length), ks[j] ≠ 31#5 ∧
        (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4 * j)) =
          some (.moveWide .W64 .MOVZ (.gpr ks[j]) 0x0000#16 0)) →
      (∀ r' : BitVec 5 → BitVec 64, (∀ k, k ∉ ks → r' k = r k) →
        Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 4 * ks.length)) r' sp ps m v) Q) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  induction ks with
  | nil =>
    intro off r _ h
    exact h r (fun _ _ => rfl)
  | cons k ks ih =>
    intro off r hf h
    have h0 := hf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at h0
    refine Reach.mk hrun h0.2 ?_
    rw [ex_movz64 _ h0.1, pc4]
    refine ih (off + 4) _ (fun j hj => ?_) (fun r' hr' => ?_)
    · have := hf (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rwa [show off + 4 + 4 * j = off + 4 * (j + 1) by omega]
    · rw [show off + 4 + 4 * ks.length = off + 4 * (k :: ks).length by simp; omega]
      refine h r' (fun j hj => ?_)
      simp only [List.mem_cons, not_or] at hj
      rw [hr' j hj.2, upd_ne _ _ hj.1]

/-! ## Saved register pairs in a stack region -/

theorem memRegion_zero (a : BitVec 64) : memRegion a 0 = emp := by
  have h1 : memRegion a 0 ⊢ emp := by
    intro h hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes a 0 (by omega) h hh
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact hb
  have h2 : emp ⊢ memRegion a 0 := fun h hh => bytes_entails_memRegion a [] h hh
  ext h
  exact ⟨h1 h, h2 h⟩

theorem carve_pair {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp}
    (h : m ⊨ memRegion a n ∗ F) (off k : Nat) (hn : n = off + 16 + k) (hk : n < 2 ^ 64) :
    ∃ u w : BitVec 64, m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ u) ∗
      ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ∗ memRegion a off ∗
      memRegion (a + BitVec.ofNat 64 (off + 16)) k ∗ F := by
  subst hn
  have h1 := sat_sep_mono h (show memRegion a (off + 16 + k) ⊢ _ from by
    rw [show off + 16 + k = off + (16 + k) by omega]
    exact memRegion_split a off (16 + k) (by omega))
  have h2 : m ⊨ memRegion (a + BitVec.ofNat 64 off) (16 + k) ∗ (memRegion a off ∗ F) :=
    Satisfies.of_eq h1 (by ac_rfl)
  obtain ⟨u, h3⟩ := sat_cell (b := a + BitVec.ofNat 64 (off + 8)) (k := 8 + k) h2
    (by omega) (by omega) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      add_add_ofNat])
  obtain ⟨w, h4⟩ := sat_cell (b := a + BitVec.ofNat 64 (off + 16)) (k := k) h3
    (by omega) (by omega) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      add_add_ofNat])
  exact ⟨u, w, Satisfies.of_eq h4 (by ac_rfl)⟩

theorem uncarve_pair (a u w : BitVec 64) (off k n : Nat) (hn : n = off + 16 + k)
    (hk : n < 2 ^ 64) :
    ((a + BitVec.ofNat 64 off) ↦₆₄ u) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ∗
      memRegion a off ∗ memRegion (a + BitVec.ofNat 64 (off + 16)) k ⊢ memRegion a n := by
  subst hn
  have s1 : memRegion a off ∗ ((a + BitVec.ofNat 64 off) ↦₆₄ u) ⊢ memRegion a (off + 8) :=
    Entails.trans (sepConj_mono (Entails.refl _) (cell_region _ u))
      (memRegion_merge _ _ off 8 rfl (by omega) (by omega))
  have s2 : memRegion a (off + 8) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ⊢
      memRegion a (off + 16) :=
    Entails.trans (sepConj_mono (Entails.refl _) (cell_region _ w))
      (memRegion_merge _ _ (off + 8) 8 rfl (by omega) (by omega))
  have s3 := memRegion_merge a (a + BitVec.ofNat 64 (off + 16)) (off + 16) k rfl (by omega)
    (by omega)
  refine Entails.trans (Entails.of_eq (Q := (((memRegion a off ∗ ((a + BitVec.ofNat 64 off) ↦₆₄ u)) ∗
      ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w)) ∗
      memRegion (a + BitVec.ofNat 64 (off + 16)) k)) (by ac_rfl)) ?_
  exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono s1 (Entails.refl _)) s2)
    (Entails.refl _)) s3

/-- `sat_stp` at a pair `a`, `a + 8`. -/
theorem stp_pair {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (hb : b = a + 8#64) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      (m.write64 a x).write64 (a + 8#64) y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  subst hb; exact sat_stp h x y

theorem ldp_pair {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (hb : b = a + 8#64) :
    m.canRead a 8 = true ∧ m.canRead (a + 8#64) 8 = true ∧ m.read64 a = u ∧
      m.read64 (a + 8#64) = w := by
  subst hb; exact sat_ldp h

/-! ## Callee-saved registers -/

theorem cs_regs {r r0 : BitVec 5 → BitVec 64}
    (h : r 19#5 = r0 19#5 ∧ r 20#5 = r0 20#5 ∧ r 21#5 = r0 21#5 ∧ r 22#5 = r0 22#5 ∧
      r 23#5 = r0 23#5 ∧ r 24#5 = r0 24#5 ∧ r 25#5 = r0 25#5 ∧ r 26#5 = r0 26#5 ∧
      r 27#5 = r0 27#5 ∧ r 28#5 = r0 28#5 ∧ r 29#5 = r0 29#5) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = r0 k := by
  intro k h1 h2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  obtain ⟨a, b, c, d, e, f, g, h, i, j', l⟩ := h
  interval_cases j <;> assumption

/-! ## The carry chain `adds; ccmp …, #2, lo; b.hi` -/

theorem hi_limit (a b lim : BitVec 64) :
    ConditionHolds .HI (if ConditionHolds .CC (AddWithCarry64 a b false).2 = true then
        (AddWithCarry64 (a + b) (~~~lim) true).2 else PState.ofBits4 0x2#4) =
      decide (lim.toNat < a.toNat + b.toNat) := by
  have ec : (AddWithCarry64 a b false).2.c = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
    have ha := a.isLt; have hb := b.isLt
    simp only [AddWithCarry64, BitVec.msb_eq_decide]
    simp [BitVec.toNat_setWidth, BitVec.toNat_add]
    omega
  have el := lim.isLt
  simp only [ConditionHolds.eq_def .CC, ec]
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [show ConditionHolds .HI (PState.ofBits4 0x2#4) = true by decide]
    symm; rw [decide_eq_true_eq]; omega
  · simp only [h, decide_false, Bool.not_false, if_true, hi_cmp]
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-! ## Fetch inside a relocation-free slice -/

def noRel (F len : Nat) : Bool :=
  opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)

theorem fseg {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (hr : noRel F (4 * W.length) = true)
    (i off : Nat) (w : BitVec 32) (ins : Instr) (hw : W[i]? = some w)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  exact fetch_slice hP hCL S i off hw hoff
    (relocAt_none_of_range hr (by omega) (by omega)) hd

/-! ## Fetch from a decoded segment -/

/-- `pc + off` for a branch to the block offset `t`. -/
theorem br_to (b off : BitVec 64) (k t : Nat) (h : BitVec.ofNat 64 k + off = BitVec.ofNat 64 t) :
    b + BitVec.ofNat 64 k + off = b + BitVec.ofNat 64 t := by
  rw [BitVec.add_assoc, h]

theorem mem_of_lookup {n : String} {o : Nat}
    (h : lookup n opensslDebianAesGcmAllText.symbols = some o) :
    n ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst := by
  have : ∀ l : List (String × Nat), lookup n l = some o → n ∈ l.map Prod.fst := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      obtain ⟨k, v⟩ := a
      intro h
      unfold lookup at h
      rw [List.find?_cons] at h
      split at h
      · rename_i e; simp only [beq_iff_eq] at e; simp [e]
      · exact List.mem_cons_of_mem _ (ih h)
  exact this _ h

/-- Start a run from the entry state as an abstract state. -/
theorem reach_entry {p : Program} {s0 : State} {Q : State → Prop} {a : BitVec 64} (h : s0.pc = a)
    (hr : Reach cpu p (mkS s0 a s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) Q) : Reach cpu p s0 Q := by
  subst h; exact hr

end AesGcm128.A

end
end

section
section
/-! # Code words of the functions proved by prover A -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

def W_aad : List (BitVec 32) :=
  [0xd503233f, 0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xaa0003f6, 0xa9435000, 0xb5000854,
   0xab020000, 0xaa0103f5, 0xaa0203f3, 0xd2e40001, 0xfa413002, 0x54000748, 0xb9417ec3, 0xf9001ac0,
   0x350004a3, 0xf9001bf7, 0xf27cee77, 0x54000120, 0xf940b6c4, 0xaa1503e2, 0xaa1703e3, 0x910182c1,
   0x910102c0, 0x8b1702b5, 0xcb170273, 0xd63f0080, 0x52800003, 0xb4000153, 0x2a1303e3, 0x910102c1,
   0x38746820, 0x38746aa2, 0x4a020000, 0x38346820, 0x91000694, 0xeb14027f, 0x54ffff41, 0xf9401bf7,
   0x52800000, 0xb9017ec3, 0xa94153f3, 0xa9425bf5, 0xa8c47bfd, 0xd50323bf, 0xd2800001, 0xd2800002,
   0xd2800003, 0xd2800004, 0xd2800010, 0xd2800011, 0xd65f03c0, 0xb4fffe62, 0x8b2342c0, 0x384016a1,
   0x11000463, 0xd1000673, 0x72000c63, 0x39410004, 0xfa401a64, 0x4a010084, 0x39010004, 0x54fffee1,
   0x35fffd03, 0xf940bac2, 0xf9001bf7, 0x910182c1, 0x910102c0, 0xd63f0040, 0x17ffffcc, 0x12800000,
   0x17ffffe2, 0x12800020, 0x17ffffe0, 0xd503201f, 0xd503201f, 0xd503201f]

theorem sl_aad : Slice 59528 W_aad := by unfold Slice W_aad; decide +kernel

end AesGcm128.A

end
end

section
section
/-! # `CRYPTO_gcm128_aad`: prologue and epilogue -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

theorem nr_aad : noRel 59528 (4 * W_aad.length) = true := by unfold noRel; decide +kernel

/-- The six saved cells of the frame at `T`. -/
def SavA (T : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 16#64) ↦₆₄ r 19#5) ∗
  ((T + 24#64) ↦₆₄ r 20#5) ∗ ((T + 32#64) ↦₆₄ r 21#5) ∗ ((T + 40#64) ↦₆₄ r 22#5)

theorem savA_region (T : BitVec 64) (r : BitVec 5 → BitVec 64) :
    SavA T r ∗ memRegion (T + 48#64) 16 ⊢ memRegion T 64 := by
  have e8 : T + 8#64 = T + BitVec.ofNat 64 (0 + 8) := rfl
  have h1 := uncarve_pair T (r 29#5) (r 30#5) 0 48 64 rfl (by omega)
  have h2 := uncarve_pair (T + 16#64) (r 19#5) (r 20#5) 0 32 48 rfl (by omega)
  have h3 := uncarve_pair (T + 32#64) (r 21#5) (r 22#5) 0 16 32 rfl (by omega)
  simp only [memRegion_zero, emp_sepConj, show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from
    fun a => BitVec.add_zero a, Nat.zero_add, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceOfNat] at h1 h2 h3
  unfold SavA
  refine Entails.trans (Entails.of_eq (Q := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗
    (((T + 16#64) ↦₆₄ r 19#5) ∗ ((T + 24#64) ↦₆₄ r 20#5) ∗
    (((T + 32#64) ↦₆₄ r 21#5) ∗ ((T + 40#64) ↦₆₄ r 22#5) ∗ memRegion (T + 48#64) 16)))
    (by simp only [sepConj_assoc])) ?_
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) h3)) h2))) h1

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

/-- Fetch of instruction `i` of `CRYPTO_gcm128_aad`. -/
theorem fa (i off : Nat) (w : BitVec 32) (ins : Instr) (hw : W_aad[i]? = some w)
    (hoff : off = 59528 + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  fseg hP hCL sl_aad nr_aad i off w ins hw hoff hd

end

/-- Instructions 0–6: the frame, `x22 = ctx`, `x0 = len.aad`, `x20 = len.msg`. -/
theorem aad_prologue {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp T : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {cb : List (BitVec 8)} {F : SepProp}
    (hT : T = sp - 64#64) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hcb : cb.length = 448)
    (hm : m ⊨ memRegion T 64 ∗ (r 0#5 ↦ₛ cb) ∗ F)
    (hcont : ∀ (m' : Memory) (x0 x20 : BitVec 64), (P pl ex).CodeLoaded m' →
      x0.toNat = uAt 8 cb 48 → x20.toNat = uAt 8 cb 56 →
      (m' ⊨ SavA T r ∗ memRegion (T + 48#64) 16 ∗ (r 0#5 ↦ₛ cb) ∗ F) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59556)
        (upd (upd (upd (upd r 29#5 T) 22#5 (r 0#5)) 0#5 x0) 20#5 x20) T ps m' v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59528) r sp ps m v) Q := by
  have hTal : T &&& 0b1111#64 = 0#64 := by rw [hT]; exact al16_sub _ 64 (by decide) (by decide) hal
  -- the three pairs
  obtain ⟨a, b, h1⟩ := carve_pair hm 0 48 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h1
  obtain ⟨c, d, h2⟩ := carve_pair (a := T + BitVec.ofNat 64 (0 + 16)) (n := 48)
    (F := ((T + BitVec.ofNat 64 0) ↦₆₄ a) ∗ ((T + BitVec.ofNat 64 (0 + 8)) ↦₆₄ b) ∗
      ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h1 (by ac_rfl)) 0 32 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h2
  obtain ⟨e, f, h3⟩ := carve_pair
    (a := T + BitVec.ofNat 64 (0 + 16) + BitVec.ofNat 64 (0 + 16)) (n := 32)
    (F := ((T + BitVec.ofNat 64 (0 + 16) + BitVec.ofNat 64 0) ↦₆₄ c) ∗
      ((T + BitVec.ofNat 64 (0 + 16) + BitVec.ofNat 64 (0 + 8)) ↦₆₄ d) ∗
      ((T + BitVec.ofNat 64 0) ↦₆₄ a) ∗ ((T + BitVec.ofNat 64 (0 + 8)) ↦₆₄ b) ∗ ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h2 (by ac_rfl)) 0 16 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h3
  simp only [show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from
    fun a => BitVec.add_zero a, Nat.zero_add, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceOfNat] at h3
  -- paciasp
  refine Reach.mk hrun (fa hP hCL 0 59528 _ (.hint 0x19#7) rfl (by decide) rfl) ?_
  rw [ex_hint, pc4]
  -- stp x29, x30, [sp, #-64]!
  have eT : sp + 0xffffffffffffffc0#64 = T := by rw [hT]; bv_omega
  have s1 := stp_pair (a := T) (b := T + 8#64) (u := a) (w := b)
    (F := memRegion (T + 48#64) 16 ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗
      ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗ ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h3 (by ac_rfl)) rfl (r 29#5) (r 30#5)
  refine Reach.mkC hrun hCL (fa hP hCL 1 _ _
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffc0#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eT]; exact s1.1)
    (by rw [eT]; exact s1.2.1), eT, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have h4 := s1.2.2
  -- add x29, sp, #0
  refine Reach.mk hrun (fa hP hCL1 2 _ _ (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) rfl
    (by decide) rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), show T + (0x000#12).zeroExtend 64 = T from BitVec.add_zero _, pc4]
  -- stp x19, x20, [sp, #16]
  have s2 := stp_pair (a := T + 16#64) (b := T + 24#64) (u := c) (w := d)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ memRegion (T + 48#64) 16 ∗
      ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h4 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (r 19#5) (r 20#5)
  refine Reach.mkC hrun hCL1 (fa hP hCL1 3 _ _
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s2.1 s2.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false]
  intro hCL2
  simp only [mkS_mem] at hCL2
  have h5 := s2.2.2
  -- stp x21, x22, [sp, #32]
  have s3 := stp_pair (a := T + 32#64) (b := T + 40#64) (u := e) (w := f)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ memRegion (T + 48#64) 16 ∗
      ((T + 16#64) ↦₆₄ r 19#5) ∗ ((T + 24#64) ↦₆₄ r 20#5) ∗ ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h5 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (r 21#5) (r 22#5)
  refine Reach.mkC hrun hCL2 (fa hP hCL2 4 _ _
    (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s3.1 s3.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false]
  intro hCL3
  simp only [mkS_mem] at hCL3
  have h6 := s3.2.2
  generalize hm3 : (((((m.write64 T (r 29#5)).write64 (T + 8#64) (r 30#5)).write64 (T + 16#64)
    (r 19#5)).write64 (T + 16#64 + 8#64) (r 20#5)).write64 (T + 32#64) (r 21#5)).write64
    (T + 32#64 + 8#64) (r 22#5) = m3 at h6 hCL3 ⊢
  -- mov x22, x0
  refine Reach.mk hrun (fa hP hCL3 5 _ _
    (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide)]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false]
  -- ldp x0, x20, [x0, #48]
  have hc : m3 ⊨ ((r 0#5) ↦ₛ cb) ∗ (SavA T r ∗ memRegion (T + 48#64) 16 ∗ F) :=
    Satisfies.of_eq h6 (by unfold SavA; simp only [sepConj_assoc]; ac_rfl)
  have rd := readable_of_rw hc
  have e48 : r 0#5 + 48#64 = r 0#5 + BitVec.ofNat 64 48 := rfl
  have e56 : r 0#5 + 48#64 + 8#64 = r 0#5 + BitVec.ofNat 64 56 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mk hrun (fa hP hCL3 6 _ _
    (.ldp .W64 false (.gpr 0#5) (.gpr 20#5) (.Offset (.gpr 0#5) 0x30#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false]
        rw [e48]; exact canRead_slice rd 48 8 (by omega))
    (by simp (config := { decide := true }) only [upd_apply, if_false]
        rw [e56]; exact canRead_slice rd 56 8 (by omega))]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false]
  rw [e56, e48]
  exact hcont m3 _ _ hCL3 (read64_uAt rd 48 (by omega)) (read64_uAt rd 56 (by omega))
    (Satisfies.of_eq hc (by ac_rfl))

/-- Instructions 42–52: restore and return; `x0` is kept. -/
theorem aad_epilogue {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r0 r : BitVec 5 → BitVec 64} {sp T : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {G : SepProp}
    (hT : T = sp - 64#64) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hm : m ⊨ SavA T r0 ∗ G)
    (h2328 : r 23#5 = r0 23#5 ∧ r 24#5 = r0 24#5 ∧ r 25#5 = r0 25#5 ∧ r 26#5 = r0 26#5 ∧
      r 27#5 = r0 27#5 ∧ r 28#5 = r0 28#5)
    (hcont : ∀ r' : BitVec 5 → BitVec 64, r' 0#5 = r 0#5 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = r0 k) →
      Reach cpu (P pl ex) (mkS s0 (r0 30#5) r' sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59696) r T ps m v) Q := by
  have hTal : T &&& 0b1111#64 = 0#64 := by rw [hT]; exact al16_sub _ 64 (by decide) (by decide) hal
  unfold SavA at hm
  simp only [sepConj_assoc] at hm
  have p1 := ldp_pair (a := T + 16#64) (b := T + 24#64) (u := r0 19#5) (w := r0 20#5)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗
      ((T + 40#64) ↦₆₄ r0 22#5) ∗ G) (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p2 := ldp_pair (a := T + 32#64) (b := T + 40#64) (u := r0 21#5) (w := r0 22#5)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 16#64) ↦₆₄ r0 19#5) ∗
      ((T + 24#64) ↦₆₄ r0 20#5) ∗ G) (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p3 := ldp_pair (a := T) (b := T + 8#64) (u := r0 29#5) (w := r0 30#5)
    (F := ((T + 16#64) ↦₆₄ r0 19#5) ∗ ((T + 24#64) ↦₆₄ r0 20#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗
      ((T + 40#64) ↦₆₄ r0 22#5) ∗ G) (Satisfies.of_eq hm (by ac_rfl)) rfl
  refine Reach.mk hrun (fa hP hCL 42 59696 _
    (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p1.1 p1.2.1, p1.2.2.1, p1.2.2.2, pc4]
  refine Reach.mk hrun (fa hP hCL 43 _ _
    (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p2.1 p2.2.1, p2.2.2.1, p2.2.2.2, pc4]
  refine Reach.mk hrun (fa hP hCL 44 _ _
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x40#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hTal p3.1 p3.2.1, p3.2.2.1, p3.2.2.2, pc4,
    show T + 0x40#64 = sp by rw [hT]; exact BitVec.sub_add_cancel _ _]
  refine Reach.mk hrun (fa hP hCL 45 _ _ (.hint 0x1d#7) rfl (by decide) rfl) ?_
  rw [ex_hint, pc4]
  refine zero_run hrun [1#5, 2#5, 3#5, 4#5, 16#5, 17#5] _ _ (fun j hj => ?_) (fun r' hr' => ?_)
  · have hj' : j < 6 := hj
    interval_cases j
    · exact ⟨by simp, fa hP hCL 46 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 47 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 48 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 49 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 50 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 51 _ _ _ rfl (by decide) rfl⟩
  refine Reach.mk hrun (fa hP hCL 52 _ _ (.ret (.gpr 30#5)) rfl (by decide) rfl) ?_
  rw [ex_ret]
  have e30 : r' 30#5 = r0 30#5 := by
    rw [hr' 30#5 (by decide)]; simp (config := { decide := true }) [upd_apply]
  rw [e30]
  refine hcont r' ?_ (cs_regs ?_)
  · rw [hr' 0#5 (by decide)]; simp (config := { decide := true }) [upd_apply]
  obtain ⟨a, b, c, d, e, f⟩ := h2328
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hr' _ (by decide)]; simp (config := { decide := true }) [upd_apply, a, b, c, d, e, f])

end AesGcm128.A

end
end

section
section
/-! Byte-string GHASH facts used by the representation `gcmRep`. -/

namespace AesGcmAll128

open AesGcmDebian AesGcmDebianAll Sp80038D Fips197

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

theorem blockOfBytes_bytesOfBlock (y : BitVec 128) : blockOfBytes (bytesOfBlock y) = y := by
  have h : bytesOfBlock y = [y.extractLsb' 120 8, y.extractLsb' 112 8, y.extractLsb' 104 8,
      y.extractLsb' 96 8, y.extractLsb' 88 8, y.extractLsb' 80 8, y.extractLsb' 72 8,
      y.extractLsb' 64 8, y.extractLsb' 56 8, y.extractLsb' 48 8, y.extractLsb' 40 8,
      y.extractLsb' 32 8, y.extractLsb' 24 8, y.extractLsb' 16 8, y.extractLsb' 8 8,
      y.extractLsb' 0 8] := rfl
  rw [h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

/-- Continuing GHASH from the hash of whole blocks `P` over `t` is the hash of `P ++ t`. -/
theorem ghashFrom_ghashBytes (H : BitVec 128) (P t : List (BitVec 8)) (hP : P.length % 16 = 0) :
    ghashFrom H (bytesOfBlock (ghashBytes H P)) t = bytesOfBlock (ghashBytes H (P ++ t)) := by
  have e : ghashFrom H (bytesOfBlock (ghashBytes H P)) t =
      bytesOfBlock (((chunks16 t).map blockOfBytes).foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H)
        (blockOfBytes (bytesOfBlock (ghashBytes H P)))) := rfl
  rw [e, blockOfBytes_bytesOfBlock]
  unfold ghashBytes ghash
  rw [chunks16_append P t (P.length / 16) (by omega), List.map_append, List.foldl_append]

theorem uAt_congr (n : Nat) (a b : List (BitVec 8)) (off : Nat)
    (h : ∀ i, i < n → a.getD (off + i) 0 = b.getD (off + i) 0) : uAt n a off = uAt n b off := by
  unfold uAt
  have : ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + (a.getD (off + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (b.getD (off + i) 0).toNat) 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      simp only [List.foldr_cons]
      rw [ih (fun i hi => hx i (List.mem_cons_of_mem _ hi)), h x (hx x List.mem_cons_self)]
  exact this _ (fun i hi => List.mem_range.mp hi)

/-- Two byte strings of one length that agree on `[off, off + n)` have the same slice there. -/
theorem slice_congr (n off : Nat) (a b : List (BitVec 8)) (hl : a.length = b.length)
    (h : ∀ i, i < n → a.getD (off + i) 0 = b.getD (off + i) 0) :
    (a.drop off).take n = (b.drop off).take n := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    have hi : i < n := by simp at h1; omega
    have ha : off + i < a.length := by simp at h1; omega
    have := h i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem (hl ▸ ha : off + i < b.length)] using this

end AesGcmAll128

end
end

section
section
/-! # The AAD accumulator `aadXi`, byte by byte -/

set_option autoImplicit false

namespace AesGcm128.A

open AesGcmDebianAll AesGcmDebian Sp80038D Fips197

theorem bytesOfBlock_length (v : BitVec 128) : (bytesOfBlock v).length = 16 := by
  simp [bytesOfBlock]

theorem aadXi_length (H : BitVec 128) (A : List (BitVec 8)) : (aadXi H A).length = 16 := by
  simp only [aadXi, Fips197.xorBytes, List.length_zipWith, bytesOfBlock_length, List.length_append,
    List.length_drop, List.length_take, List.length_replicate]
  omega

/-- `aadXi` of whole blocks `P` followed by fewer than 16 bytes `t`. -/
theorem aadXi_split (H : BitVec 128) (P t : List (BitVec 8)) (hP : P.length % 16 = 0)
    (ht : t.length < 16) :
    aadXi H (P ++ t) = Fips197.xorBytes (bytesOfBlock (ghashBytes H P))
      (t ++ List.replicate (16 - t.length) 0) := by
  have e1 : 16 * ((P ++ t).length / 16) = P.length := by
    rw [List.length_append]; omega
  have e2 : (P ++ t).length % 16 = t.length := by rw [List.length_append]; omega
  unfold aadXi
  rw [e1, e2, List.take_left, List.drop_left]

theorem aadXi_aligned (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 = 0) :
    aadXi H A = bytesOfBlock (ghashBytes H A) := by
  have := aadXi_split H A [] h (by simp)
  rw [List.append_nil] at this
  rw [this]
  apply List.ext_getElem
  · simp [Fips197.xorBytes, bytesOfBlock_length]
  · intro i h1 h2
    simp only [Fips197.xorBytes, List.getElem_zipWith, List.nil_append]
    rw [List.getElem_replicate]
    exact BitVec.xor_zero

theorem split_blocks (A : List (BitVec 8)) :
    ∃ P t : List (BitVec 8), A = P ++ t ∧ P.length % 16 = 0 ∧ t.length = A.length % 16 :=
  ⟨A.take (16 * (A.length / 16)), A.drop (16 * (A.length / 16)),
    (List.take_append_drop _ _).symm, by rw [List.length_take]; omega,
    by rw [List.length_drop]; omega⟩

/-- XOR of `b` into byte `r = |A| % 16` of `xi`. -/
def xorAt (xi : List (BitVec 8)) (r : Nat) (b : BitVec 8) : List (BitVec 8) :=
  xi.set r (xi.getD r 0 ^^^ b)

theorem xorAt_length (xi : List (BitVec 8)) (r : Nat) (b : BitVec 8) :
    (xorAt xi r b).length = xi.length := by simp [xorAt]

theorem xor_snoc (B t : List (BitVec 8)) (b : BitVec 8) (hB : B.length = 16) (ht : t.length < 16) :
    xorAt (Fips197.xorBytes B (t ++ List.replicate (16 - t.length) 0)) t.length b =
      Fips197.xorBytes B (t ++ [b] ++ List.replicate (15 - t.length) 0) := by
  apply List.ext_getElem
  · simp [xorAt, Fips197.xorBytes, hB]; omega
  · intro i h1 h2
    have hi : i < 16 := by simp [Fips197.xorBytes, hB] at h2; omega
    have hr : (Fips197.xorBytes B (t ++ List.replicate (16 - t.length) 0)).getD t.length 0 =
        B[t.length]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        simp [Fips197.xorBytes, hB]; omega)]
      simp [Fips197.xorBytes]
    simp only [xorAt, List.getElem_set]
    split
    · rename_i h
      subst h
      rw [hr]
      simp [Fips197.xorBytes, List.getElem_append]
    · rename_i h
      simp only [Fips197.xorBytes, List.getElem_zipWith]
      congr 1
      by_cases h3 : i < t.length
      · rw [List.getElem_append_left h3,
          List.getElem_append_left (by simp; omega), List.getElem_append_left h3]
      · rw [List.getElem_append_right (by omega),
          List.getElem_append_right (by simp; omega)]
        simp

/-- A byte absorbed inside a block. -/
theorem aadXi_snoc (H : BitVec 128) (A : List (BitVec 8)) (b : BitVec 8) (h : A.length % 16 < 15) :
    xorAt (aadXi H A) (A.length % 16) b = aadXi H (A ++ [b]) := by
  obtain ⟨P, t, rfl, hP, ht⟩ := split_blocks A
  have ht' : t.length < 15 := by omega
  rw [← ht, aadXi_split H P t hP (by omega), List.append_assoc,
    aadXi_split H P (t ++ [b]) hP (by simp; omega),
    xor_snoc _ _ _ (bytesOfBlock_length _) (by omega),
    show 16 - (t ++ [b]).length = 15 - t.length by
      rw [List.length_append, List.length_singleton]; omega]

theorem blockOfBytes_xor (a b : List (BitVec 8)) (h : a.length = b.length) :
    blockOfBytes (Fips197.xorBytes a b) = blockOfBytes a ^^^ blockOfBytes b := by
  have step : ∀ (x y : BitVec 128) (u w : BitVec 8),
      ((x ^^^ y) <<< 8) ||| (u ^^^ w).setWidth 128 =
        ((x <<< 8) ||| u.setWidth 128) ^^^ ((y <<< 8) ||| w.setWidth 128) := by
    intro x y u w
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · simp [h8, hi]
    · simp [h8, hi, BitVec.getLsbD_of_ge u i (by omega), BitVec.getLsbD_of_ge w i (by omega)]
  have gen : ∀ (a b : List (BitVec 8)), a.length = b.length → ∀ x y : BitVec 128,
      (Fips197.xorBytes a b).foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128)
          (x ^^^ y) =
        a.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) x ^^^
          b.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) y := by
    intro a
    induction a with
    | nil =>
      intro b h x y
      cases b with
      | nil => rfl
      | cons _ _ => simp at h
    | cons u a ih =>
      intro b h x y
      cases b with
      | nil => simp at h
      | cons w b =>
        simp only [Fips197.xorBytes, List.zipWith_cons_cons, List.foldl_cons] at ih ⊢
        rw [step]
        exact ih b (by simpa using h) _ _
  have := gen a b h 0 0
  rwa [BitVec.xor_self] at this

theorem ghashBytes_snoc_block (H : BitVec 128) (P blk : List (BitVec 8)) (hP : P.length % 16 = 0)
    (hb : blk.length = 16) :
    ghashBytes H (P ++ blk) = Sp80038D.mul (ghashBytes H P ^^^ blockOfBytes blk) H := by
  have h1 : chunks16 blk = [blk] := by
    unfold chunks16
    rw [hb]
    simp [List.take_of_length_le (show blk.length ≤ 16 by omega)]
  unfold ghashBytes ghash
  rw [AesGcmAll128.chunks16_append P blk (P.length / 16) (by omega), h1, List.map_append, List.foldl_append]
  rfl

/-- The byte that completes a block, followed by the multiplication by `H`. -/
theorem aadXi_block (H : BitVec 128) (A : List (BitVec 8)) (b : BitVec 8) (h : A.length % 16 = 15) :
    bytesOfBlock (Sp80038D.mul (blockOfBytes (xorAt (aadXi H A) 15 b)) H) = aadXi H (A ++ [b]) := by
  obtain ⟨P, t, rfl, hP, ht⟩ := split_blocks A
  have ht' : t.length = 15 := by omega
  have e : xorAt (aadXi H (P ++ t)) 15 b =
      Fips197.xorBytes (bytesOfBlock (ghashBytes H P)) (t ++ [b]) := by
    rw [← ht', aadXi_split H P t hP (by omega),
      xor_snoc _ _ _ (bytesOfBlock_length _) (by omega), ht']
    simp
  have hl : (t ++ [b]).length = 16 := by simp [ht']
  rw [e, blockOfBytes_xor _ _ (by rw [bytesOfBlock_length, hl]),
    AesGcmAll128.blockOfBytes_bytesOfBlock, ← ghashBytes_snoc_block H P _ hP hl, List.append_assoc,
    aadXi_aligned H (P ++ (t ++ [b])) (by rw [List.length_append, hl]; omega)]

/-- Whole blocks absorbed at a block boundary. -/
theorem aadXi_blocks (H : BitVec 128) (A W : List (BitVec 8)) (hA : A.length % 16 = 0)
    (hW : W.length % 16 = 0) : ghashFrom H (aadXi H A) W = aadXi H (A ++ W) := by
  rw [aadXi_aligned H A hA, AesGcmAll128.ghashFrom_ghashBytes H A W hA,
    aadXi_aligned H (A ++ W) (by rw [List.length_append]; omega)]

end AesGcm128.A

end
end

section
section
/-! # The bound `UserSpace.within` through separating conjunctions and the stack region

A callee's precondition is stated under `UserSpace.within`, which bounds the heap of the
precondition below `2^48`. A caller that owns the buffers inside its own `within` assertion keeps the
bound by splitting it with the conjunction (`within_split`, `within_merge`), and recovers it for a
region it has written to from the region's range (`memRegion_within`). -/

set_option autoImplicit false

namespace AesGcmAllArm

open Arm64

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

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1

end AesGcmAllArm

end
end

section
section
/-! # Bounded assertions: the `UserSpace.within` side of a call

A callee's precondition is stated under `UserSpace.within`. `Bnd P` says every heap satisfying `P` has
all its bytes below `2^48`; it is closed under `∗` and holds for owned bytes in a `UserSpace.Range`.
`within_pre` turns `P ∗ F` and `Bnd P` into `within P ∗ F`. At a function entry, `Rng_of_within`
recovers the `Range` of an owned block from `within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

open AesGcmAllArm in
/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact AesGcmAllArm.heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_pure (p : Prop) : Bnd ⌜p⌝ := by
  intro h hh
  rw [hh.1]; exact AesGcmAllArm.heapOk_empty

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact AesGcmAllArm.heapOk_empty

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

theorem heapOk_singletonRO (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singletonRO a b) := by
  intro x hx
  simp only [Heap.singletonRO] at hx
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

theorem Bnd_bytesRO : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ᵣ bs)
  | [], a, _ => by
    unfold pointsToBytesRO; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytesRO
    refine Bnd_sep ?_ (Bnd_bytesRO bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singletonRO a b := hx
      rw [this]
      exact heapOk_singletonRO _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem Bnd_bytes' : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (0 < bs.length → UserSpace.Range a bs.length) → Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => Bnd_bytes _ a (h (by simp))

theorem Bnd_bytesIn' (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8))
    (h : 0 < bs.length → UserSpace.Range a bs.length) : Bnd (bytesIn ro a bs) := by
  unfold bytesIn; cases ro
  · exact Bnd_bytes' bs a h
  · cases bs with
    | nil => unfold pointsToBytesRO; exact Bnd_emp
    | cons b bs => exact Bnd_bytesRO _ a (h (by simp))

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (AesGcmAllArm.within_elim X)

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (AesGcmAllArm.within_split P Q)
  exact Satisfies.of_eq this (by ac_rfl)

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

theorem bytesRO_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ᵣ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytesRO at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singletonRO a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singletonRO]
    · have := bytesRO_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp

/-- The `Range` of an owned block, from `within`. -/
theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

theorem rng_bytesIn {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (bytesIn ro a bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  unfold bytesIn at h
  cases ro
  · exact rng_bytes h hn
  · obtain ⟨h0, hh, hm⟩ := h
    obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
    exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

theorem within_pure {p : Prop} {R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within ⌜p⌝ ∗ R) :
    p ∧ m ⊨ R := by
  have := unwithin h
  rw [sat_pure_sep] at this
  exact this

theorem within_exists {α : Type} {P : α → SepProp} {R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (∃∗ x, P x) ∗ R) : ∃ x, m ⊨ UserSpace.within (P x) ∗ R := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hp
  exact ⟨x, _, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hx, hok⟩, hf⟩, hm⟩


theorem sepAll_cons (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem Bnd_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    (h : ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length) :
    Bnd (sepAll (l.map fun d => g d ↦ᵣ f d)) := by
  induction l with
  | nil => simp only [List.map_nil, sepAll]; exact Bnd_emp
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons]
    refine Bnd_sep ?_ (ih fun e he => h e (List.mem_cons_of_mem _ he))
    cases hf : f d with
    | nil => simp only [pointsToBytesRO]; exact Bnd_emp
    | cons b bs =>
      refine Bnd_bytesRO _ _ ?_
      have := h d (List.mem_cons_self) (by rw [hf]; simp)
      rwa [hf] at this

theorem rng_bytesRO {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ᵣ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (sepAll (l.map fun d => g d ↦ᵣ f d)) ∗ F) :
    ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length := by
  induction l generalizing F with
  | nil => intro d hd; simp at hd
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons] at h
    have h2 := within_split' h
    intro e he hl
    rcases List.mem_cons.mp he with rfl | he
    · exact rng_bytesRO (Satisfies.of_eq h2 rfl) hl
    · exact ih (F := (UserSpace.within (g d ↦ᵣ f d)) ∗ F)
        (Satisfies.of_eq h2 (by ac_rfl)) e he hl

/-- The read-only data of the library is below `2^48`, from `within` at an entry. -/
theorem bnd_roData {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (roData pl) ∗ F) : Bnd (roData pl) := by
  unfold roData at *
  exact Bnd_sepAll_map _ _ _ (rng_sepAll_map _ _ _ h)


/-- `publicOk_of` that keeps `UserSpace.within` in the entry hypothesis. -/
theorem publicOk_ofW {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmAllLib.exports)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    publicOk name spec := by
  refine ⟨hexp, hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost
    (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩


end AesGcmAll128.B

end
end

section
section
set_option autoImplicit false
namespace AesGcmAllGcm128Frozen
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

end AesGcmAllGcm128Frozen

end
end

section
section
/-! The capabilities this proof assumes of the CPU, as an instance, so that the gate of every executed
instruction is discharged from `CpuHas`. -/

set_option autoImplicit false

namespace AesGcmDebianAll.V8Key

open Arm64 AesGcmAllFw

end AesGcmDebianAll.V8Key

end
end

section
section
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.V8Key

open AesGcmDebian.Fips197

/-! ## Register operations on byte lists -/

end AesGcmDebianAll.V8Key

end
end

section
section
/-! # The calls of `CRYPTO_gcm128_init`: the block function and the `Htable` initialisation

`call_blk` encrypts the zero block at `ctx + 80` in place with the block function of the
configuration; `call_ginit` runs the `Htable` initialisation of the configuration. Both take the
`UserSpace.Range`s of what they pass and `Bnd (roData pl)` (from `B_Within`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open AesGcmDebian hiding publicOk internalOk withData EnvOk gotDirect
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
open AesGcmAll128.B

/-- The number of `Htable` bytes the implementation writes. -/
def htLenI (pm : Bool) : Nat := if pm then 192 else 256

/-- The `Htable` the implementation writes. -/
def htabI (pm : Bool) (H : BitVec 128) : List (BitVec 8) := if pm then htable H else htable4 H

theorem htabI_length (pm : Bool) (H : BitVec 128) : (htabI pm H).length = htLenI pm := by
  cases pm <;> rfl

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {sb : State}
  {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c : BitVec 64} {F : SepProp}

end


def gmultNameI (pm : Bool) : String :=
  if pm then "gcm_gmult_v8" else "gcm_gmult_4bit [libcrypto_lib_gcm128]"
def ghashNameI (pm : Bool) : String :=
  if pm then "gcm_ghash_v8" else "gcm_ghash_4bit [libcrypto_lib_gcm128]"

theorem fnI_gmult_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_v8" = pl.base + BitVec.ofNat 64 14256 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fnI_ghash_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8" = pl.base + BitVec.ofNat 64 14368 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fnI_gmult_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 58176 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fnI_ghash_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 58432 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)

end AesGcm128.A

end
end

section
section
/-! # The GHASH calls of `CRYPTO_gcm128_aad` for every configuration

`call_gmx` multiplies `Xi` by `H` and `call_ghx` absorbs whole blocks of the input, through the
function the configuration `pm` selects, with `Xi` and `Htable` as separate pieces (unlike
`B_Calls`, which takes the whole context). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open AesGcmDebian hiding publicOk internalOk withData EnvOk gotDirect
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
open AesGcmAll128.B

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {sb : State} {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} {F : SepProp}
  {X Ht : BitVec 64}

theorem call_gmx (hE : EnvOk pl ex) {pm : Bool} (hcpu : pm = true → ReqPmull cpu)
    {H : BitVec 128} {xi : List (BitVec 8)}
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm))
    (h0 : r 0#5 = X) (h1 : r 1#5 = Ht)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hxi : xi.length = 16) (hrx : UserSpace.Range X 16) (hrt : UserSpace.Range Ht (htLenI pm))
    (hro : Bnd (roData pl))
    (hm : m ⊨ (X ↦ₛ xi) ∗ (Ht ↦ₛ htabI pm H) ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (X ↦ₛ bytesOfBlock (mul (blockOfBytes xi) H)) ∗ (Ht ↦ₛ htabI pm H) ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = X := h0
  have e1 : (mkS sb tgt r sp ps m v).readReg64 .x1 = Ht := h1
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => AesGcmAllGcm128Frozen.steps_cl h _ hCL
  cases pm with
  | true =>
    have hrq := hcpu rfl
    refine call_internal (cpu := cpu) (false, H, xi) publicOk_gcm_gmult_v8.2 hE
      (off := 0x37b0) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnI_gmult_v8 pl)) F hrun hal hCL hpc
      ?_ ?_
    · simp only [onCpu, withPure, AesGcmDebian.gmultSpec, e0, e1, bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro)))
        · rw [hxi]; exact hrx
        · rw [show (htable H).length = 192 from rfl]; exact hrt
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hxi, ?_⟩
        exact Satisfies.of_eq hm (by simp only [htabI, if_true] <;> try ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, AesGcmDebian.gmultSpec, e0, e1, bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc] at hpost
      exact Satisfies.of_eq hpost (by simp only [htabI, if_true] <;> try ac_rfl)
  | false =>
    refine call_internal (cpu := cpu) (false, H, xi) internalOk_gcm_gmult_4bit hE
      (off := 0xe340) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnI_gmult_4 pl)) F hrun hal hCL hpc
      ?_ ?_
    · simp only [gmult4Spec, e0, e1, bytesIn, Bool.false_eq_true, if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro))
        · rw [hxi]; exact hrx
        · rw [show (htable4 H).length = 256 from rfl]; exact hrt
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hxi, ?_⟩
        exact Satisfies.of_eq hm (by simp only [htabI, Bool.false_eq_true, if_false] <;> try ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [gmult4Spec, e0, e1, bytesIn, Bool.false_eq_true, if_false, sepConj_assoc] at hpost
      exact Satisfies.of_eq hpost (by simp only [htabI, Bool.false_eq_true, if_false] <;> try ac_rfl)

theorem call_ghx (hE : EnvOk pl ex) {pm : Bool} (hcpu : pm = true → ReqPmull cpu)
    {H : BitVec 128} {xi inp : List (BitVec 8)} {roI : Bool} {I : BitVec 64}
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm))
    (h0 : r 0#5 = X) (h1 : r 1#5 = Ht) (h2 : r 2#5 = I) (h3 : (r 3#5).toNat = inp.length)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hxi : xi.length = 16) (hn1 : 16 ≤ inp.length) (hn2 : inp.length % 16 = 0)
    (hrx : UserSpace.Range X 16) (hrt : UserSpace.Range Ht (htLenI pm))
    (hri : 0 < inp.length → UserSpace.Range I inp.length)
    (hro : Bnd (roData pl))
    (hm : m ⊨ (X ↦ₛ xi) ∗ (Ht ↦ₛ htabI pm H) ∗ bytesIn roI I inp ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (X ↦ₛ ghashFrom H xi inp) ∗ (Ht ↦ₛ htabI pm H) ∗ bytesIn roI I inp ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = X := h0
  have e1 : (mkS sb tgt r sp ps m v).readReg64 .x1 = Ht := h1
  have e2 : (mkS sb tgt r sp ps m v).readReg64 .x2 = I := h2
  have e3 : (mkS sb tgt r sp ps m v).readReg64 .x3 = r 3#5 := rfl
  have bf : ∀ (a : BitVec 64) (bs : List (BitVec 8)), bytesIn false a bs = (a ↦ₛ bs) := by
    intro a bs; simp [bytesIn]
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => AesGcmAllGcm128Frozen.steps_cl h _ hCL
  have hpure : xi.length = 16 ∧ (r 3#5).toNat = inp.length ∧ 16 ≤ inp.length ∧
      inp.length % 16 = 0 := ⟨hxi, h3, hn1, hn2⟩
  cases pm with
  | true =>
    have hrq := hcpu rfl
    refine call_internal (cpu := cpu) (false, roI, H, xi, inp) publicOk_gcm_ghash_v8.2 hE
      (off := 0x3820) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnI_ghash_v8 pl)) F hrun hal hCL hpc
      ?_ ?_
    · simp only [onCpu, withPure, AesGcmDebian.ghashSpec, e0, e1, e2, e3, bf, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytesIn' _ _ _ fun hn => ?_) hro))))
        · rw [hxi]; exact hrx
        · rw [show (htable H).length = 192 from rfl]; exact hrt
        · exact hri hn
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hpure, ?_⟩
        exact Satisfies.of_eq hm (by simp only [htabI, if_true] <;> try ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, AesGcmDebian.ghashSpec, e0, e1, e2, bf, sepConj_assoc] at hpost
      exact Satisfies.of_eq hpost (by simp only [htabI, if_true] <;> try ac_rfl)
  | false =>
    refine call_internal (cpu := cpu) (false, roI, H, xi, inp) internalOk_gcm_ghash_4bit hE
      (off := 0xe440) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnI_ghash_4 pl)) F hrun hal hCL hpc
      ?_ ?_
    · simp only [ghash4Spec, e0, e1, e2, e3, bf, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytesIn' _ _ _ fun hn => ?_) hro)))
        · rw [hxi]; exact hrx
        · rw [show (htable4 H).length = 256 from rfl]; exact hrt
        · exact hri hn
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hpure, ?_⟩
        exact Satisfies.of_eq hm (by simp only [htabI, Bool.false_eq_true, if_false] <;> try ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [ghash4Spec, e0, e1, e2, bf, sepConj_assoc] at hpost
      exact Satisfies.of_eq hpost (by simp only [htabI, Bool.false_eq_true, if_false] <;> try ac_rfl)

end

end AesGcm128.A

end
end

section
section
/-! # `CRYPTO_gcm128_aad` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcm128.A

open AesGcmDebian hiding publicOk internalOk withData EnvOk gotDirect
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll Sp80038D Fips197
open AesGcmAll128.B
variable {cpu : Arm64.V2.Cpu}

/-- The data of one run. -/
structure Run where
  cfg : GcmCfg
  pl : Placement
  ex : String → Option (State → State)
  s0 : State
  R : SepProp
  kp : BitVec 64
  key : List (BitVec 8)
  iv : List (BitVec 8)
  A : List (BitVec 8)
  ro : Bool
  a : List (BitVec 8)
  cb : List (BitVec 8)

namespace Run
variable (g : Run)
abbrev r0 : BitVec 5 → BitVec 64 := g.s0.regs.regs
abbrev c : BitVec 64 := g.s0.regs.regs 0#5
abbrev p : BitVec 64 := g.s0.regs.regs 1#5
abbrev T : BitVec 64 := g.s0.sp - 64#64
abbrev H : BitVec 128 := hashKey g.key
abbrev pm : Bool := g.cfg.pmull
abbrev hl : Nat := htLenI g.cfg.pmull
abbrev ht : List (BitVec 8) := htabI g.cfg.pmull g.H
abbrev ta : BitVec 64 := g.c + 96#64 + BitVec.ofNat 64 (htLenI g.cfg.pmull)
abbrev tl : List (BitVec 8) :=
  (g.cb.drop (96 + htLenI g.cfg.pmull)).take (264 - htLenI g.cfg.pmull)
abbrev gh : BitVec 64 := opensslDebianAesGcmAllLib.fnAddr g.pl (ghashNameI g.cfg.pmull)
abbrev gm : BitVec 64 := opensslDebianAesGcmAllLib.fnAddr g.pl (gmultNameI g.cfg.pmull)
abbrev D : SepProp := roData g.pl
/-- The context bytes, with `len.aad = L`, `Xi = xi` and the bytes `a4` of `ares`. -/
def Ctx (L : BitVec 64) (xi a4 : List (BitVec 8)) : SepProp :=
  (g.c ↦ₛ g.cb.take 48) ∗ ((g.c + 48#64) ↦₆₄ L) ∗ ((g.c + 56#64) ↦ₛ (g.cb.drop 56).take 8) ∗
  ((g.c + 64#64) ↦ₛ xi) ∗ ((g.c + 80#64) ↦ₛ (g.cb.drop 80).take 16) ∗
  ((g.c + 96#64) ↦ₛ g.ht) ∗ (g.ta ↦ₛ g.tl) ∗
  ((g.c + 360#64) ↦₆₄ g.gh) ∗ ((g.c + 368#64) ↦₆₄ g.gm) ∗
  ((g.c + 376#64) ↦ₛ (g.cb.drop 376).take 4) ∗ ((g.c + 380#64) ↦ₛ a4) ∗
  ((g.c + 384#64) ↦ₛ g.cb.drop 384)
/-- Everything but the context. -/
def Out (s7 : BitVec 64) : SepProp :=
  SavA g.T g.r0 ∗ ((g.T + 48#64) ↦₆₄ s7) ∗ (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ∗
  bytesIn g.ro g.p g.a ∗ g.R
def Mem (m : Memory) (L : BitVec 64) (xi a4 : List (BitVec 8)) (s7 : BitVec 64) : Prop :=
  m ⊨ g.Ctx L xi a4 ∗ g.D ∗ g.Out s7
def Fin (cpu : Arm64.V2.Cpu) (sf : State) : Prop :=
  Done g.pl (AesGcmDebianAll.gcmAadSpec 64 gcmRepAll cpu g.pl) (g.cfg, g.kp, g.key, g.iv, g.A, g.ro, g.a) g.R g.s0 sf
/-- The registers kept throughout: `x20`'s partners. -/
structure Regs (r : BitVec 5 → BitVec 64) : Prop where
  r22 : r 22#5 = g.c
  hi : r 24#5 = g.r0 24#5 ∧ r 25#5 = g.r0 25#5 ∧ r 26#5 = g.r0 26#5 ∧ r 27#5 = g.r0 27#5 ∧
    r 28#5 = g.r0 28#5
def VK (v : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (v k).truncate 64 = (g.s0.vregs.regs k).truncate 64
end Run

structure Hyp (cpu : Arm64.V2.Cpu) (g : Run) : Prop where
  env : AesGcmDebianAll.EnvOk g.pl g.ex
  cb : g.cb.length = 448
  rep : gcmRepAll g.cfg g.pl g.c g.kp g.cb ⟨g.key, some g.iv, g.A, none⟩
  hcfg : CfgCpu cpu g.cfg
  rc : UserSpace.Range g.c 448
  hbro : Bnd (roData g.pl)
  ri : 0 < g.a.length → UserSpace.Range g.p g.a.length
  len : (g.s0.regs.regs 2#5).toNat = g.a.length
  lim : g.A.length + g.a.length ≤ 2 ^ 61
  al : g.s0.sp &&& 0b1111#64 = 0#64
  run : g.s0.status = .Running

namespace Run
variable {g : Run}

theorem Regs.upd {r : BitVec 5 → BitVec 64} (h : g.Regs r) (j : BitVec 5) (y : BitVec 64)
    (hj : j.toNat < 22 ∨ j = 23#5 ∨ j = 29#5 ∨ j = 30#5) : g.Regs (AesGcmAllFw.upd r j y) := by
  have ne : ∀ k : BitVec 5, (k = 22#5 ∨ k = 24#5 ∨ k = 25#5 ∨ k = 26#5 ∨ k = 27#5 ∨ k = 28#5) →
      k ≠ j := by
    intro k hk e
    subst e
    rcases hk with h | h | h | h | h | h <;> subst h <;> simp at hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [upd_ne _ _ (ne _ (by decide))]; exact h.r22
  · rw [upd_ne _ _ (ne _ (by decide))]; exact h.hi.1
  · rw [upd_ne _ _ (ne _ (by decide))]; exact h.hi.2.1
  · rw [upd_ne _ _ (ne _ (by decide))]; exact h.hi.2.2.1
  · rw [upd_ne _ _ (ne _ (by decide))]; exact h.hi.2.2.2.1
  · rw [upd_ne _ _ (ne _ (by decide))]; exact h.hi.2.2.2.2

theorem Regs.kept {r : BitVec 5 → BitVec 64} (h : g.Regs r) {sf : State} (k : KeptRegs sf r) :
    g.Regs sf.regs.regs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k _ (by decide) (by decide)]; exact h.r22
  · rw [k _ (by decide) (by decide)]; exact h.hi.1
  · rw [k _ (by decide) (by decide)]; exact h.hi.2.1
  · rw [k _ (by decide) (by decide)]; exact h.hi.2.2.1
  · rw [k _ (by decide) (by decide)]; exact h.hi.2.2.2.1
  · rw [k _ (by decide) (by decide)]; exact h.hi.2.2.2.2

theorem VK.kept {v : BitVec 5 → BitVec 128} (h : g.VK v) {sf : State}
    (k : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (v k).truncate 64) : g.VK sf.vregs.regs :=
  fun j a b => (k j a b).trans (h j a b)

end Run

theorem Hyp.Tal {g : Run} (h : Hyp cpu g) : g.T &&& 0b1111#64 = 0#64 :=
  al16_sub _ 64 (by decide) (by decide) h.al

/-! ## Memory accesses -/

theorem htLenI_le (pm : Bool) : htLenI pm ≤ 256 := by cases pm <;> decide

theorem ghashRep_iff (pl : Placement) (pm : Bool) (H : BitVec 128) (cb : List (BitVec 8)) :
    GhashRep pl pm H cb ↔ ((cb.drop 96).take (htLenI pm) = htabI pm H ∧
      uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm)).toNat ∧
      uAt 8 cb 368 = (opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm)).toNat) := by
  cases pm <;> exact Iff.rfl

theorem ctx_pieces' (hl : Nat) (hl1 : hl ≤ 256) (c : BitVec 64) (cb HT : List (BitVec 8))
    (gh gm : BitVec 64) (hcb : cb.length = 448) (hHT : HT.length = hl)
    (h96 : (cb.drop 96).take hl = HT) (e360 : (cb.drop 360).take 8 = unpack64 gh)
    (e368 : (cb.drop 368).take 8 = unpack64 gm) (L : BitVec 64) (xi a4 : List (BitVec 8))
    (hx : xi.length = 16) (ha : a4.length = 4) :
    (c ↦ₛ (cb.take 48 ++ (unpack64 L ++ ((cb.drop 56).take 8 ++ (xi ++
      ((cb.drop 80).take 300 ++ (a4 ++ cb.drop 384))))))) =
    (c ↦ₛ cb.take 48) ∗ ((c + 48#64) ↦₆₄ L) ∗ ((c + 56#64) ↦ₛ (cb.drop 56).take 8) ∗
      ((c + 64#64) ↦ₛ xi) ∗ ((c + 80#64) ↦ₛ (cb.drop 80).take 16) ∗ ((c + 96#64) ↦ₛ HT) ∗
      ((c + 96#64 + BitVec.ofNat 64 hl) ↦ₛ (cb.drop (96 + hl)).take (264 - hl)) ∗
      ((c + 360#64) ↦₆₄ gh) ∗ ((c + 368#64) ↦₆₄ gm) ∗ ((c + 376#64) ↦ₛ (cb.drop 376).take 4) ∗
      ((c + 380#64) ↦ₛ a4) ∗ ((c + 384#64) ↦ₛ cb.drop 384) := by
  have step : ∀ (n k : Nat), (cb.drop n).take k ++ (cb.drop (n + k)).take (380 - (n + k)) =
      (cb.drop n).take (k + (380 - (n + k))) := by
    intro n k
    rw [List.take_add, List.drop_drop]
  have e300 : (cb.drop 80).take 300 = (cb.drop 80).take 16 ++ (HT ++
      ((cb.drop (96 + hl)).take (264 - hl) ++ (unpack64 gh ++ (unpack64 gm ++
      (cb.drop 376).take 4)))) := by
    rw [← h96, ← e360, ← e368]
    have s1 := step 368 8
    have s2 := step 360 8
    have s3 := step (96 + hl) (264 - hl)
    have s4 := step 96 hl
    have s5 := step 80 16
    rw [show 96 + hl + (264 - hl) = 360 by omega] at s3
    rw [show 380 - (96 + hl) = 264 - hl + (380 - 360) by omega] at s4
    simp only [Nat.reduceAdd, Nat.reduceSub] at s1 s2 s3 s4 s5
    rw [s1, s2, s3, s4, show hl + (264 - hl + 20) = 284 by omega, s5]
  have l1 : (cb.take 48).length = 48 := by simp [hcb]
  have l2 : ((cb.drop 56).take 8).length = 8 := by simp [hcb]
  have l3 : ((cb.drop 80).take 16).length = 16 := by simp [hcb]
  have l4 : ((cb.drop (96 + hl)).take (264 - hl)).length = 264 - hl := by simp [hcb]; omega
  have l5 : ((cb.drop 376).take 4).length = 4 := by simp [hcb]
  have hs : BitVec.ofNat 64 hl + BitVec.ofNat 64 (264 - hl) = 264#64 := by
    rw [← BitVec.ofNat_add, show hl + (264 - hl) = 264 by omega]
  rw [e300]
  simp only [List.append_assoc, pointsToBytes_append, pointsTo64_eq_bytes, unpack64_length, l1, l2,
    l3, l4, l5, hHT, hx, ha, BitVec.add_assoc, BitVec.reduceOfNat, BitVec.reduceAdd]
  have a1 : c + (96#64 + (BitVec.ofNat 64 hl + BitVec.ofNat 64 (264 - hl))) = c + 360#64 := by
    rw [hs]; bv_omega
  have a2 : c + (96#64 + (BitVec.ofNat 64 hl + (BitVec.ofNat 64 (264 - hl) + 8#64))) = c + 368#64 := by
    rw [← BitVec.add_assoc (BitVec.ofNat 64 hl), hs]; bv_omega
  have a3 : c + (96#64 + (BitVec.ofNat 64 hl + (BitVec.ofNat 64 (264 - hl) + 16#64))) = c + 376#64 := by
    rw [← BitVec.add_assoc (BitVec.ofNat 64 hl), hs]; bv_omega
  have a4' : c + (96#64 + (BitVec.ofNat 64 hl + (BitVec.ofNat 64 (264 - hl) + 20#64))) = c + 380#64 := by
    rw [← BitVec.add_assoc (BitVec.ofNat 64 hl), hs]; bv_omega
  have a5 : c + (96#64 + (BitVec.ofNat 64 hl + (BitVec.ofNat 64 (264 - hl) + 24#64))) = c + 384#64 := by
    rw [← BitVec.add_assoc (BitVec.ofNat 64 hl), hs]; bv_omega
  simp only [a1, a2, a3, a4', a5]

theorem ctx_pieces {g : Run} (h : Hyp cpu g) (L : BitVec 64) (xi a4 : List (BitVec 8))
    (hx : xi.length = 16) (ha : a4.length = 4) :
    (g.c ↦ₛ (g.cb.take 48 ++ (unpack64 L ++ ((g.cb.drop 56).take 8 ++ (xi ++
      ((g.cb.drop 80).take 300 ++ (a4 ++ g.cb.drop 384))))))) = g.Ctx L xi a4 := by
  have hcb := h.cb
  have hr := (ghashRep_iff _ _ _ _).mp h.rep.1
  have e360 : (g.cb.drop 360).take 8 = unpack64 g.gh := by
    refine uAt8_inj _ (by simp [hcb]) _ ?_
    rw [uAt_take_drop 8 _ 360 8 (Nat.le_refl _)]
    exact hr.2.1
  have e368 : (g.cb.drop 368).take 8 = unpack64 g.gm := by
    refine uAt8_inj _ (by simp [hcb]) _ ?_
    rw [uAt_take_drop 8 _ 368 8 (Nat.le_refl _)]
    exact hr.2.2
  exact ctx_pieces' g.hl (htLenI_le _) g.c g.cb g.ht g.gh g.gm hcb (htabI_length _ _) hr.1 e360
    e368 L xi a4 hx ha

/-- Store `ares`, return `0`: from the instruction at `59688`. -/
theorem finish {g : Run} (h : Hyp cpu g) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (h23 : r 23#5 = g.r0 23#5) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m)
    (L : BitVec 64) (a4 : List (BitVec 8)) (s7 : BitVec 64)
    (hL : L.toNat = g.A.length + g.a.length) (ha4 : a4.length = 4)
    (h3 : ((r 3#5).truncate 32).toNat = (g.A.length + g.a.length) % 16)
    (hm : g.Mem m L (aadXi g.H (g.A ++ g.a)) a4 s7) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 59688) r g.T ps m v) (g.Fin cpu) := by
  have hP := placeable h.env
  obtain ⟨xi, hxi⟩ : ∃ xi, xi = aadXi g.H (g.A ++ g.a) := ⟨_, rfl⟩
  have lxi : xi.length = 16 := by rw [hxi]; exact aadXi_length _ _
  unfold Run.Mem at hm
  rw [← hxi] at hm
  refine Reach.mk hrun (fa hP hCL 40 59688 _ (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0000#16 0) rfl
    (by decide) rfl) ?_
  rw [ex_movz32 _ (by decide), pc4]
  -- str w3, [x22, #0x17c]
  have hw := sat_write32 (m := m) (a := g.c + 380#64) (bs := a4)
    (F := (g.c ↦ₛ g.cb.take 48) ∗ ((g.c + 48#64) ↦₆₄ L) ∗
      ((g.c + 56#64) ↦ₛ (g.cb.drop 56).take 8) ∗ ((g.c + 64#64) ↦ₛ xi) ∗
      ((g.c + 80#64) ↦ₛ (g.cb.drop 80).take 16) ∗ ((g.c + 96#64) ↦ₛ g.ht) ∗
      (g.ta ↦ₛ g.tl) ∗ ((g.c + 360#64) ↦₆₄ g.gh) ∗
      ((g.c + 368#64) ↦₆₄ g.gm) ∗ ((g.c + 376#64) ↦ₛ (g.cb.drop 376).take 4) ∗
      ((g.c + 384#64) ↦ₛ g.cb.drop 384) ∗ g.D ∗ g.Out s7)
    (Satisfies.of_eq hm (by unfold Run.Ctx; simp only [sepConj_assoc]; ac_rfl)) 0 (by omega)
    ((r 3#5).truncate 32)
  rw [show g.c + 380#64 + BitVec.ofNat 64 0 = g.c + 380#64 from BitVec.add_zero _] at hw
  have esp : splice a4 0 (leBytes 4 ((r 3#5).truncate 32)) = leBytes 4 ((r 3#5).truncate 32) := by
    unfold splice
    rw [List.take_zero, List.nil_append, List.drop_of_length_le (by simp [leBytes_length, ha4]),
      List.append_nil]
  rw [esp] at hw
  have e17c : g.c + 0x17c#64 = g.c + 380#64 := rfl
  refine Reach.mkC hrun hCL (fa hP hCL 41 _ _ (.str .W32 (.gpr 3#5) (.Offset (.gpr 22#5) 0x17c#64))
    rfl (by decide) rfl) ?_
  rw [ex_strw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.r22, e17c]
    exact hw.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.r22, e17c]
  intro hCL1; simp only [mkS_mem] at hCL1
  have hm1 := hw.2
  generalize m.write32 (g.c + 380#64) ((r 3#5).truncate 32) = m1 at hm1 hCL1 ⊢
  obtain ⟨a4', ha4'⟩ : ∃ a, a = leBytes 4 ((r 3#5).truncate 32) := ⟨_, rfl⟩
  rw [← ha4'] at hm1
  have la4' : a4'.length = 4 := by rw [ha4']; exact leBytes_length _ _
  have hm2 : m1 ⊨ g.Ctx L xi a4' ∗ g.D ∗ g.Out s7 :=
    Satisfies.of_eq hm1 (by unfold Run.Ctx; simp only [sepConj_assoc]; ac_rfl)
  have hm3 : m1 ⊨ SavA g.T g.r0 ∗ (g.Ctx L xi a4' ∗ g.D ∗ ((g.T + 48#64) ↦₆₄ s7) ∗
      (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ∗ bytesIn g.ro g.p g.a ∗ g.R) :=
    Satisfies.of_eq hm2 (by unfold Run.Out; ac_rfl)
  refine aad_epilogue hP hrun (r0 := g.r0) (sp := g.s0.sp) rfl h.al hCL1 hm3 ?_
    (fun r' h0 hcs => ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · exact h23
    · exact hr.hi.1
    · exact hr.hi.2.1
    · exact hr.hi.2.2.1
    · exact hr.hi.2.2.2.1
    · exact hr.hi.2.2.2.2
  refine Reach.done (done_of_mkS hrun rfl rfl hcs hv ?_)
  have e0 : g.s0.readReg64 .x0 = g.c := rfl
  have e1 : g.s0.readReg64 .x1 = g.p := rfl
  simp only [AesGcmDebianAll.gcmAadSpec, e0, e1, sepConj_assoc, mkS_mem]
  refine sat_pure_sep.mpr ⟨?_, ?_⟩
  · simp (config := { decide := true }) [State.readReg32, Reg.x0, h0, upd_apply]
  -- the new context
  obtain ⟨cb', hcb'⟩ : ∃ cb' : List (BitVec 8), cb' = g.cb.take 48 ++ (unpack64 L ++
      ((g.cb.drop 56).take 8 ++ (xi ++ ((g.cb.drop 80).take 300 ++ (a4' ++ g.cb.drop 384))))) :=
    ⟨_, rfl⟩
  have hcb := h.cb
  have lcb' : cb'.length = 448 := by
    rw [hcb']; simp [hcb, lxi, la4']
  have horig : g.cb = g.cb.take 48 ++ ((g.cb.drop 48).take 8 ++
      ((g.cb.drop 56).take 8 ++ ((g.cb.drop 64).take 16 ++ ((g.cb.drop 80).take 300 ++
      ((g.cb.drop 380).take 4 ++ g.cb.drop 384))))) := by
    have step : ∀ (n k : Nat), (g.cb.drop n).take k ++ g.cb.drop (n + k) = g.cb.drop n := by
      intro n k
      rw [← List.drop_drop, List.take_append_drop]
    rw [step 380 4, step 80 300, step 64 16, step 56 8, step 48 8, List.take_append_drop]
  have swap : ∀ (A x y B : List (BitVec 8)) (i : Nat), x.length = y.length →
      (i < A.length ∨ A.length + x.length ≤ i) →
      (A ++ (x ++ B)).getD i 0 = (A ++ (y ++ B)).getD i 0 := by
    intro A x y B i hl hi
    simp only [List.getD_eq_getElem?_getD]
    rcases hi with hi | hi
    · rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hl]
  have agree : ∀ i, (i < 48 ∨ 56 ≤ i) → (i < 64 ∨ 80 ≤ i) → (i < 380 ∨ 384 ≤ i) →
      cb'.getD i 0 = g.cb.getD i 0 := by
    intro i h1 h2 h3
    conv => rhs; rw [horig]
    rw [hcb']
    have l1 : (g.cb.take 48).length = 48 := by simp [hcb]
    have l2 : ((g.cb.drop 48).take 8).length = 8 := by simp [hcb]
    have l3 : ((g.cb.drop 56).take 8).length = 8 := by simp [hcb]
    have l4 : ((g.cb.drop 64).take 16).length = 16 := by simp [hcb]
    have l5 : ((g.cb.drop 80).take 300).length = 300 := by simp [hcb]
    have l6 : ((g.cb.drop 380).take 4).length = 4 := by simp [hcb]
    -- swap `len.aad`
    rw [swap _ (unpack64 L) ((g.cb.drop 48).take 8) _ i (by rw [unpack64_length, l2])
      (by rw [l1, unpack64_length]; omega)]
    -- swap `Xi`
    have s2 := swap (g.cb.take 48 ++ (g.cb.drop 48).take 8 ++ (g.cb.drop 56).take 8) xi
      ((g.cb.drop 64).take 16) ((g.cb.drop 80).take 300 ++ (a4' ++ g.cb.drop 384)) i
      (by rw [lxi, l4]) (by simp only [List.length_append, l1, l2, l3, lxi]; omega)
    simp only [List.append_assoc] at s2
    rw [s2]
    have s3 := swap (g.cb.take 48 ++ (g.cb.drop 48).take 8 ++ (g.cb.drop 56).take 8 ++
      (g.cb.drop 64).take 16 ++ (g.cb.drop 80).take 300) a4' ((g.cb.drop 380).take 4)
      (g.cb.drop 384) i (by rw [la4', l6])
      (by simp only [List.length_append, l1, l2, l3, l4, l5, la4']; omega)
    simp only [List.append_assoc] at s3
    rw [s3]
  have ag : ∀ off n, (∀ i, i < n → (off + i < 48 ∨ 56 ≤ off + i) ∧ (off + i < 64 ∨ 80 ≤ off + i) ∧
      (off + i < 380 ∨ 384 ≤ off + i)) →
      ∀ i, i < n → cb'.getD (off + i) 0 = g.cb.getD (off + i) 0 := fun off n hh i hi =>
    agree _ (hh i hi).1 (hh i hi).2.1 (hh i hi).2.2
  have u : ∀ n off, (∀ i, i < n → (off + i < 48 ∨ 56 ≤ off + i) ∧ (off + i < 64 ∨ 80 ≤ off + i) ∧
      (off + i < 380 ∨ 384 ≤ off + i)) → uAt n cb' off = uAt n g.cb off := fun n off hh =>
    AesGcmAll128.uAt_congr n _ _ _ (ag off n hh)
  have sl : ∀ n off, (∀ i, i < n → (off + i < 48 ∨ 56 ≤ off + i) ∧ (off + i < 64 ∨ 80 ≤ off + i) ∧
      (off + i < 380 ∨ 384 ≤ off + i)) → (cb'.drop off).take n = (g.cb.drop off).take n :=
    fun n off hh => AesGcmAll128.slice_congr n off _ _ (by omega) (ag off n hh)
  have s48 : (cb'.drop 48).take 8 = unpack64 L := by
    rw [hcb', List.drop_left' (by simp [hcb]), List.take_left' (unpack64_length _)]
  have s64 : (cb'.drop 64).take 16 = xi := by
    have e : cb' = (g.cb.take 48 ++ unpack64 L ++ (g.cb.drop 56).take 8) ++
        (xi ++ ((g.cb.drop 80).take 300 ++ (a4' ++ g.cb.drop 384))) := by
      rw [hcb']; simp only [List.append_assoc]
    rw [e, List.drop_left' (by simp [hcb]), List.take_left' lxi]
  have s380 : (cb'.drop 380).take 4 = a4' := by
    have e : cb' = (g.cb.take 48 ++ unpack64 L ++ (g.cb.drop 56).take 8 ++ xi ++
        (g.cb.drop 80).take 300) ++ (a4' ++ g.cb.drop 384) := by
      rw [hcb']; simp only [List.append_assoc]
    rw [e, List.drop_left' (by simp [hcb, lxi]), List.take_left' la4']
  have u48 : uAt 8 cb' 48 = (g.A ++ g.a).length := by
    rw [← uAt_take_drop 8 cb' 48 8 (Nat.le_refl _), s48, uAt8_unpack, hL, List.length_append]
  have u380 : uAt 4 cb' 380 = (g.A ++ g.a).length % 16 := by
    have e4 : uAt 4 cb' 380 = uAt 4 a4' 0 := by
      rw [← uAt_take_drop 4 cb' 380 4 (Nat.le_refl _), s380]
    have e5 : uAt 4 (leBytes 4 ((r 3#5).truncate 32)) 0 = ((r 3#5).truncate 32).toNat := by
      generalize (r 3#5).truncate 32 = w
      have e : ∀ j < 4, ((leBytes 4 w).getD (0 + j) 0).toNat = w.toNat / 2 ^ (8 * j) % 256 := by
        intro j hj
        rw [Nat.zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [leBytes_length]; exact hj), Option.getD_some,
          leBytes_getElem, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      have hlt := w.isLt
      simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
      rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
      simp only [Nat.reduceMul, Nat.reducePow]
      omega
    rw [e4, ha4', e5, h3, List.length_append]
  have hRep : gcmRepAll g.cfg g.pl g.c g.kp cb' ⟨g.key, some g.iv, g.A ++ g.a, none⟩ := by
    obtain ⟨r1, r4, r5, hmsg⟩ := h.rep
    obtain ⟨m1', m2', m3', m4', m5', m6', m7', m8', m9', m10'⟩ := hmsg
    have hg1 := (ghashRep_iff _ _ _ _).mp r1
    have hle := htLenI_le g.cfg.pmull
    refine ⟨(ghashRep_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, u48, ?_, ?_, ?_, ?_, ?_, ?_, u380, ?_⟩
    · rw [sl (htLenI g.cfg.pmull) 96 (by intro i hi; omega)]; exact hg1.1
    · rw [u 8 360 (by omega)]; exact hg1.2.1
    · rw [u 8 368 (by omega)]; exact hg1.2.2
    · rw [u 8 384 (by omega)]; exact r4
    · rw [u 8 392 (by omega)]; exact r5
    · rw [sl 16 32 (by omega)]; exact m1'
    · rw [u 8 56 (by omega)]; exact m3'
    · rw [show cb'.take 16 = g.cb.take 16 by simpa using sl 16 0 (by omega)]; exact m4'
    · intro hc; exact absurd rfl hc
    · rw [u 4 376 (by omega)]; exact m6'
    · rw [u 4 376 (by omega)]; exact m7'
    · rw [u 4 376 (by omega)]; exact m8'
    · rw [s64]; exact hxi
  unfold AesGcmDebianAll.gcmCtx
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb', ?_⟩
  simp only [sepConj_assoc]
  refine sat_pure_sep.mpr ⟨⟨lcb', hRep⟩, ?_⟩
  have hc : (g.c ↦ₛ cb') = g.Ctx L xi a4' := by rw [hcb']; exact ctx_pieces h L xi a4' lxi la4'
  have hf : m1 ⊨ (SavA g.T g.r0 ∗ ((g.T + 48#64) ↦₆₄ s7) ∗
      (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8)) ∗
      ((g.c ↦ₛ cb') ∗ bytesIn g.ro g.p g.a ∗ g.D ∗ g.R) :=
    Satisfies.of_eq hm2 (by rw [hc]; unfold Run.Out; ac_rfl)
  have hreg : SavA g.T g.r0 ∗ ((g.T + 48#64) ↦₆₄ s7) ∗
      (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ⊢ memRegion g.T 64 := by
    have h16 : ((g.T + 48#64) ↦₆₄ s7) ∗ (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ⊢
        memRegion (g.T + 48#64) 16 := by
      intro hp hh
      have h2 := sepConj_mono (cell_region (g.T + 48#64) s7)
        (show (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ⊢ memRegion (g.T + 56#64) 8 from
          fun k ⟨s8, hk⟩ => cell_region _ s8 k hk) hp hh
      exact memRegion_merge (g.T + 48#64) (g.T + 56#64) 8 8 (by rw [BitVec.add_assoc]; rfl)
        (by omega) (by omega) hp h2
    exact Entails.trans (sepConj_mono (Entails.refl _) h16) (savA_region _ _)
  have hf2 := sat_sep_mono hf hreg
  exact Satisfies.of_eq hf2 (by
    simp only [stackFrame, Run.D, show (BitVec.ofNat 64 64 : BitVec 64) = 64#64 from rfl]; ac_rfl)

/-! ## Loop-level facts -/

theorem rd_aad {g : Run} {m : Memory} {L : BitVec 64} {xi a4 : List (BitVec 8)} {s7 : BitVec 64}
    (hm : g.Mem m L xi a4 s7) : Readable m g.p g.a := by
  refine readable_of_bytesIn (ro := g.ro) (F := g.Ctx L xi a4 ∗ g.D ∗ SavA g.T g.r0 ∗
    ((g.T + 48#64) ↦₆₄ s7) ∗ (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ∗ g.R)
    (Satisfies.of_eq hm (by unfold Run.Out; ac_rfl))

/-- The byte of `Xi` at index `n`: readable, writable, and stored. -/
theorem xi_byte {g : Run} {m : Memory} {L : BitVec 64} {xi a4 : List (BitVec 8)} {s7 : BitVec 64}
    (hm : g.Mem m L xi a4 s7) (n : Nat) (hn : n < xi.length) :
    m.canRead (g.c + 64#64 + BitVec.ofNat 64 n) 1 = true ∧
    m.read8 (g.c + 64#64 + BitVec.ofNat 64 n) = xi.getD n 0 ∧
    m.canWrite (g.c + 64#64 + BitVec.ofNat 64 n) 1 = true ∧
    ∀ b : BitVec 8, g.Mem (m.write8 (g.c + 64#64 + BitVec.ofNat 64 n) b) L (xi.set n b) a4 s7 := by
  have h : m ⊨ ((g.c + 64#64) ↦ₛ xi) ∗ ((g.c ↦ₛ g.cb.take 48) ∗ ((g.c + 48#64) ↦₆₄ L) ∗
      ((g.c + 56#64) ↦ₛ (g.cb.drop 56).take 8) ∗
      ((g.c + 80#64) ↦ₛ (g.cb.drop 80).take 16) ∗ ((g.c + 96#64) ↦ₛ g.ht) ∗
      (g.ta ↦ₛ g.tl) ∗ ((g.c + 360#64) ↦₆₄ g.gh) ∗
      ((g.c + 368#64) ↦₆₄ g.gm) ∗ ((g.c + 376#64) ↦ₛ (g.cb.drop 376).take 4) ∗
      ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦ₛ g.cb.drop 384) ∗ g.D ∗ g.Out s7) :=
    Satisfies.of_eq hm (by unfold Run.Ctx; simp only [sepConj_assoc]; ac_rfl)
  have rd := readable_of_rw h
  refine ⟨canRead_slice rd n 1 (by omega), ?_, (sat_write8 h n hn 0).1, fun b => ?_⟩
  · rw [read8_of rd n hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
  · exact Satisfies.of_eq (sat_write8 h n hn b).2
      (by unfold Run.Ctx; simp only [sepConj_assoc]; ac_rfl)

theorem trunc_byte (x y : BitVec 8) :
    (((x.zeroExtend 64).truncate 32 ^^^ (y.zeroExtend 64).truncate 32).zeroExtend 64).truncate 8 =
      x ^^^ y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_setWidth, hi, show i < 32 by omega, show i < 64 by omega]

/-- The goal from the instruction at `59684`: reload `x23`, store `ares`, return. -/
theorem at39 {g : Run} (h : Hyp cpu g) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (L : BitVec 64) (a4 : List (BitVec 8))
    (hL : L.toNat = g.A.length + g.a.length) (ha4 : a4.length = 4)
    (h3 : ((r 3#5).truncate 32).toNat = (g.A.length + g.a.length) % 16)
    (hm : g.Mem m L (aadXi g.H (g.A ++ g.a)) a4 (g.r0 23#5)) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 59684) r g.T ps m v) (g.Fin cpu) := by
  have hP := placeable h.env
  have hc : m ⊨ ((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗ (g.Ctx L (aadXi g.H (g.A ++ g.a)) a4 ∗ g.D ∗
      SavA g.T g.r0 ∗ (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ∗ bytesIn g.ro g.p g.a ∗ g.R) :=
    Satisfies.of_eq hm (by unfold Run.Out; ac_rfl)
  have rd := sat64_read hc
  refine Reach.mk hrun (fa hP hCL 39 59684 _
    (.ldr .W64 .X64 false (.gpr 23#5) (.Offset .sp 0x30#64)) rfl (by decide) rfl) ?_
  rw [ex_ldr64_sp _ (by decide) _ h.Tal rd.2.1, rd.1, pc4]
  refine finish h sb _ ps m v hrun (hr.upd _ _ (Or.inr (Or.inl rfl))) (by simp only [upd_same]) hv
    hCL L a4 _ hL ha4 ?_ hm
  simp (config := { decide := true }) only [upd_apply, if_false]
  exact h3

/-- The byte loop over the last partial block (`59656`), `j + 1` bytes to go. -/
theorem tail_loop {g : Run} (h : Hyp cpu g) (L : BitVec 64) (a4 : List (BitVec 8))
    (hL : L.toNat = g.A.length + g.a.length) (ha4 : a4.length = 4)
    (a1 t : List (BitVec 8)) (hat : g.a = a1 ++ t) (hal : (g.A ++ a1).length % 16 = 0)
    (ht : t.length < 16) :
    ∀ (j : Nat) (i : Nat), i + j + 1 = t.length →
    ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), sb.status = .Running → g.Regs r → g.VK v →
      (P g.pl g.ex).CodeLoaded m →
      r 1#5 = g.c + 64#64 → r 19#5 = BitVec.ofNat 64 t.length →
      r 20#5 = BitVec.ofNat 64 i → r 21#5 = g.p + BitVec.ofNat 64 a1.length →
      ((r 3#5).truncate 32).toNat = (g.A.length + g.a.length) % 16 →
      g.Mem m L (aadXi g.H (g.A ++ a1 ++ t.take i)) a4 (g.r0 23#5) →
      Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 59656) r g.T ps m v) (g.Fin cpu) := by
  have hP := placeable h.env
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro i hij sb r ps m v hrun hr hv hCL h1 h19 h20 h21 h3 hm
    have hi : i < t.length := by omega
    have lxi : (aadXi g.H (g.A ++ a1 ++ t.take i)).length = 16 := aadXi_length _ _
    have xb := xi_byte hm i (by omega)
    have ra := rd_aad hm
    have hidx : a1.length + i < g.a.length := by rw [hat, List.length_append]; omega
    have ec : g.p + BitVec.ofNat 64 a1.length + BitVec.ofNat 64 i =
        g.p + BitVec.ofNat 64 (a1.length + i) := add_add_ofNat _ _ _
    have c2 := canRead_slice ra (a1.length + i) 1 (by omega)
    have v2 : m.read8 (g.p + BitVec.ofNat 64 (a1.length + i)) = t[i] := by
      rw [read8_of ra _ hidx]
      simp [hat, List.getElem_append_right]
    -- ldrb w0, [x1, x20]
    refine Reach.mk hrun (fa hP hCL 32 59656 _
      (.ldr .W32 .B8 false (.gpr 0#5) (.RegOffset (.gpr 1#5) (.gpr 20#5) .UXTX 0)) rfl
      (by decide) rfl) ?_
    rw [ex_ldrb_reg _ _ _ (by decide) (by decide) (by decide) (by rw [h1, h20]; exact xb.1),
      h1, h20, xb.2.1, pc4]
    -- ldrb w2, [x21, x20]
    refine Reach.mk hrun (fa hP hCL 33 _ _
      (.ldr .W32 .B8 false (.gpr 2#5) (.RegOffset (.gpr 21#5) (.gpr 20#5) .UXTX 0)) rfl
      (by decide) rfl) ?_
    rw [ex_ldrb_reg _ _ _ (by decide) (by decide) (by decide) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h21, h20, ec]
      exact c2), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h21, h20, ec, v2]
    refine Reach.mk hrun (fa hP hCL 34 _ _
      (.logicalShift .W32 .EOR (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) rfl (by decide) rfl) ?_
    rw [ex_eor32 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    -- strb w0, [x1, x20]
    have hm1 := xb.2.2.2 ((aadXi g.H (g.A ++ a1 ++ t.take i)).getD i 0 ^^^ t[i])
    refine Reach.mkC hrun hCL (fa hP hCL 35 _ _
      (.str .B8 (.gpr 0#5) (.RegOffset (.gpr 1#5) (.gpr 20#5) .UXTX 0)) rfl (by decide) rfl) ?_
    rw [ex_strb_reg _ _ _ (by decide) (by decide) (by decide) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h1, h20]
      exact xb.2.2.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h1, h20, trunc_byte]
    intro hCL1; simp only [mkS_mem] at hCL1
    generalize m.write8 (g.c + 64#64 + BitVec.ofNat 64 i)
      ((aadXi g.H (g.A ++ a1 ++ t.take i)).getD i 0 ^^^ t[i]) = m1 at hm1 hCL1 ⊢
    -- the new accumulator
    have hlen : (g.A ++ a1 ++ t.take i).length % 16 = i := by
      rw [List.length_append, List.length_take]; omega
    have hsn : (aadXi g.H (g.A ++ a1 ++ t.take i)).set i
        ((aadXi g.H (g.A ++ a1 ++ t.take i)).getD i 0 ^^^ t[i]) =
        aadXi g.H (g.A ++ a1 ++ t.take (i + 1)) := by
      have := aadXi_snoc g.H (g.A ++ a1 ++ t.take i) t[i] (by omega)
      rw [hlen] at this
      unfold xorAt at this
      rw [this, List.append_assoc (g.A ++ a1), List.take_append_getElem]
    rw [hsn] at hm1
    refine Reach.mk hrun (fa hP hCL1 36 _ _
      (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 0x001#12 false) rfl (by decide) rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h20,
      show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    refine Reach.mk hrun (fa hP hCL1 37 _ _
      (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 20#5) .LSL 0) rfl (by decide) rfl) ?_
    rw [ex_cmp_reg _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
    refine Reach.mk hrun (fa hP hCL1 38 _ _ (.bCond .NE 0xffffffffffffffe8#64) rfl (by decide)
      rfl) ?_
    rw [ex_bcond, ne_cmp]
    have hne : (BitVec.ofNat 64 t.length ≠ BitVec.ofNat 64 (i + 1)) ↔ t.length ≠ i + 1 := by
      constructor
      · intro a b; exact a (by rw [b])
      · intro a b
        have := congrArg BitVec.toNat b
        simp only [BitVec.toNat_ofNat] at this
        omega
    simp only [hne]
  · -- last byte
    have e : t.length = i + 1 := by omega
    rw [if_neg (by simp [e]), pc4]
    have hfull : g.A ++ a1 ++ t.take (i + 1) = g.A ++ g.a := by
      rw [hat, ← e, List.take_length, List.append_assoc]
    rw [hfull] at hm1
    refine at39 h sb _ _ m1 v hrun ?_ hv hCL1 L a4 hL ha4 ?_ hm1
    · repeat' first
        | exact hr
        | refine Run.Regs.upd ?_ _ _ (by decide)
    simp (config := { decide := true }) only [upd_apply, if_false]
    exact h3
  · -- another byte
    have e : t.length ≠ i + 1 := by omega
    rw [if_pos (by simp [e]), br_to _ _ _ 59656 (by rfl)]
    refine ih (i + 1) (by omega) sb _ _ m1 v hrun ?_ hv hCL1 ?_ ?_ ?_ ?_ ?_ hm1
    · repeat' first
        | exact hr
        | refine Run.Regs.upd ?_ _ _ (by decide)
    all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · exact h1
    · exact h19
    · exact h21
    · exact h3

/-- From `59640`: fewer than 16 bytes `t` remain, at a block boundary. -/
theorem at28 {g : Run} (h : Hyp cpu g) (L : BitVec 64) (a4 : List (BitVec 8))
    (hL : L.toNat = g.A.length + g.a.length) (ha4 : a4.length = 4)
    (a1 t : List (BitVec 8)) (hat : g.a = a1 ++ t) (hal : (g.A ++ a1).length % 16 = 0)
    (ht : t.length < 16)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running) (hr : g.Regs r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m)
    (h19 : r 19#5 = BitVec.ofNat 64 t.length) (h20 : r 20#5 = 0#64)
    (h21 : r 21#5 = g.p + BitVec.ofNat 64 a1.length)
    (hm : g.Mem m L (aadXi g.H (g.A ++ a1)) a4 (g.r0 23#5)) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 59640) r g.T ps m v) (g.Fin cpu) := by
  have hP := placeable h.env
  have hmod : (g.A.length + g.a.length) % 16 = t.length := by
    rw [hat, List.length_append] ; rw [List.length_append] at hal; omega
  refine Reach.mk hrun (fa hP hCL 28 59640 _ (.moveWide .W32 .MOVZ (.gpr 3#5) 0x0000#16 0) rfl
    (by decide) rfl) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL 29 _ _ (.cbz .W64 false (.gpr 19#5) 0x28#64) rfl (by decide)
    rfl) ?_
  rw [ex_cbz _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, h19]
  by_cases h0 : t.length = 0
  · rw [if_pos (show BitVec.ofNat 64 t.length = 0#64 by simp [h0]), br_to _ _ _ 59684 (by rfl)]
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero h0
    have : g.A ++ a1 = g.A ++ g.a := by rw [hat, ht0, List.append_nil]
    rw [this] at hm
    refine at39 h sb _ _ m v hrun (hr.upd _ _ (Or.inl (by decide))) hv hCL L a4 hL ha4 ?_ hm
    simp only [upd_same]
    rw [hmod, h0]; rfl
  · have hne : BitVec.ofNat 64 t.length ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [if_neg hne, pc4]
    refine Reach.mk hrun (fa hP hCL 30 _ _
      (.logicalShift .W32 .ORR (.gpr 3#5) .xzr (.gpr 19#5) .LSL 0) rfl (by decide) rfl) ?_
    rw [ex_mov32 _ _ (by decide) (by decide), pc4]
    refine Reach.mk hrun (fa hP hCL 31 _ _
      (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 0x040#12 false) rfl (by decide) rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, hr.r22,
      show (0x040#12).zeroExtend 64 = 64#64 from rfl]
    have htake : g.A ++ a1 = g.A ++ a1 ++ t.take 0 := by simp
    rw [htake] at hm
    refine tail_loop h L a4 hL ha4 a1 t hat hal ht (t.length - 1) 0 (by omega) sb _ _ m v hrun
      (Run.Regs.upd (Run.Regs.upd (Run.Regs.upd hr _ _ (Or.inl (by decide))) _ _
        (Or.inl (by decide))) _ _ (Or.inl (by decide))) hv hCL ?_ ?_ ?_ ?_ ?_ hm
    all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · exact h19
    · exact h20
    · exact h21
    · rw [hmod]
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega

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

theorem bytesIn_append (ro : Bool) (a : BitVec 64) (x y : List (BitVec 8)) :
    bytesIn ro a (x ++ y) = bytesIn ro a x ∗ bytesIn ro (a + BitVec.ofNat 64 x.length) y := by
  cases ro <;> simp only [bytesIn, if_true, if_false, Bool.false_eq_true, pointsToBytes_append,
    pointsToBytesRO_append]

/-- From `59600`: at a block boundary, `x19` bytes remain; `x23` is already saved. -/
theorem bulk {g : Run} (h : Hyp cpu g) (L : BitVec 64) (a4 : List (BitVec 8))
    (hL : L.toNat = g.A.length + g.a.length) (ha4 : a4.length = 4)
    (a1 a2 : List (BitVec 8)) (hat : g.a = a1 ++ a2) (hal : (g.A ++ a1).length % 16 = 0)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running) (hr : g.Regs r) (hv : g.VK v)
    (hCL : (P g.pl g.ex).CodeLoaded m)
    (h19 : r 19#5 = BitVec.ofNat 64 a2.length) (h20 : r 20#5 = 0#64)
    (h21 : r 21#5 = g.p + BitVec.ofNat 64 a1.length)
    (hm : g.Mem m L (aadXi g.H (g.A ++ a1)) a4 (g.r0 23#5)) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 59600) r g.T ps m v) (g.Fin cpu) := by
  have hP := placeable h.env
  have hbig : a2.length ≤ 2 ^ 61 := by
    have := h.lim; rw [hat, List.length_append] at this; omega
  obtain ⟨n, hn⟩ : ∃ n, n = a2.length / 16 * 16 := ⟨_, rfl⟩
  have hx23 : BitVec.ofNat 64 a2.length &&& 0xfffffffffffffff0#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [and_f0, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  refine Reach.mk hrun (fa hP hCL 18 59600 _
    (.logicalImm .W64 .ANDS (.gpr 23#5) (.gpr 19#5) 0xfffffffffffffff0#64) rfl (by decide) rfl) ?_
  rw [ex_ands64 _ _ (by decide) (by decide), pc4, h19, hx23]
  refine Reach.mk hrun (fa hP hCL 19 _ _ (.bCond .EQ 0x24#64) rfl (by decide) rfl) ?_
  rw [ex_bcond]
  by_cases h0 : n = 0
  · have e : (BitVec.ofNat 64 n == 0#64) = true := by rw [h0]; rfl
    simp only [ConditionHolds, e, if_true]
    rw [br_to _ _ _ 59640 (by rfl)]
    refine at28 h L a4 hL ha4 a1 a2 hat hal (by omega) sb _ _ m v hrun
      (hr.upd _ _ (Or.inr (Or.inl rfl))) hv hCL ?_ ?_ ?_ hm
    all_goals simp (config := { decide := true }) only [upd_apply, if_false]
    · exact h19
    · exact h20
    · exact h21
  have hne : BitVec.ofNat 64 n ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  have e : (BitVec.ofNat 64 n == 0#64) = false := beq_eq_false_iff_ne.mpr hne
  simp only [ConditionHolds, e, Bool.false_eq_true, if_false]
  rw [pc4]
  obtain ⟨W, hW⟩ : ∃ W, W = a2.take n := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = a2.drop n := ⟨_, rfl⟩
  have ha2 : a2 = W ++ t := by rw [hW, ht, List.take_append_drop]
  have lW : W.length = n := by rw [hW, List.length_take]; omega
  have lt : t.length = a2.length - n := by rw [ht, List.length_drop]
  -- ldr x4, [x22, #0x168]
  have hc : m ⊨ ((g.c + 360#64) ↦₆₄ g.gh) ∗ ((g.c ↦ₛ g.cb.take 48) ∗ ((g.c + 48#64) ↦₆₄ L) ∗
      ((g.c + 56#64) ↦ₛ (g.cb.drop 56).take 8) ∗ ((g.c + 64#64) ↦ₛ aadXi g.H (g.A ++ a1)) ∗
      ((g.c + 80#64) ↦ₛ (g.cb.drop 80).take 16) ∗ ((g.c + 96#64) ↦ₛ g.ht) ∗
      (g.ta ↦ₛ g.tl) ∗
      ((g.c + 368#64) ↦₆₄ g.gm) ∗ ((g.c + 376#64) ↦ₛ (g.cb.drop 376).take 4) ∗
      ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦ₛ g.cb.drop 384) ∗ g.D ∗ g.Out (g.r0 23#5)) :=
    Satisfies.of_eq hm (by unfold Run.Ctx; simp only [sepConj_assoc]; ac_rfl)
  have rd := sat64_read hc
  have e168 : g.c + 0x168#64 = g.c + 360#64 := rfl
  refine Reach.mk hrun (fa hP hCL 20 _ _
    (.ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 22#5) 0x168#64)) rfl (by decide) rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.r22, e168]
    exact rd.2.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, hr.r22, e168, rd.1]
  refine Reach.mk hrun (fa hP hCL 21 _ _
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL 22 _ _
    (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 23#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL 23 _ _
    (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 0x060#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL 24 _ _
    (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 0x040#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL 25 _ _
    (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr 21#5) (.gpr 23#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL 26 _ _
    (.addSubShift .W64 .SUB (.gpr 19#5) (.gpr 19#5) (.gpr 23#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_sub_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL 27 _ _ (.blr (.gpr 4#5)) rfl (by decide) rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  have e19 : BitVec.ofNat 64 a2.length - BitVec.ofNat 64 n = BitVec.ofNat 64 t.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.r22, h19, h21, e19,
    show (0x040#12).zeroExtend 64 = 64#64 from rfl,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl, add_add_ofNat]
  -- ghash(Xi, Htable, aad, n) through the context
  have lxi : (aadXi g.H (g.A ++ a1)).length = 16 := aadXi_length _ _
  have ea : bytesIn g.ro g.p g.a = bytesIn g.ro g.p a1 ∗
      bytesIn g.ro (g.p + BitVec.ofNat 64 a1.length) W ∗
      bytesIn g.ro (g.p + BitVec.ofNat 64 a1.length + BitVec.ofNat 64 W.length) t := by
    rw [hat, ha2, bytesIn_append, bytesIn_append]
  have hcpu : g.pm = true → ReqPmull cpu := fun hp => ⟨h.hcfg.1, h.hcfg.2.2 hp⟩
  have hrx : UserSpace.Range (g.c + 64#64) 16 :=
    Range_add_ofNat h.rc (o := 64) (k := 16) (by omega)
  have hrt : UserSpace.Range (g.c + 96#64) g.hl :=
    Range_add_ofNat h.rc (o := 96) (k := g.hl) (by have hle : g.hl ≤ 256 := htLenI_le g.cfg.pmull; omega)
  have hlen3 : g.a.length = a1.length + W.length + t.length := by
    rw [hat, ha2]; simp only [List.length_append]; omega
  refine call_ghx h.env hcpu (pm := g.pm) (H := g.H) (xi := aadXi g.H (g.A ++ a1)) (inp := W)
    (roI := g.ro) (I := g.p + BitVec.ofNat 64 a1.length) rfl ?_ ?_ ?_ ?_ hrun h.Tal hCL lxi
    (by omega) (by omega) hrx hrt
    (fun _ => Range_add_ofNat (h.ri (by omega)) (o := a1.length) (k := W.length) (by omega))
    h.hbro ?_ ?_
    (F := (g.c ↦ₛ g.cb.take 48) ∗ ((g.c + 48#64) ↦₆₄ L) ∗
      ((g.c + 56#64) ↦ₛ (g.cb.drop 56).take 8) ∗
      ((g.c + 80#64) ↦ₛ (g.cb.drop 80).take 16) ∗
      (g.ta ↦ₛ g.tl) ∗ ((g.c + 360#64) ↦₆₄ g.gh) ∗
      ((g.c + 368#64) ↦₆₄ g.gm) ∗ ((g.c + 376#64) ↦ₛ (g.cb.drop 376).take 4) ∗
      ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦ₛ g.cb.drop 384) ∗ SavA g.T g.r0 ∗
      ((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗ (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ∗
      bytesIn g.ro g.p a1 ∗
      bytesIn g.ro (g.p + BitVec.ofNat 64 a1.length + BitVec.ofNat 64 W.length) t ∗ g.R)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [BitVec.toNat_ofNat]; omega
  · exact Satisfies.of_eq hm (by
      unfold Run.Ctx Run.Out
      rw [ea]
      simp only [Run.D, sepConj_assoc]
      ac_rfl)
  intro sf ret hp
  rw [aadXi_blocks g.H (g.A ++ a1) W hal (by omega), List.append_assoc] at hp
  have hat' : g.a = (a1 ++ W) ++ t := by rw [hat, ha2, List.append_assoc]
  have hm' : g.Mem sf.mem L (aadXi g.H (g.A ++ (a1 ++ W))) a4 (g.r0 23#5) :=
    Satisfies.of_eq hp (by
      unfold Run.Ctx Run.Out
      rw [ea]
      simp only [Run.D, sepConj_assoc]
      ac_rfl)
  refine reach_entry (a := g.pl.base + BitVec.ofNat 64 59640)
    (by rw [ret.pc]; simp only [upd_same]) ?_
  rw [ret.sp]
  have kk := ret.kept
  refine at28 h L a4 hL ha4 (a1 ++ W) t hat' (by
      rw [← List.append_assoc, List.length_append]; omega) (by omega) sf _ _ sf.mem _ ret.running
    ?_ (hv.kept ret.vkept) ret.code ?_ ?_ ?_ hm'
  · refine Run.Regs.kept ?_ kk
    repeat' first
      | exact hr
      | refine Run.Regs.upd ?_ _ _ (by decide)
  all_goals rw [kk _ (by decide) (by decide)]
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · exact h20
  · rw [List.length_append, lW]

theorem and_nibble (n : Nat) (hn : n < 16) :
    (((BitVec.ofNat 64 n).truncate 32 + (0x001#12).zeroExtend 32).zeroExtend 64).truncate 32 &&&
      (0x0000000f0000000f#64).truncate 32 = BitVec.ofNat 32 ((n + 1) % 16) := by
  interval_cases n <;> decide

/-- After `ands w3` and `ccmp x19, #0, #4, ne`: `b.ne` is taken iff both are nonzero. -/
theorem head_flags (w : BitVec 32) (x : BitVec 64) :
    ConditionHolds .NE (if ConditionHolds .NE { n := w.msb, z := w == 0#32, c := false, v := false }
        = true then (AddWithCarry64 x (~~~(0#64)) true).2 else PState.ofBits4 0x4#4) =
      decide (w ≠ 0#32 ∧ x ≠ 0#64) := by
  by_cases h : w = 0#32
  · have e : (w == 0#32) = true := by simp [h]
    have c : ¬ ConditionHolds .NE { n := w.msb, z := w == 0#32, c := false, v := false } = true := by
      simp [ConditionHolds, e]
    rw [if_neg c, show ConditionHolds .NE (PState.ofBits4 0x4#4) = false by decide]
    simp [h]
  · have e : (w == 0#32) = false := beq_eq_false_iff_ne.mpr h
    have c : ConditionHolds .NE { n := w.msb, z := w == 0#32, c := false, v := false } = true := by
      simp [ConditionHolds, e]
    rw [if_pos c, ne_cmp]
    simp [h]

/-- From `59784` with `w3 = 0`: multiply the completed block, then absorb the rest. -/
theorem after_block {g : Run} (h : Hyp cpu g) (L : BitVec 64) (a4 : List (BitVec 8))
    (hL : L.toNat = g.A.length + g.a.length) (ha4 : a4.length = 4)
    (k : Nat) (hk : k < g.a.length) (h15 : (g.A.length + k) % 16 = 15)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m1 : Memory)
    (v : BitVec 5 → BitVec 128) (s7 : BitVec 64) (hrun : sb.status = .Running) (hr : g.Regs r)
    (hv : g.VK v) (hCL1 : (P g.pl g.ex).CodeLoaded m1) (h23 : r 23#5 = g.r0 23#5)
    (h20 : r 20#5 = 0#64) (h3 : r 3#5 = 0#64)
    (h19 : r 19#5 = BitVec.ofNat 64 (g.a.length - (k + 1)))
    (h21 : r 21#5 = g.p + BitVec.ofNat 64 (k + 1))
    (hm1 : g.Mem m1 L (xorAt (aadXi g.H (g.A ++ g.a.take k)) 15 (g.a[k]'hk)) a4 s7) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 59784) r g.T ps m1 v) (g.Fin cpu) := by
  have hP := placeable h.env
  have lxi : (aadXi g.H (g.A ++ g.a.take k)).length = 16 := aadXi_length _ _
  have htk : g.A ++ g.a.take k ++ [g.a[k]] = g.A ++ g.a.take (k + 1) := by
    rw [List.append_assoc, List.take_append_getElem]
  have hlen : (g.A ++ g.a.take k).length % 16 = 15 := by
    rw [List.length_append, List.length_take]; omega
  obtain ⟨n, hn⟩ : ∃ n : Nat, n = 15 := ⟨_, rfl⟩
  rw [← hn] at hm1
  refine Reach.mk hrun (fa hP hCL1 64 59784 _ (.cbz .W32 true (.gpr 3#5) 0xffffffffffffffa0#64) rfl
    (by decide) rfl) ?_
  rw [ex_cbzW _ _ (by decide), if_neg (by rw [h3]; decide), pc4]
  have hc : m1 ⊨ ((g.c + 368#64) ↦₆₄ g.gm) ∗ ((g.c ↦ₛ g.cb.take 48) ∗
      ((g.c + 48#64) ↦₆₄ L) ∗ ((g.c + 56#64) ↦ₛ (g.cb.drop 56).take 8) ∗
      ((g.c + 64#64) ↦ₛ xorAt (aadXi g.H (g.A ++ g.a.take k)) n g.a[k]) ∗
      ((g.c + 80#64) ↦ₛ (g.cb.drop 80).take 16) ∗ ((g.c + 96#64) ↦ₛ g.ht) ∗
      (g.ta ↦ₛ g.tl) ∗ ((g.c + 360#64) ↦₆₄ g.gh) ∗
      ((g.c + 376#64) ↦ₛ (g.cb.drop 376).take 4) ∗
      ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦ₛ g.cb.drop 384) ∗ g.D ∗ g.Out s7) :=
    Satisfies.of_eq hm1 (by unfold Run.Ctx; simp only [sepConj_assoc]; ac_rfl)
  have rd := sat64_read hc
  have e170 : g.c + 0x170#64 = g.c + 368#64 := rfl
  refine Reach.mk hrun (fa hP hCL1 65 _ _
    (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 22#5) 0x170#64)) rfl (by decide) rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.r22, e170]
    exact rd.2.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, hr.r22, e170, rd.1]
  -- str x23, [sp, #0x30]
  have hc7 : m1 ⊨ ((g.T + 48#64) ↦₆₄ s7) ∗ (g.Ctx L
      (xorAt (aadXi g.H (g.A ++ g.a.take k)) n g.a[k]) a4 ∗ g.D ∗ SavA g.T g.r0 ∗
      (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ∗ bytesIn g.ro g.p g.a ∗ g.R) :=
    Satisfies.of_eq hm1 (by unfold Run.Out; ac_rfl)
  have w7 := sat64_write hc7 (g.r0 23#5)
  have e30 : (0x30#64 : BitVec 64) = 48#64 := rfl
  refine Reach.mkC hrun hCL1 (fa hP hCL1 66 _ _
    (.str .X64 (.gpr 23#5) (.Offset .sp 0x30#64)) rfl (by decide) rfl) ?_
  rw [ex_str64_sp _ (by decide) _ h.Tal (by rw [e30]; exact (sat64_read hc7).2.2), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, h23, e30]
  intro hCL2; simp only [mkS_mem] at hCL2
  have hm2 : g.Mem (m1.write64 (g.T + 48#64) (g.r0 23#5)) L
      (xorAt (aadXi g.H (g.A ++ g.a.take k)) n g.a[k]) a4 (g.r0 23#5) :=
    Satisfies.of_eq w7 (by unfold Run.Out; ac_rfl)
  generalize m1.write64 (g.T + 48#64) (g.r0 23#5) = m2 at hm2 hCL2 ⊢
  refine Reach.mk hrun (fa hP hCL2 67 _ _
    (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5) 0x060#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL2 68 _ _
    (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5) 0x040#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL2 69 _ _ (.blr (.gpr 2#5)) rfl (by decide) rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.r22,
    show (0x040#12).zeroExtend 64 = 64#64 from rfl,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl]
  have lx : (xorAt (aadXi g.H (g.A ++ g.a.take k)) n g.a[k]).length = 16 := by
    rw [xorAt_length]; exact lxi
  have hcpu : g.pm = true → ReqPmull cpu := fun hp => ⟨h.hcfg.1, h.hcfg.2.2 hp⟩
  have hrx : UserSpace.Range (g.c + 64#64) 16 :=
    Range_add_ofNat h.rc (o := 64) (k := 16) (by omega)
  have hrt : UserSpace.Range (g.c + 96#64) g.hl :=
    Range_add_ofNat h.rc (o := 96) (k := g.hl) (by have hle : g.hl ≤ 256 := htLenI_le g.cfg.pmull; omega)
  refine call_gmx h.env hcpu (pm := g.pm) (H := g.H)
    (xi := xorAt (aadXi g.H (g.A ++ g.a.take k)) n g.a[k]) rfl ?_ ?_ hrun h.Tal hCL2 lx hrx hrt
    h.hbro ?_ ?_
    (F := (g.c ↦ₛ g.cb.take 48) ∗ ((g.c + 48#64) ↦₆₄ L) ∗
      ((g.c + 56#64) ↦ₛ (g.cb.drop 56).take 8) ∗
      ((g.c + 80#64) ↦ₛ (g.cb.drop 80).take 16) ∗
      (g.ta ↦ₛ g.tl) ∗ ((g.c + 360#64) ↦₆₄ g.gh) ∗
      ((g.c + 368#64) ↦₆₄ g.gm) ∗ ((g.c + 376#64) ↦ₛ (g.cb.drop 376).take 4) ∗
      ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦ₛ g.cb.drop 384) ∗ g.Out (g.r0 23#5))
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · exact Satisfies.of_eq hm2 (by
      unfold Run.Ctx
      simp only [Run.D, sepConj_assoc]
      ac_rfl)
  intro sf ret hp
  have hblk : bytesOfBlock (Sp80038D.mul (blockOfBytes
      (xorAt (aadXi g.H (g.A ++ g.a.take k)) n g.a[k])) g.H) =
      aadXi g.H (g.A ++ g.a.take (k + 1)) := by
    rw [← htk, hn]
    exact aadXi_block g.H _ _ hlen
  rw [hblk] at hp
  have hm3 : g.Mem sf.mem L (aadXi g.H (g.A ++ g.a.take (k + 1))) a4 (g.r0 23#5) :=
    Satisfies.of_eq hp (by
      unfold Run.Ctx
      simp only [bytesIn, Run.D, Bool.false_eq_true, if_false, sepConj_assoc]
      ac_rfl)
  refine reach_entry (a := g.pl.base + BitVec.ofNat 64 59808)
    (by rw [ret.pc]; simp only [upd_same]) ?_
  rw [ret.sp]
  refine Reach.mk ret.running (fa hP ret.code 70 59808 _ (.b 0xffffffffffffff30#64) rfl
    (by decide) rfl) ?_
  rw [ex_b, br_to _ _ _ 59600 (by rfl)]
  have kk := ret.kept
  refine bulk h L a4 hL ha4 (g.a.take (k + 1)) (g.a.drop (k + 1))
    (List.take_append_drop _ _).symm (by
      rw [List.length_append, List.length_take]; omega) sf _ _ sf.mem _ ret.running ?_
    (hv.kept ret.vkept) ret.code ?_ ?_ ?_ hm3
  · refine Run.Regs.kept ?_ kk
    repeat' first
      | exact hr
      | refine Run.Regs.upd ?_ _ _ (by decide)
  all_goals rw [kk _ (by decide) (by decide)]
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · rw [List.length_drop]; exact h19
  · exact h20
  · rw [List.length_take, Nat.min_eq_left (show k + 1 ≤ g.a.length by omega)]; exact h21

set_option maxHeartbeats 8000000 in
/-- The byte loop completing the pending block (`59744`), from `k` bytes consumed. -/
theorem head_loop {g : Run} (h : Hyp cpu g) (L : BitVec 64) (a4 : List (BitVec 8))
    (hL : L.toNat = g.A.length + g.a.length) (ha4 : a4.length = 4) :
    ∀ (j k : Nat), k + j + 1 = g.a.length → (g.A.length + k) % 16 ≠ 0 →
    ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (s7 : BitVec 64), sb.status = .Running → g.Regs r → g.VK v →
      (P g.pl g.ex).CodeLoaded m → r 23#5 = g.r0 23#5 → r 20#5 = 0#64 →
      r 3#5 = BitVec.ofNat 64 ((g.A.length + k) % 16) →
      r 19#5 = BitVec.ofNat 64 (g.a.length - k) → r 21#5 = g.p + BitVec.ofNat 64 k →
      g.Mem m L (aadXi g.H (g.A ++ g.a.take k)) a4 s7 →
      Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 59744) r g.T ps m v) (g.Fin cpu) := by
  have hP := placeable h.env
  have hbig : g.a.length ≤ 2 ^ 61 := by have := h.lim; omega
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro k hkj hrem sb r ps m v s7 hrun hr hv hCL h23 h20 h3 h19 h21 hm
    have hk : k < g.a.length := by omega
    obtain ⟨n, hn⟩ : ∃ n, n = (g.A.length + k) % 16 := ⟨_, rfl⟩
    rw [← hn] at h3 hrem
    have hn16 : n < 16 := by omega
    have lxi : (aadXi g.H (g.A ++ g.a.take k)).length = 16 := aadXi_length _ _
    have xb := xi_byte hm n (by omega)
    have ra := rd_aad hm
    have c1 := canRead_slice ra k 1 (by omega)
    have v1 : m.read8 (g.p + BitVec.ofNat 64 k) = g.a[k] := read8_of ra _ hk
    have ex0 : g.c + ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 + 64#64 =
        g.c + 64#64 + BitVec.ofNat 64 n := by
      have : ((BitVec.ofNat 64 n).truncate 32).zeroExtend 64 = BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
          BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      rw [this, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 n), ← BitVec.add_assoc]
    have e64 : (0x40#64 : BitVec 64) = 64#64 := rfl
    -- add x0, x22, w3, uxtw
    refine Reach.mk hrun (fa hP hCL 54 59744 _
      (.addSubExt .W64 .ADD (.gpr 0#5) (.gpr 22#5) (.gpr 3#5) .UXTW 0) rfl (by decide) rfl) ?_
    rw [ex_add_uxtw _ _ _ (by decide) (by decide) (by decide), pc4, h3, hr.r22]
    -- ldrb w1, [x21], #1
    refine Reach.mk hrun (fa hP hCL 55 _ _
      (.ldr .W32 .B8 false (.gpr 1#5) (.PostIndex (.gpr 21#5) 0x1#64)) rfl (by decide) rfl) ?_
    rw [ex_ldrb_post1 _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, h21]; exact c1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, h21, v1,
      show (0x1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add_add_ofNat]
    refine Reach.mk hrun (fa hP hCL 56 _ _
      (.addSubImm .W32 .ADD (.gpr 3#5) (.gpr 3#5) 0x001#12 false) rfl (by decide) rfl) ?_
    rw [ex_add_imm32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h3]
    refine Reach.mk hrun (fa hP hCL 57 _ _
      (.addSubImm .W64 .SUB (.gpr 19#5) (.gpr 19#5) 0x001#12 false) rfl (by decide) rfl) ?_
    rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
    have e19 : BitVec.ofNat 64 (g.a.length - k) - (0x001#12).zeroExtend 64 =
        BitVec.ofNat 64 (g.a.length - (k + 1)) := by
      rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, e19]
    refine Reach.mk hrun (fa hP hCL 58 _ _
      (.logicalImm .W32 .ANDS (.gpr 3#5) (.gpr 3#5) 0x0000000f0000000f#64) rfl (by decide) rfl) ?_
    rw [ex_ands32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, and_nibble n hn16]
    obtain ⟨n', hn'⟩ : ∃ n', n' = (n + 1) % 16 := ⟨_, rfl⟩
    rw [← hn']
    have hn'16 : n' < 16 := by omega
    -- ldrb w4, [x0, #0x40]
    refine Reach.mk hrun (fa hP hCL 59 _ _
      (.ldr .W32 .B8 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x40#64)) rfl (by decide) rfl) ?_
    rw [ex_ldrb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, e64, ex0]
      exact xb.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, e64, ex0, xb.2.1]
    refine Reach.mk hrun (fa hP hCL 60 _ _
      (.condCompareImm .W64 true (.gpr 19#5) 0x00#5 0x4#4 .NE) rfl (by decide) rfl) ?_
    rw [ex_ccmpI0 _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    refine Reach.mk hrun (fa hP hCL 61 _ _
      (.logicalShift .W32 .EOR (.gpr 4#5) (.gpr 4#5) (.gpr 1#5) .LSL 0) rfl (by decide) rfl) ?_
    rw [ex_eor32 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have hm1 := xb.2.2.2 ((aadXi g.H (g.A ++ g.a.take k)).getD n 0 ^^^ g.a[k])
    refine Reach.mkC hrun hCL (fa hP hCL 62 _ _
      (.str .B8 (.gpr 4#5) (.Offset (.gpr 0#5) 0x40#64)) rfl (by decide) rfl) ?_
    rw [ex_strb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, e64, ex0]
      exact xb.2.2.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, e64, ex0, trunc_byte]
    intro hCL1; simp only [mkS_mem] at hCL1
    generalize m.write8 (g.c + 64#64 + BitVec.ofNat 64 n)
      ((aadXi g.H (g.A ++ g.a.take k)).getD n 0 ^^^ g.a[k]) = m1 at hm1 hCL1 ⊢
    have hlen : (g.A ++ g.a.take k).length % 16 = n := by
      rw [List.length_append, List.length_take]; omega
    have hsn : (aadXi g.H (g.A ++ g.a.take k)).set n
        ((aadXi g.H (g.A ++ g.a.take k)).getD n 0 ^^^ g.a[k]) =
        xorAt (aadXi g.H (g.A ++ g.a.take k)) n g.a[k] := rfl
    rw [hsn] at hm1
    have htk : g.A ++ g.a.take k ++ [g.a[k]] = g.A ++ g.a.take (k + 1) := by
      rw [List.append_assoc, List.take_append_getElem]
    refine Reach.mk hrun (fa hP hCL1 63 _ _ (.bCond .NE 0xffffffffffffffdc#64) rfl (by decide)
      rfl) ?_
    rw [ex_bcond, head_flags]
    have w0 : (BitVec.ofNat 32 n' = 0#32) ↔ n' = 0 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro e; rw [e]
    have x0' : (BitVec.ofNat 64 (g.a.length - (k + 1)) = 0#64) ↔ g.a.length = k + 1 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro e; rw [e, Nat.sub_self]
    have e3 : (BitVec.ofNat 32 n').zeroExtend 64 = BitVec.ofNat 64 n' := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    simp only [ne_eq, w0, x0', e3]
  · -- the last input byte
    have e : g.a.length = k + 1 := by omega
    rw [if_neg (by simp [e]), pc4]
    have t3 : (BitVec.ofNat 64 n').truncate 32 = BitVec.ofNat 32 n' := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hfull : g.A ++ g.a.take (k + 1) = g.A ++ g.a := by rw [← e, List.take_length]
    have hmod : (g.A.length + g.a.length) % 16 = n' := by omega
    by_cases h0 : n' = 0
    · -- the block is complete
      have h15 : n = 15 := by omega
      rw [h15] at hm1
      refine after_block h L a4 hL ha4 k hk (by omega) sb _ _ m1 v s7 hrun ?_ hv hCL1 ?_ ?_ ?_ ?_ ?_
        hm1
      · repeat' first
          | exact hr
          | refine Run.Regs.upd ?_ _ _ (by decide)
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      · exact h23
      · exact h20
      · rw [h0]
    · -- the block stays incomplete: store `ares`
      refine Reach.mk hrun (fa hP hCL1 64 _ _ (.cbz .W32 true (.gpr 3#5) 0xffffffffffffffa0#64) rfl
        (by decide) rfl) ?_
      rw [ex_cbzW _ _ (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [if_pos (by
        rw [t3, decide_eq_false (fun a => h0 (w0.mp a))]; rfl),
        br_to _ _ _ 59688 (by rfl)]
      have hsn2 : xorAt (aadXi g.H (g.A ++ g.a.take k)) n g.a[k] =
          aadXi g.H (g.A ++ g.a) := by
        rw [← hfull, ← htk, ← hlen]
        exact aadXi_snoc g.H _ _ (by omega)
      rw [hsn2] at hm1
      refine finish h sb _ _ m1 v hrun ?_ ?_ hv hCL1 L a4 s7 hL ha4 ?_ hm1
      · repeat' first
          | exact hr
          | refine Run.Regs.upd ?_ _ _ (by decide)
      · simp (config := { decide := true }) only [upd_apply, if_false]
        exact h23
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
        rw [t3, BitVec.toNat_ofNat, hmod]
        omega
  · -- more input bytes
    by_cases h0 : n' = 0
    · rw [if_neg (by simp [h0]), pc4]
      have h15 : n = 15 := by omega
      rw [h15] at hm1
      refine after_block h L a4 hL ha4 k hk (by omega) sb _ _ m1 v s7 hrun ?_ hv hCL1 ?_ ?_ ?_ ?_ ?_
        hm1
      · repeat' first
          | exact hr
          | refine Run.Regs.upd ?_ _ _ (by decide)
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      · exact h23
      · exact h20
      · rw [h0]
    · have e : g.a.length ≠ k + 1 := by omega
      rw [if_pos (by simp [h0, e]), br_to _ _ _ 59744 (by rfl)]
      have hsn2 : xorAt (aadXi g.H (g.A ++ g.a.take k)) n g.a[k] =
          aadXi g.H (g.A ++ g.a.take (k + 1)) := by
        rw [← htk, ← hlen]
        exact aadXi_snoc g.H _ _ (by omega)
      rw [hsn2] at hm1
      refine ih (k + 1) (by omega) (by omega) sb _ _ m1 v s7 hrun ?_ hv hCL1 ?_ ?_ ?_ ?_ ?_ hm1
      · repeat' first
          | exact hr
          | refine Run.Regs.upd ?_ _ _ (by decide)
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      · exact h23
      · exact h20
      · rw [show (g.A.length + (k + 1)) % 16 = n' by omega]

/-- From `59584` (past the two refusals): the dispatch on `ares`. -/
theorem entry {g : Run} (h : Hyp cpu g) (L : BitVec 64) (a4 : List (BitVec 8))
    (hL : L.toNat = g.A.length + g.a.length) (ha4 : a4.length = 4)
    (hares : uAt 4 a4 0 = g.A.length % 16)
    (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (s7 old : BitVec 64) (hrun : sb.status = .Running) (hr : g.Regs r)
    (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (h0r : r 0#5 = L) (h23 : r 23#5 = g.r0 23#5) (h20 : r 20#5 = 0#64)
    (h19 : r 19#5 = BitVec.ofNat 64 g.a.length) (h2 : r 2#5 = BitVec.ofNat 64 g.a.length)
    (h21 : r 21#5 = g.p) (hm : g.Mem m old (aadXi g.H g.A) a4 s7) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 59584) r g.T ps m v) (g.Fin cpu) := by
  have hP := placeable h.env
  have hbig : g.a.length ≤ 2 ^ 61 := by have := h.lim; omega
  -- ldr w3, [x22, #0x17c]
  have hc : m ⊨ ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c ↦ₛ g.cb.take 48) ∗ ((g.c + 48#64) ↦₆₄ old) ∗
      ((g.c + 56#64) ↦ₛ (g.cb.drop 56).take 8) ∗ ((g.c + 64#64) ↦ₛ aadXi g.H g.A) ∗
      ((g.c + 80#64) ↦ₛ (g.cb.drop 80).take 16) ∗ ((g.c + 96#64) ↦ₛ g.ht) ∗
      (g.ta ↦ₛ g.tl) ∗ ((g.c + 360#64) ↦₆₄ g.gh) ∗
      ((g.c + 368#64) ↦₆₄ g.gm) ∗ ((g.c + 376#64) ↦ₛ (g.cb.drop 376).take 4) ∗
      ((g.c + 384#64) ↦ₛ g.cb.drop 384) ∗ g.D ∗ g.Out s7) :=
    Satisfies.of_eq hm (by unfold Run.Ctx; simp only [sepConj_assoc]; ac_rfl)
  have rd := readable_of_rw hc
  have e0 : g.c + 380#64 + BitVec.ofNat 64 0 = g.c + 380#64 := BitVec.add_zero _
  have cr := canRead_slice rd 0 4 (by omega)
  have rv := read32_uAt rd 0 (by omega)
  rw [e0] at cr rv
  rw [hares] at rv
  have e17c : g.c + 0x17c#64 = g.c + 380#64 := rfl
  obtain ⟨n, hn⟩ : ∃ n, n = g.A.length % 16 := ⟨_, rfl⟩
  have e3 : (m.read32 (g.c + 380#64)).zeroExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, rv, hn]
  refine Reach.mk hrun (fa hP hCL 14 59584 _
    (.ldr .W32 .W32 false (.gpr 3#5) (.Offset (.gpr 22#5) 0x17c#64)) rfl (by decide) rfl) ?_
  rw [ex_ldrw _ _ (by decide) (by decide) _ (by rw [hr.r22, e17c]; exact cr), pc4, hr.r22, e17c, e3]
  -- str x0, [x22, #0x30]
  have hc2 : m ⊨ ((g.c + 48#64) ↦₆₄ old) ∗ ((g.c ↦ₛ g.cb.take 48) ∗
      ((g.c + 380#64) ↦ₛ a4) ∗
      ((g.c + 56#64) ↦ₛ (g.cb.drop 56).take 8) ∗ ((g.c + 64#64) ↦ₛ aadXi g.H g.A) ∗
      ((g.c + 80#64) ↦ₛ (g.cb.drop 80).take 16) ∗ ((g.c + 96#64) ↦ₛ g.ht) ∗
      (g.ta ↦ₛ g.tl) ∗ ((g.c + 360#64) ↦₆₄ g.gh) ∗
      ((g.c + 368#64) ↦₆₄ g.gm) ∗ ((g.c + 376#64) ↦ₛ (g.cb.drop 376).take 4) ∗
      ((g.c + 384#64) ↦ₛ g.cb.drop 384) ∗ g.D ∗ g.Out s7) :=
    Satisfies.of_eq hm (by unfold Run.Ctx; simp only [sepConj_assoc]; ac_rfl)
  have w := sat64_write hc2 L
  have e30 : g.c + 0x30#64 = g.c + 48#64 := rfl
  refine Reach.mkC hrun hCL (fa hP hCL 15 _ _
    (.str .X64 (.gpr 0#5) (.Offset (.gpr 22#5) 0x30#64)) rfl (by decide) rfl) ?_
  rw [ex_str64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.r22, e30]
    exact (sat64_read hc2).2.2), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, hr.r22, e30, h0r]
  intro hCL1; simp only [mkS_mem] at hCL1
  have hm1 : g.Mem (m.write64 (g.c + 48#64) L) L (aadXi g.H g.A) a4 s7 :=
    Satisfies.of_eq w (by unfold Run.Ctx; simp only [sepConj_assoc]; ac_rfl)
  generalize m.write64 (g.c + 48#64) L = m1 at hm1 hCL1 ⊢
  have t3 : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have w0 : (BitVec.ofNat 32 n = 0#32) ↔ n = 0 := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega
    · intro e; rw [e]
  refine Reach.mk hrun (fa hP hCL1 16 _ _ (.cbz .W32 true (.gpr 3#5) 0x94#64) rfl (by decide)
    rfl) ?_
  rw [ex_cbzW _ _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, t3]
  by_cases h0 : n = 0
  · -- at a block boundary
    rw [if_neg (by rw [h0]; decide), pc4]
    have hc7 : m1 ⊨ ((g.T + 48#64) ↦₆₄ s7) ∗ (g.Ctx L (aadXi g.H g.A) a4 ∗ g.D ∗ SavA g.T g.r0 ∗
        (∃∗ s8 : BitVec 64, (g.T + 56#64) ↦₆₄ s8) ∗ bytesIn g.ro g.p g.a ∗ g.R) :=
      Satisfies.of_eq hm1 (by unfold Run.Out; ac_rfl)
    have w7 := sat64_write hc7 (g.r0 23#5)
    have e30' : (0x30#64 : BitVec 64) = 48#64 := rfl
    refine Reach.mkC hrun hCL1 (fa hP hCL1 17 _ _
      (.str .X64 (.gpr 23#5) (.Offset .sp 0x30#64)) rfl (by decide) rfl) ?_
    rw [ex_str64_sp _ (by decide) _ h.Tal (by rw [e30']; exact (sat64_read hc7).2.2), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, h23, e30']
    intro hCL2; simp only [mkS_mem] at hCL2
    have hm2 : g.Mem (m1.write64 (g.T + 48#64) (g.r0 23#5)) L (aadXi g.H (g.A ++ [])) a4
        (g.r0 23#5) := by
      rw [List.append_nil]
      exact Satisfies.of_eq w7 (by unfold Run.Out; ac_rfl)
    generalize m1.write64 (g.T + 48#64) (g.r0 23#5) = m2 at hm2 hCL2 ⊢
    refine bulk h L a4 hL ha4 [] g.a rfl (by simp; omega) sb _ _ m2 v hrun
      (hr.upd _ _ (Or.inl (by decide))) hv hCL2 ?_ ?_ ?_ hm2
    all_goals simp (config := { decide := true }) only [upd_apply, if_false]
    · exact h19
    · exact h20
    · rw [h21]; exact (BitVec.add_zero _).symm
  · -- a block is pending
    rw [if_pos (by rw [decide_eq_false (fun a => h0 (w0.mp a))]; rfl),
      br_to _ _ _ 59740 (by rfl)]
    refine Reach.mk hrun (fa hP hCL1 53 59740 _ (.cbz .W64 false (.gpr 2#5) 0xffffffffffffffcc#64)
      rfl (by decide) rfl) ?_
    rw [ex_cbz _ (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, h2]
    by_cases hz : g.a.length = 0
    · rw [if_pos (by rw [hz]), br_to _ _ _ 59688 (by rfl)]
      have : g.A ++ g.a = g.A := by rw [List.eq_nil_of_length_eq_zero hz, List.append_nil]
      refine finish h sb _ _ m1 v hrun (hr.upd _ _ (Or.inl (by decide))) ?_ hv hCL1 L a4 s7 hL ha4
        ?_ (this.symm ▸ hm1)
      · simp (config := { decide := true }) only [upd_apply, if_false]
        exact h23
      · simp (config := { decide := true }) only [upd_apply, if_true]
        rw [t3, BitVec.toNat_ofNat, hz]; omega
    · have hne : BitVec.ofNat 64 g.a.length ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      rw [if_neg hne, pc4]
      refine head_loop h L a4 hL ha4 (g.a.length - 1) 0 (by omega) (by omega) sb _ _ m1 v s7 hrun
        (hr.upd _ _ (Or.inl (by decide))) hv hCL1 ?_ ?_ ?_ ?_ ?_ (by simpa using hm1)
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      · exact h23
      · exact h20
      · rw [show (g.A.length + 0) % 16 = n by omega]
      · exact h19
      · rw [h21]; exact (BitVec.add_zero _).symm

/-- The `UserSpace.Range`s of what `CRYPTO_gcm128_aad` owns, from the `within` of its precondition. -/
theorem aad_rng {X : Prop} {Rep : AesGcmDebianAll.GcmRep} {cfg : GcmCfg} {st : GcmAbs} {m : Memory}
    {pl : Placement} {c kp p : BitVec 64} {ro : Bool} {a : List (BitVec 8)} {a' : BitVec 64}
    {R : SepProp}
    (h : m ⊨ UserSpace.within (⌜X⌝ ∗ AesGcmDebianAll.gcmCtx Rep cfg pl c kp st ∗ bytesIn ro p a ∗
      memRegion a' 64 ∗ roData pl) ∗ R) :
    UserSpace.Range c 448 ∧ (0 < a.length → UserSpace.Range p a.length) ∧ Bnd (roData pl) := by
  have h1 := within_split' h
  have h2 := within_split' (Satisfies.of_eq h1 (Q := UserSpace.within
    (AesGcmDebianAll.gcmCtx Rep cfg pl c kp st ∗ bytesIn ro p a ∗ memRegion a' 64 ∗ roData pl) ∗
    (UserSpace.within ⌜X⌝ ∗ R)) (by ac_rfl))
  have h3 := within_split' (Satisfies.of_eq h2 (Q := UserSpace.within
    (bytesIn ro p a ∗ memRegion a' 64 ∗ roData pl) ∗
    (UserSpace.within (AesGcmDebianAll.gcmCtx Rep cfg pl c kp st) ∗ UserSpace.within ⌜X⌝ ∗ R))
    (by ac_rfl))
  have h4 := within_split' (Satisfies.of_eq h3 (Q := UserSpace.within
    (memRegion a' 64 ∗ roData pl) ∗
    (UserSpace.within (bytesIn ro p a) ∗
      UserSpace.within (AesGcmDebianAll.gcmCtx Rep cfg pl c kp st) ∗ UserSpace.within ⌜X⌝ ∗ R))
    (by ac_rfl))
  refine ⟨?_, fun hn => rng_bytesIn (Satisfies.of_eq h3 (Q := UserSpace.within (bytesIn ro p a) ∗
    (UserSpace.within (memRegion a' 64 ∗ roData pl) ∗
      UserSpace.within (AesGcmDebianAll.gcmCtx Rep cfg pl c kp st) ∗ UserSpace.within ⌜X⌝ ∗ R))
    (by ac_rfl)) hn, bnd_roData (Satisfies.of_eq h4 (Q := UserSpace.within (roData pl) ∗
      (UserSpace.within (memRegion a' 64) ∗ UserSpace.within (bytesIn ro p a) ∗
        UserSpace.within (AesGcmDebianAll.gcmCtx Rep cfg pl c kp st) ∗ UserSpace.within ⌜X⌝ ∗ R))
    (by ac_rfl))⟩
  have h5 : m ⊨ UserSpace.within (∃∗ cb : List (BitVec 8), ⌜cb.length = 448 ∧ Rep cfg pl c kp cb st⌝ ∗
      (c ↦ₛ cb)) ∗ (UserSpace.within (memRegion a' 64 ∗ roData pl) ∗
        UserSpace.within (bytesIn ro p a) ∗ UserSpace.within ⌜X⌝ ∗ R) :=
    Satisfies.of_eq h3 (by unfold AesGcmDebianAll.gcmCtx; ac_rfl)
  obtain ⟨cb, h6⟩ := within_exists h5
  have h7 := within_split' h6
  have h8 := within_pure (Satisfies.of_eq h7 (Q := UserSpace.within ⌜cb.length = 448 ∧ Rep cfg pl c kp cb st⌝ ∗
    (UserSpace.within (c ↦ₛ cb) ∗ UserSpace.within (memRegion a' 64 ∗ roData pl) ∗
      UserSpace.within (bytesIn ro p a) ∗ UserSpace.within ⌜X⌝ ∗ R)) (by ac_rfl))
  have := rng_bytes (Satisfies.of_eq h7 (Q := UserSpace.within (c ↦ₛ cb) ∗
    (UserSpace.within ⌜cb.length = 448 ∧ Rep cfg pl c kp cb st⌝ ∗
      UserSpace.within (memRegion a' 64 ∗ roData pl) ∗
      UserSpace.within (bytesIn ro p a) ∗ UserSpace.within ⌜X⌝ ∗ R)) (by ac_rfl))
    (by rw [h8.1.1]; omega)
  rwa [h8.1.1] at this



theorem aad_ok : publicOk "CRYPTO_gcm128_aad" (AesGcmDebianAll.gcmAadSpec 64 gcmRepAll) := by
  have hsym : lookup "CRYPTO_gcm128_aad" opensslDebianAesGcmAllText.symbols = some 59528 := by
    decide +kernel
  refine publicOk_ofW 59528 (by unfold opensslDebianAesGcmAllLib; decide +kernel) hsym
    (mem_of_lookup hsym) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre0 hal hCL
  obtain ⟨cfg, kp, key, iv, A, ro, a⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  simp only [AesGcmDebianAll.gcmAadSpec, e0, e1, e2, stackFrame, sepConj_assoc] at hpre0
  obtain ⟨hrc, hri, hbro⟩ := aad_rng hpre0
  have hpre := unwithin hpre0
  clear hpre0
  simp only [sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcfg, hlen, hlim⟩, hpre⟩ := hpre
  unfold AesGcmDebianAll.gcmCtx at hpre
  rw [sepExists_sepConj, sat_sepExists] at hpre
  obtain ⟨cb, hpre⟩ := hpre
  simp only [sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hR⟩, hpre⟩ := hpre
  have hP := placeable hE
  let g : Run := ⟨cfg, pl, ex, s0, R, kp, key, iv, A, ro, a, cb⟩
  have h : Hyp cpu g := ⟨hE, hcb, hR, hcfg, hrc, hbro, hri, hlen, hlim, hal, hrun⟩
  have hmsg : MsgRep cb key iv A none := hR.2.2.2
  have h48 : uAt 8 cb 48 = A.length := hmsg.2.1
  have h56 : uAt 8 cb 56 = 0 := hmsg.2.2.1
  have h380 : uAt 4 cb 380 = A.length % 16 := hmsg.2.2.2.2.2.2.2.2.1
  have hxi : (cb.drop 64).take 16 = aadXi (hashKey key) A := hmsg.2.2.2.2.2.2.2.2.2
  refine reach_entry hpc ?_
  have hm : s0.mem ⊨ memRegion (s0.sp - 64#64) 64 ∗ (s0.regs.regs 0#5 ↦ₛ cb) ∗
      (bytesIn ro (s0.regs.regs 1#5) a ∗ roData pl ∗ R) :=
    Satisfies.of_eq hpre (by ac_rfl)
  refine aad_prologue hP hrun rfl hal hCL hcb hm ?_
  intro m' x0 x20 hCL' hx0 hx20 hm'
  have hx20' : x20 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [hx20, h56]; rfl
  -- split the context and the frame
  obtain ⟨old, hold⟩ : ∃ old : BitVec 64, unpack64 old = (cb.drop 48).take 8 :=
    AesGcm128.A.eight_bytes _ (by simp [hcb])
  have hsplit : cb = cb.take 48 ++ (unpack64 old ++ ((cb.drop 56).take 8 ++
      ((cb.drop 64).take 16 ++ ((cb.drop 80).take 300 ++ ((cb.drop 380).take 4 ++
      cb.drop 384))))) := by
    have step : ∀ (n k : Nat), (cb.drop n).take k ++ cb.drop (n + k) = cb.drop n := by
      intro n k
      rw [← List.drop_drop, List.take_append_drop]
    rw [hold, step 380 4, step 80 300, step 64 16, step 56 8, step 48 8, List.take_append_drop]
  have lxi : ((cb.drop 64).take 16).length = 16 := by simp [hcb]
  have la4 : ((cb.drop 380).take 4).length = 4 := by simp [hcb]
  have ectx : (g.c ↦ₛ cb) = g.Ctx old (aadXi g.H A) ((cb.drop 380).take 4) := by
    rw [← show (cb.drop 64).take 16 = aadXi g.H A from hxi]
    conv => lhs; rw [hsplit]
    exact ctx_pieces h old _ _ lxi la4
  have hm1 : m' ⊨ SavA g.T g.r0 ∗ memRegion (g.T + 48#64) 16 ∗
      g.Ctx old (aadXi g.H A) ((cb.drop 380).take 4) ∗ bytesIn g.ro g.p g.a ∗ g.D ∗ g.R := by
    rw [← ectx]; exact hm'
  have hm2 : m' ⊨ memRegion (g.T + 48#64) 16 ∗ (SavA g.T g.r0 ∗ g.Ctx old (aadXi g.H A)
      ((cb.drop 380).take 4) ∗ bytesIn g.ro g.p g.a ∗ g.D ∗ g.R) :=
    Satisfies.of_eq hm1 (sepConj_left_comm _ _ _)
  obtain ⟨s7, hm3⟩ := AesGcm128.A.sat_cell (a := g.T + 48#64) (b := g.T + 48#64 + 8#64) (k := 8)
    hm2 rfl (by omega) rfl
  obtain ⟨s8, hm4⟩ := AesGcm128.A.sat_cell (a := g.T + 48#64 + 8#64)
    (b := g.T + 48#64 + 8#64 + 8#64) (k := 0) hm3 rfl (by omega) rfl
  rw [memRegion_zero, emp_sepConj, show g.T + 48#64 + 8#64 = g.T + 56#64 by
    rw [BitVec.add_assoc]; rfl] at hm4
  have hmem : g.Mem m' old (aadXi g.H A) ((cb.drop 380).take 4) s7 := by
    have : m' ⊨ ((g.T + 56#64) ↦₆₄ s8) ∗ (((g.T + 48#64) ↦₆₄ s7) ∗ SavA g.T g.r0 ∗
        g.Ctx old (aadXi g.H A) ((cb.drop 380).take 4) ∗ bytesIn g.ro g.p g.a ∗ g.D ∗ g.R) :=
      Satisfies.of_eq hm4 (by ac_rfl)
    have h2 := sat_sep_mono this (show ((g.T + 56#64) ↦₆₄ s8) ⊢
        (∃∗ s : BitVec 64, (g.T + 56#64) ↦₆₄ s) from fun _ hh => ⟨s8, hh⟩)
    exact Satisfies.of_eq h2 (by unfold Run.Out; ac_rfl)
  -- cbnz x20
  refine Reach.mk hrun (fa hP hCL' 7 59556 _ (.cbz .W64 true (.gpr 20#5) 0x108#64) rfl (by decide)
    rfl) ?_
  rw [ex_cbnz64 _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [if_pos hx20', pc4]
  refine Reach.mk hrun (fa hP hCL' 8 _ _
    (.addSubShift .W64 .ADDS (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_adds _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Reach.mk hrun (fa hP hCL' 9 _ _
    (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL' 10 _ _
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL' 11 _ _ (.moveWide .W64 .MOVZ (.gpr 1#5) 0x2000#16 48) rfl
    (by decide) rfl) ?_
  rw [ex_movz64hw _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Reach.mk hrun (fa hP hCL' 12 _ _
    (.condCompareReg .W64 true (.gpr 0#5) (.gpr 1#5) 0x2#4 .CC) rfl (by decide) rfl) ?_
  rw [ex_ccmpR _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Reach.mk hrun (fa hP hCL' 13 _ _ (.bCond .HI 0xe8#64) rfl (by decide) rfl) ?_
  have hlen' : (s0.regs.regs 2#5).toNat = a.length := hlen
  rw [ex_bcond, hi_limit, if_neg (by
      rw [decide_eq_true_eq, hx0, h48, hlen']
      show ¬2 ^ 61 < _
      omega), pc4]
  have hsum : (x0 + s0.regs.regs 2#5).toNat = A.length + a.length := by
    rw [BitVec.toNat_add, hx0, h48, hlen', Nat.mod_eq_of_lt (by omega)]
  have e2 : s0.regs.regs 2#5 = BitVec.ofNat 64 a.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hlen', BitVec.toNat_ofNat]; omega
  have hares : uAt 4 ((cb.drop 380).take 4) 0 = A.length % 16 := by
    rw [uAt_take_drop 4 cb 380 4 (Nat.le_refl _), h380]
  refine entry h (x0 + s0.regs.regs 2#5) ((cb.drop 380).take 4) hsum la4 hares s0 _ _ m' _ s7 old
    hrun ?_ (fun _ _ _ => rfl) hCL' ?_ ?_ ?_ ?_ ?_ ?_ hmem
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) only [upd_apply, if_false, if_true] <;> rfl
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  all_goals first
    | rfl
    | exact hx20'
    | exact e2


end AesGcm128.A

end
end

section
section
open AesGcmDebianAll

theorem AesGcmDebianAll.gcm_aad_ok_dev :
    publicOk "CRYPTO_gcm128_aad" (gcmAadSpec 64 gcmRepAll) :=
  AesGcm128.A.aad_ok

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "CRYPTO_gcm128_aad" (gcmAadSpec 64 gcmRepAll) := by
  apply AesGcmDebianAll.gcm_aad_ok_dev <;> assumption

end
