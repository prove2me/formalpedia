-- Prove2me | solution 1 for AesGcmDebianAll.gcm_decrypt_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:43:47.393154+00:00
-- url     : https://prove2.me/submissions/e174835d-52bc-4f6b-a99d-783af8591b95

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
import Theorems.hex_58.hex_c1.Thm_AesGcmDebianAll_publicOk_aes_v8_encrypt
import Theorems.hex_84.hex_c2.Thm_AesGcmDebianAll_publicOk_AES_encrypt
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
theorem holds_pure_iff {φ : Prop} {h : Heap} : (⌜φ⌝ : SepProp).holds h ↔ h = Heap.empty ∧ φ :=
  Iff.rfl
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

theorem pointsToBytesRO_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) :
    (a ↦ᵣ bs) = (a ↦ᵣ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ᵣ bs.drop n) := by
  have h := pointsToBytesRO_append a (bs.take n) (bs.drop n)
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

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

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
/-! The capabilities group B's walks assume of the CPU (FP and Advanced SIMD), as an instance, so that
the gate of every executed instruction is discharged from `CpuHas`. -/

set_option autoImplicit false

namespace AesGcmAll128.B

open Arm64 AesGcmAllFw AesGcmDebianAll

class HasBits (cpu : Arm64.V2.Cpu) : Prop where
  h : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu

theorem hasBits_of {cpu : Arm64.V2.Cpu} {cfg : GcmCfg} (h : CfgCpu cpu cfg) : HasBits cpu := by
  refine ⟨fun b hb => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h.1.1
  · exact h.1.2

end AesGcmAll128.B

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

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_orr_imm_xzr (d : BitVec 5) (hd : d ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ORR (.gpr d) .xzr mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d mask) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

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

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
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

theorem trunc_zext8 (x : BitVec 8) : (x.zeroExtend 64).truncate 8 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp [BitVec.toNat_setWidth] <;> omega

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

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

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

theorem zeroPad16_length_mod (A : List (BitVec 8)) : (zeroPad16 A).length % 16 = 0 := by
  simp only [zeroPad16, List.length_append, List.length_replicate]; omega

end AesGcmAll128

end
end

section
section
/-! # Shared helpers: extra instruction lemmas, stack words, context fields, returning -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## Instruction lemmas -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_eor64 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ^^^ r k)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry32, BitVec.toNat_setWidth]
  omega

theorem ex_cmp32_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, hn]

theorem ex_cbnz32' (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + 4#64 else pc + off) r sp ps m v := by
  have e : (((r t).truncate 32).zeroExtend 64 = 0#64) ↔ (r t).truncate 32 = 0#32 := by
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      simp at this ⊢
      omega
    · intro h; rw [h]; rfl
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth] at e ⊢
  by_cases h : (r t).setWidth 32 = 0#32 <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, h, e]

theorem ex_ccmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 5) (nzcv : BitVec 4) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) imm nzcv .NE)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds .NE ps then (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2
          else PState.ofBits4 nzcv) m v := by
  cases h : ConditionHolds .NE ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_rev_w (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((rev32_64 (((r n).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, hn]

theorem ex_strw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp_xzr (n : BitVec 5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Words in owned memory (stack saves) -/

/-! ## Fields of the context -/

/-! ## Slices of the context -/

/-- The `n` bytes of `bs` at offset `off`. -/
abbrev sl (bs : List (BitVec 8)) (off n : Nat) : List (BitVec 8) := (bs.drop off).take n

theorem sl_length (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (sl bs off n).length = n := by
  simp [sl]; omega

theorem sl_getElem? (bs : List (BitVec 8)) (off n i : Nat) :
    (sl bs off n)[i]? = if i < n then bs[off + i]? else none := by
  simp [sl, List.getElem?_take, List.getElem?_drop]

theorem splice_getElem? (bs new : List (BitVec 8)) (off i : Nat) (h : off ≤ bs.length) :
    (splice bs off new)[i]? =
      if i < off then bs[i]? else if i < off + new.length then new[i - off]? else bs[i]? := by
  have l1 : (bs.take off).length = off := by simp; omega
  unfold splice
  rw [List.getElem?_append, List.getElem?_append, List.length_append, l1]
  by_cases h1 : i < off
  · rw [if_pos (show i < off + new.length by omega), if_pos h1, if_pos h1, List.getElem?_take,
      if_pos h1]
  · by_cases h2 : i < off + new.length
    · rw [if_pos h2, if_neg h1, if_neg h1, if_pos h2]
    · rw [if_neg h2, if_neg h1, if_neg h2, List.getElem?_drop]
      congr 1; omega

/-- A slice disjoint from a store is unchanged. -/
theorem sl_splice_ne (bs new : List (BitVec 8)) (off a n : Nat) (h : off + new.length ≤ bs.length)
    (hd : a + n ≤ off ∨ off + new.length ≤ a) : sl (splice bs off new) a n = sl bs a n := by
  apply List.ext_getElem?
  intro i
  rw [sl_getElem?, sl_getElem?]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, splice_getElem? _ _ _ _ (by omega)]
    rcases hd with hd | hd
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg hi, if_neg hi]

/-- The slice just stored. -/
theorem sl_splice_same (bs new : List (BitVec 8)) (off n : Nat) (h : off + new.length ≤ bs.length)
    (hn : new.length = n) : sl (splice bs off new) off n = new := by
  apply List.ext_getElem?
  intro i
  rw [sl_getElem?]
  by_cases hi : i < n
  · rw [if_pos hi, splice_getElem? _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hi, List.getElem?_eq_none (by omega)]

theorem sl_sl (bs : List (BitVec 8)) (a n b k : Nat) (h : b + k ≤ n) :
    sl (sl bs a n) b k = sl bs (a + b) k := by
  apply List.ext_getElem?
  intro i
  simp only [sl_getElem?]
  by_cases hi : i < k
  · simp only [if_pos hi]
    rw [if_pos (by omega), Nat.add_assoc]
  · simp only [if_neg hi]

theorem sl_append_sl (bs : List (BitVec 8)) (a n k : Nat) :
    sl bs a (n + k) = sl bs a n ++ sl bs (a + n) k := by
  simp only [sl]
  rw [List.take_add, List.drop_drop]

theorem uAt_sl (n : Nat) (bs : List (BitVec 8)) (off k : Nat) (hk : n ≤ k) :
    uAt n (sl bs off k) 0 = uAt n bs off := by
  have : ∀ i, i < n → (sl bs off k).getD (0 + i) 0 = bs.getD (off + i) 0 := by
    intro i hi
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, sl_getElem?,
      if_pos (show i < k by omega)]
  unfold uAt
  suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + ((sl bs off k).getD (0 + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (bs.getD (off + i) 0).toNat) 0 from
    this _ (fun i hi => List.mem_range.mp hi)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), this c (hl c (by simp))]

theorem uAt_of_sl (n : Nat) (a b : List (BitVec 8)) (off k : Nat) (hk : n ≤ k)
    (h : sl a off k = sl b off k) : uAt n a off = uAt n b off := by
  rw [← uAt_sl n a off k hk, h, uAt_sl n b off k hk]

theorem uAt_splice_ne (n : Nat) (bs new : List (BitVec 8)) (off a : Nat)
    (h : off + new.length ≤ bs.length) (hd : a + n ≤ off ∨ off + new.length ≤ a) :
    uAt n (splice bs off new) a = uAt n bs a :=
  uAt_of_sl n _ _ a n (Nat.le_refl _) (sl_splice_ne bs new off a n h hd)

/-! ## Borrowing a slice -/

/-- Owned bytes `bs` at `a` without the `n` bytes at offset `off`. -/
def hole (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) : SepProp :=
  (a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + n)) ↦ₛ bs.drop (off + n))

theorem carve (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (a ↦ₛ bs) = ((a + BitVec.ofNat 64 off) ↦ₛ sl bs off n) ∗ hole a bs off n := by
  unfold hole sl
  rw [pointsToBytes_split a bs off (by omega),
    pointsToBytes_split _ (bs.drop off) n (by simp; omega), List.drop_drop, add_add_ofNat]
  ac_rfl

theorem uncarve (a : BitVec 64) (bs new : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length)
    (hn : new.length = n) :
    ((a + BitVec.ofNat 64 off) ↦ₛ new) ∗ hole a bs off n = (a ↦ₛ splice bs off new) := by
  have l1 : (bs.take off).length = off := by rw [List.length_take]; omega
  unfold splice hole
  rw [hn, List.append_assoc, pointsToBytes_append, pointsToBytes_append, l1, hn, add_add_ofNat]
  ac_rfl

/-- Two disjoint slices of owned bytes, the first before the second. -/
theorem carve2 (a : BitVec 64) (bs : List (BitVec 8)) (o1 n1 o2 n2 : Nat) (h12 : o1 + n1 ≤ o2)
    (h : o2 + n2 ≤ bs.length) :
    ∃ G : SepProp,
      (a ↦ₛ bs) = ((a + BitVec.ofNat 64 o1) ↦ₛ sl bs o1 n1) ∗
        ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗ G ∧
      ∀ new : List (BitVec 8), new.length = n1 →
        (a ↦ₛ splice bs o1 new) = ((a + BitVec.ofNat 64 o1) ↦ₛ new) ∗
          ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗ G := by
  refine ⟨(a ↦ₛ bs.take o1) ∗ ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ sl bs (o1 + n1) (o2 - (o1 + n1))) ∗
    ((a + BitVec.ofNat 64 (o2 + n2)) ↦ₛ bs.drop (o2 + n2)), ?_, ?_⟩
  all_goals
    have tail : ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ bs.drop (o1 + n1)) =
        ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ sl bs (o1 + n1) (o2 - (o1 + n1))) ∗
        ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗
        ((a + BitVec.ofNat 64 (o2 + n2)) ↦ₛ bs.drop (o2 + n2)) := by
      rw [pointsToBytes_split _ (bs.drop (o1 + n1)) (o2 - (o1 + n1)) (by simp; omega),
        List.drop_drop, add_add_ofNat, show o1 + n1 + (o2 - (o1 + n1)) = o2 by omega,
        pointsToBytes_split _ (bs.drop o2) n2 (by simp; omega), List.drop_drop, add_add_ofNat]
  · rw [carve a bs o1 n1 (by omega)]
    unfold hole
    rw [tail]; ac_rfl
  · intro new hn
    rw [← uncarve a bs new o1 n1 (by omega) hn]
    unfold hole
    rw [tail]; ac_rfl

/-! ## Stores to the context -/

/-! ## Returning -/

end AesGcmAll128.B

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


theorem memRegion_range (a : BitVec 64) (n : Nat) :
    UserSpace.within (memRegion a n) ⊢ ⌜0 < n → UserSpace.Range a n⌝ ∗ memRegion a n := by
  intro h ⟨hh, hok⟩
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hh
  have hr : h = regionHeap a n m := hm
  refine SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
    (Heap.union_empty_left h).symm, ⟨rfl, fun hn => ?_⟩, SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩⟩
  refine UserSpace.range_of_owns hok hn fun i hi => ?_
  rw [hr]
  simp only [regionHeap]
  have : InRegion a n (a + BitVec.ofNat 64 i) := by
    unfold InRegion
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hi
  simp [this]

theorem memRegion_within (a : BitVec 64) (n : Nat) :
    ⌜UserSpace.Range a n⌝ ∗ memRegion a n ⊢ UserSpace.within (memRegion a n) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨he, hr⟩, hm⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hm
  have e1 : h₁ = Heap.empty := he
  subst e1
  rw [Heap.union_empty_left]
  refine ⟨SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩, ?_⟩
  have hr' : h₂ = regionHeap a n m := hm
  intro x hx
  rcases hx with hx | hx
  · rw [hr'] at hx
    simp only [regionHeap] at hx
    by_cases hin : InRegion a n x
    · unfold UserSpace.Addr
      unfold InRegion at hin
      unfold UserSpace.Range at hr
      have hxa : x = a + (x - a) := by bv_omega
      have := congrArg BitVec.toNat hxa
      rw [BitVec.toNat_add] at this
      have hlt := (x - a).isLt
      have ha := a.isLt
      omega
    · simp [hin] at hx
  · rw [hr'] at hx; simp [regionHeap] at hx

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

theorem Range_mono {a : BitVec 64} {n k : Nat} (h : UserSpace.Range a n) (hk : k ≤ n) :
    UserSpace.Range a k := by
  unfold UserSpace.Range at *; omega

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

theorem Bnd_memRegion (a : BitVec 64) (n : Nat) (h : UserSpace.Range a n) : Bnd (memRegion a n) := by
  intro x hx
  have := AesGcmAllArm.memRegion_within a n x
    (SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, x, Heap.disjoint_empty_left x,
      (Heap.union_empty_left x).symm, ⟨rfl, h⟩, hx⟩)
  exact this.2


theorem Bnd_memRegion' (a : BitVec 64) (n : Nat) (h : 0 < n → UserSpace.Range a n) :
    Bnd (memRegion a n) := by
  by_cases hn : n = 0
  · subst hn
    intro x hx
    obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hx
    have hr : x = regionHeap a 0 m := hm
    intro y hy
    rcases hy with hy | hy <;> rw [hr] at hy <;> simp [regionHeap, InRegion] at hy
  · exact Bnd_memRegion a n (h (by omega))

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

theorem rng_memRegion {a : BitVec 64} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (memRegion a n) ∗ F) (hn : 0 < n) : UserSpace.Range a n := by
  have := sat_sep_mono h (AesGcmAllArm.memRegion_range a n)
  rw [sepConj_assoc, sat_pure_sep] at this
  exact this.1 hn

theorem rng_stack {s : State} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (stackFrame s n) ∗ F) (hn : 0 < n) :
    UserSpace.Range (s.sp - BitVec.ofNat 64 n) n := rng_memRegion h hn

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

abbrev Word := List (BitVec 8)

/-- The temporary word of Algorithm 2 for index `i`. -/
def temp (nk i : Nat) (prev : Word) : Word :=
  if i % nk = 0 then xorBytes (subWord (rotWord prev)) (rcon (i / nk))
  else if 6 < nk ∧ i % nk = 4 then subWord prev
  else prev

def kstep (nk : Nat) (w : List Word) (k : Nat) : List Word :=
  w ++ [xorBytes (w.getD (nk + k - nk) []) (temp nk (nk + k) (w.getLastD []))]

def kw0 (key : List (BitVec 8)) : List Word :=
  (List.range (key.length / 4)).map fun i => (key.drop (4 * i)).take 4

def kfold (key : List (BitVec 8)) (n : Nat) : List Word :=
  (List.range n).foldl (kstep (key.length / 4)) (kw0 key)

theorem keyExpansion_eq (key : List (BitVec 8)) :
    keyExpansion key = kfold key (4 * (key.length / 4 + 6) + 4 - key.length / 4) := rfl

theorem kfold_succ (key : List (BitVec 8)) (n : Nat) :
    kfold key (n + 1) = kstep (key.length / 4) (kfold key n) n := by
  simp [kfold, List.range_succ, List.foldl_append]

theorem kw0_length (key : List (BitVec 8)) : (kw0 key).length = key.length / 4 := by simp [kw0]

theorem kfold_length (key : List (BitVec 8)) (n : Nat) :
    (kfold key n).length = key.length / 4 + n := by
  induction n with
  | zero => simp [kfold, kw0_length]
  | succ n ih => rw [kfold_succ]; simp [kstep, ih]; omega

/-- Word `i` of the expanded key (independent of how far the fold has run). -/
def W (key : List (BitVec 8)) (i : Nat) : Word := (kfold key i).getD i []

theorem kfold_getD (key : List (BitVec 8)) (i n : Nat) (hk : 0 < key.length / 4)
    (h : i < key.length / 4 + n) :
    (kfold key n).getD i [] = W key i := by
  have stab : ∀ n m, i < key.length / 4 + n → n ≤ m →
      (kfold key m).getD i [] = (kfold key n).getD i [] := by
    intro n m hn hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [kfold_succ, kstep, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [kfold_length]; omega), ← List.getD_eq_getElem?_getD, ih]
  unfold W
  by_cases hi : n ≤ i
  · exact (stab n i h hi).symm
  · exact stab i n (by omega) (by omega)

theorem W_init (key : List (BitVec 8)) (i : Nat) (h : i < key.length / 4) :
    W key i = (key.drop (4 * i)).take 4 := by
  rw [← kfold_getD key i 0 (by omega) (by omega)]
  simp [kfold, kw0, h]

theorem W_rec (key : List (BitVec 8)) (i : Nat) (hk : 0 < key.length / 4) (h : key.length / 4 ≤ i) :
    W key i = xorBytes (W key (i - key.length / 4)) (temp (key.length / 4) i (W key (i - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = key.length / 4 + n := ⟨i - key.length / 4, by omega⟩
  rw [← kfold_getD key (key.length / 4 + n) (n + 1) hk (by omega), kfold_succ, kstep,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [kfold_length]),
    kfold_length]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have h1 : key.length / 4 + n - key.length / 4 = n := by omega
  rw [h1, kfold_getD key n n hk (by omega)]
  congr 2
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, kfold_length,
    ← List.getD_eq_getElem?_getD, kfold_getD key _ n hk (by omega)]

theorem keyExpansion_eq_map (key : List (BitVec 8)) (hk : 0 < key.length / 4) :
    keyExpansion key = (List.range (4 * (key.length / 4 + 7 - 1) + 4)).map (W key) ∨
      4 * (key.length / 4 + 6) + 4 < key.length / 4 := by
  by_cases h : key.length / 4 ≤ 4 * (key.length / 4 + 6) + 4
  · left
    apply List.ext_getElem
    · rw [keyExpansion_eq, kfold_length]; simp; omega
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, ← kfold_getD key i
        (4 * (key.length / 4 + 6) + 4 - key.length / 4) hk
        (by rw [keyExpansion_eq, kfold_length] at h1; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← keyExpansion_eq]; exact h1)]
      rfl
  · right; omega

theorem W_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < 4 * (key.length / 4 + 6) + 4) : (W key i).length = 4 := by
  have hk0 : 4 ≤ key.length / 4 ∧ key.length % 4 = 0 := by
    rcases hk with h | h | h <;> omega
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < key.length / 4
    · rw [W_init key i h]; simp; omega
    · rw [W_rec key i (by omega) (by omega)]
      have a := ih (i - key.length / 4) (by omega) (by omega)
      have b := ih (i - 1) (by omega) (by omega)
      have t : (temp (key.length / 4) i (W key (i - 1))).length = 4 := by
        unfold temp
        split
        · simp [xorBytes, subWord, rotWord, rcon, b]
        · split
          · simp [subWord, b]
          · exact b
      simp [xorBytes, a, t]

theorem flatten_map_range_length (f : Nat → Word) (n : Nat) (h : ∀ i < n, (f i).length = 4) :
    ((List.range n).map f).flatten.length = 4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ih (fun i hi => h i (by omega))]
    simp [h n (by omega)]; omega

theorem expandedKey_eq (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    expandedKey key = ((List.range (4 * (key.length / 4 + 6) + 4)).map (W key)).flatten := by
  have hk0 : 4 ≤ key.length / 4 := by rcases hk with h | h | h <;> omega
  unfold expandedKey
  rcases keyExpansion_eq_map key (by omega) with h | h
  · rw [h, show 4 * (key.length / 4 + 7 - 1) + 4 = 4 * (key.length / 4 + 6) + 4 by omega]
  · omega

theorem expandedKey_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (expandedKey key).length = 16 * (key.length / 4 + 7) := by
  rw [expandedKey_eq key hk, flatten_map_range_length _ _ (fun i hi => W_length key hk i hi)]
  omega

/-! ## Register operations on byte lists -/

end AesGcmDebianAll.V8Key

end
end

section
section
/-! # The calls through the context: GHASH functions and the block function, for every configuration

`call_gmult`, `call_ghash` and `call_block` call the function whose address the context holds
(`ctx->funcs.gmult`, `ctx->funcs.ghash`, `ctx->block`), given as the address `tgt` of the function the
configuration `cfg` selects (`GhashRep`, `gcmRepAll`), and return the effect on the context bytes `cb`.
Each needs the `UserSpace.Range` of the context and `Bnd (roData pl)` (`B_Within`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197

/-- The number of `Htable` bytes at offset 96 of the context for the GHASH implementation. -/
def htLen (pm : Bool) : Nat := if pm then 192 else 256

/-- The `Htable` bytes at offset 96 for the GHASH implementation. -/
def htab (pm : Bool) (H : BitVec 128) : List (BitVec 8) := if pm then htable H else htable4 H

theorem htab_length (pm : Bool) (H : BitVec 128) : (htab pm H).length = htLen pm := by
  cases pm <;> rfl

theorem bytesOfBlock_length (y : BitVec 128) : (bytesOfBlock y).length = 16 := by
  simp [bytesOfBlock]

theorem ghashFrom_length (H : BitVec 128) (a b : List (BitVec 8)) : (ghashFrom H a b).length = 16 :=
  bytesOfBlock_length _

/-- The name of the GHASH multiply for the implementation. -/
def gmultName (pm : Bool) : String :=
  if pm then "gcm_gmult_v8" else "gcm_gmult_4bit [libcrypto_lib_gcm128]"

/-- The name of the GHASH update for the implementation. -/
def ghashName (pm : Bool) : String :=
  if pm then "gcm_ghash_v8" else "gcm_ghash_4bit [libcrypto_lib_gcm128]"

theorem fn_gmult_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_v8" = pl.base + BitVec.ofNat 64 0x37b0 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_ghash_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8" = pl.base + BitVec.ofNat 64 0x3820 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_gmult_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 0xe340 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_ghash_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 0xe440 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_encrypt_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "aes_v8_encrypt" = pl.base + BitVec.ofNat 64 0x2a0 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_encrypt_c (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "AES_encrypt" = pl.base + BitVec.ofNat 64 0x111c0 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)


section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {sb : State}
  {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c : BitVec 64} {cb : List (BitVec 8)}
  {F : SepProp}

theorem steps_cl' {p : Program} {s : State} {sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := AesGcmAllGcm128Frozen.steps_cl h p hL

/-- `gmult(ctx + 64, ctx + 96)` through `ctx->funcs.gmult`: for the GHASH implementation `pm`. -/
theorem call_gmult (hE : EnvOk pl ex) {pm : Bool} (hcpu : pm = true → ReqPmull cpu) {H : BitVec 128}
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (gmultName pm))
    (h0 : r 0#5 = c + 64#64) (h1 : r 1#5 = c + 96#64) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (ht : sl cb 96 (htLen pm) = htab pm H)
    (hrc : UserSpace.Range c 448) (hro : Bnd (roData pl))
    (hm : m ⊨ (c ↦ₛ cb) ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 64 (bytesOfBlock (mul (blockOfBytes (sl cb 64 16)) H))) ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hL : 96 + htLen pm ≤ 448 := by cases pm <;> decide
  obtain ⟨G, e1, e2⟩ := carve2 c cb 64 16 96 (htLen pm) (by omega) (by omega)
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
  have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
  have r64 : UserSpace.Range (c + 64#64) 16 := Range_add_ofNat hrc (o := 64) (by omega)
  have r96 : UserSpace.Range (c + 96#64) (htLen pm) := Range_add_ofNat hrc (o := 96) (by omega)
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  cases pm with
  | true =>
    have hrq := hcpu rfl
    have ht' : sl cb 96 (htLen true) = htable H := by simpa [htab] using ht
    refine call_internal (cpu := cpu) (false, H, sl cb 64 16) publicOk_gcm_gmult_v8.2 hE
      (off := 0x37b0) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_gmult_v8 pl)) (G ∗ F) hrun hal hCL hpc
      ?_ ?_
    · simp only [onCpu, withPure, gmultSpec, e0, e1', bytesIn, Bool.false_eq_true, if_false,
        sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro)))
        · rw [hxl]; exact r64
        · rw [show (htable H).length = 192 from rfl]; exact r96
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hxl, ?_⟩
        rw [e1, ht'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, gmultSpec, e0, e1', bytesIn, Bool.false_eq_true, if_false,
        sepConj_assoc] at hpost
      rw [e2 _ (bytesOfBlock_length _), ht']
      exact Satisfies.of_eq hpost (by ac_rfl)
  | false =>
    have ht' : sl cb 96 (htLen false) = htable4 H := by simpa [htab] using ht
    refine call_internal (cpu := cpu) (false, H, sl cb 64 16) internalOk_gcm_gmult_4bit hE
      (off := 0xe340) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_gmult_4 pl)) (G ∗ F) hrun hal hCL hpc
      ?_ ?_
    · simp only [gmult4Spec, e0, e1', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro))
        · rw [hxl]; exact r64
        · rw [show (htable4 H).length = 256 from rfl]; exact r96
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hxl, ?_⟩
        rw [e1, ht'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [gmult4Spec, e0, e1', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc] at hpost
      rw [e2 _ (bytesOfBlock_length _), ht']
      exact Satisfies.of_eq hpost (by ac_rfl)

theorem ghash_split (c : BitVec 64) (cb HT : List (BitVec 8)) (n L : Nat) (hn : n ≤ 48)
    (hL : L ≤ 304) (hcb : cb.length = 448) (hHT : HT.length = L) (ht : sl cb 96 L = HT) :
    ((c + BitVec.ofNat 64 96) ↦ₛ sl cb 96 (304 + n)) =
      ((c + BitVec.ofNat 64 96) ↦ₛ HT) ∗
      ((c + BitVec.ofNat 64 (96 + L)) ↦ₛ sl cb (96 + L) (304 - L)) ∗
      ((c + BitVec.ofNat 64 400) ↦ₛ sl cb 400 n) := by
  have e1 : 304 + n = L + ((304 - L) + n) := by omega
  have e400 : 96 + L + (304 - L) = 400 := by omega
  rw [e1, sl_append_sl, sl_append_sl, ht, pointsToBytes_append, pointsToBytes_append, hHT,
    sl_length _ _ _ (by omega), add_add_ofNat, add_add_ofNat, e400]

/-- `ghash(ctx + 64, ctx + 96, ctx + 400, n)` through `ctx->funcs.ghash`. -/
theorem call_ghash (hE : EnvOk pl ex) {pm : Bool} (hcpu : pm = true → ReqPmull cpu) {H : BitVec 128}
    (n : Nat) (hn : 16 ≤ n) (hn2 : n ≤ 48) (hn3 : n % 16 = 0)
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (ghashName pm))
    (h0 : r 0#5 = c + 64#64) (h1 : r 1#5 = c + 96#64) (h2 : r 2#5 = c + 400#64)
    (h3 : (r 3#5).toNat = n) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (ht : sl cb 96 (htLen pm) = htab pm H)
    (hrc : UserSpace.Range c 448) (hro : Bnd (roData pl))
    (hm : m ⊨ (c ↦ₛ cb) ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 64 (ghashFrom H (sl cb 64 16) (sl cb 400 n))) ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hL : htLen pm ≤ 304 := by cases pm <;> decide
  obtain ⟨G, e1, e2⟩ := carve2 c cb 64 16 96 (304 + n) (by omega) (by omega)
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  have hml : (sl cb 400 n).length = n := sl_length _ _ _ (by omega)
  have split := ghash_split c cb (htab pm H) n (htLen pm) hn2 hL hcb (htab_length pm H) ht
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
  have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
  have e2' : (mkS sb tgt r sp ps m v).readReg64 .x2 = c + 400#64 := h2
  have e3' : (mkS sb tgt r sp ps m v).readReg64 .x3 = r 3#5 := rfl
  have r64 : UserSpace.Range (c + 64#64) 16 := Range_add_ofNat hrc (o := 64) (by omega)
  have r96 : UserSpace.Range (c + 96#64) (htLen pm) :=
    Range_add_ofNat hrc (o := 96) (by omega)
  have r400 : UserSpace.Range (c + 400#64) n := Range_add_ofNat hrc (o := 400) (by omega)
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  have hlen : (r 3#5).toNat = (sl cb 400 n).length := by rw [h3, hml]
  cases pm with
  | true =>
    have hrq := hcpu rfl
    have ht' : sl cb 96 (htLen true) = htable H := by simpa [htab] using ht
    have split' : ((c + BitVec.ofNat 64 96) ↦ₛ sl cb 96 (304 + n)) =
        ((c + BitVec.ofNat 64 96) ↦ₛ htable H) ∗
        ((c + BitVec.ofNat 64 (96 + htLen true)) ↦ₛ sl cb (96 + htLen true) (304 - htLen true)) ∗
        ((c + BitVec.ofNat 64 400) ↦ₛ sl cb 400 n) := by simpa [htab] using split
    refine call_internal (cpu := cpu) (false, false, H, sl cb 64 16, sl cb 400 n)
      publicOk_gcm_ghash_v8.2 hE
      (off := 0x3820) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_ghash_v8 pl))
      (((c + BitVec.ofNat 64 (96 + htLen true)) ↦ₛ sl cb (96 + htLen true) (304 - htLen true)) ∗
        G ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [onCpu, withPure, ghashSpec, e0, e1', e2', e3', bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro))))
        · rw [hxl]; exact r64
        · rw [show (htable H).length = 192 from rfl]; exact r96
        · rw [hml]; exact r400
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hxl, hlen, by omega, by omega⟩, ?_⟩
        rw [e1, split'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, ghashSpec, e0, e1', e2', bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc] at hpost
      rw [e2 _ (ghashFrom_length _ _ _), split']
      exact Satisfies.of_eq hpost (by ac_rfl)
  | false =>
    have ht' : sl cb 96 (htLen false) = htable4 H := by simpa [htab] using ht
    have split' : ((c + BitVec.ofNat 64 96) ↦ₛ sl cb 96 (304 + n)) =
        ((c + BitVec.ofNat 64 96) ↦ₛ htable4 H) ∗
        ((c + BitVec.ofNat 64 (96 + htLen false)) ↦ₛ sl cb (96 + htLen false) (304 - htLen false)) ∗
        ((c + BitVec.ofNat 64 400) ↦ₛ sl cb 400 n) := by simpa [htab] using split
    refine call_internal (cpu := cpu) (false, false, H, sl cb 64 16, sl cb 400 n)
      internalOk_gcm_ghash_4bit hE
      (off := 0xe440) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_ghash_4 pl))
      (((c + BitVec.ofNat 64 (96 + htLen false)) ↦ₛ sl cb (96 + htLen false) (304 - htLen false)) ∗
        G ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [ghash4Spec, e0, e1', e2', e3', bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro)))
        · rw [hxl]; exact r64
        · rw [show (htable4 H).length = 256 from rfl]; exact r96
        · rw [hml]; exact r400
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hxl, hlen, by omega, by omega⟩, ?_⟩
        rw [e1, split'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [ghash4Spec, e0, e1', e2', bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc] at hpost
      rw [e2 _ (ghashFrom_length _ _ _), split']
      exact Satisfies.of_eq hpost (by ac_rfl)

theorem encrypt_length_k (key p : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (Fips197.encrypt key p).length = 16 := by
  have el := AesGcmDebianAll.V8Key.expandedKey_length key hk
  unfold Fips197.encrypt cipher xorBytes
  simp only [List.length_zipWith, List.length_take, List.length_drop, el]
  have : (shiftRows (subBytes (List.foldl
      (fun s j => List.zipWith (· ^^^ ·) (mixColumns (shiftRows (subBytes s)))
        (List.take 16 (List.drop (16 * (j + 1)) (expandedKey key))))
      (List.zipWith (· ^^^ ·) p (List.take 16 (List.drop (16 * 0) (expandedKey key))))
      (List.range (rounds key.length - 1))))).length = 16 := by simp [shiftRows]
  rw [this]
  unfold rounds
  unfold KeyLenOk at hk
  omega

theorem keyLenOk_of (impl : AesImpl) {key ks : List (BitVec 8)} (h : KeyOk impl key ks) :
    KeyLenOk key.length := by
  cases impl
  · exact h.1
  · exact h.1

/-- The stack frame the block function of the implementation uses (`AES_encrypt`: 80 bytes). -/
def blockFrame (impl : AesImpl) (sp : BitVec 64) : SepProp :=
  match impl with
  | .v8 => emp
  | .c => memRegion (sp - BitVec.ofNat 64 80) 80

theorem reqPmull_of {cfg : GcmCfg} (h : CfgCpu cpu cfg) : cfg.pmull = true → ReqPmull cpu :=
  fun hp => ⟨h.1, h.2.2 hp⟩

theorem reqAes_of {cfg : GcmCfg} (h : CfgCpu cpu cfg) : cfg.impl = .v8 → ReqAes cpu :=
  fun hp => ⟨h.1, h.2.1 hp⟩

end

theorem ghashRep_ht {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h : GhashRep pl pm H cb) : sl cb 96 (htLen pm) = htab pm H := by
  cases pm
  · exact h.1
  · exact h.1

theorem ghashRep_360 {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h : GhashRep pl pm H cb) :
    uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl (ghashName pm)).toNat := by
  cases pm
  · exact h.2.1
  · exact h.2.1

theorem ghashRep_368 {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h : GhashRep pl pm H cb) :
    uAt 8 cb 368 = (opensslDebianAesGcmAllLib.fnAddr pl (gmultName pm)).toNat := by
  cases pm
  · exact h.2.2
  · exact h.2.2

theorem ghashRep_mk {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h1 : sl cb 96 (htLen pm) = htab pm H)
    (h2 : uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl (ghashName pm)).toNat)
    (h3 : uAt 8 cb 368 = (opensslDebianAesGcmAllLib.fnAddr pl (gmultName pm)).toNat) :
    GhashRep pl pm H cb := by
  cases pm
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h1, h2, h3⟩

end AesGcmAll128.B

end
end

section
section
/-! # Byte-string facts used by `finish` and `setiv` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem blockFold_xor : ∀ (a b : List (BitVec 8)) (x y : BitVec 128), a.length = b.length →
    (xorBytes a b).foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) (x ^^^ y) =
      a.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) x ^^^
      b.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) y
  | [], [], _, _, _ => rfl
  | p :: a, q :: b, x, y, h => by
    have e : ((x ^^^ y) <<< 8) ||| (p ^^^ q).setWidth 128 =
        ((x <<< 8) ||| p.setWidth 128) ^^^ ((y <<< 8) ||| q.setWidth 128) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth]
      by_cases h8 : i < 8
      · simp [h8, hi]
      · rw [BitVec.getLsbD_of_ge p i (by omega), BitVec.getLsbD_of_ge q i (by omega)]
        simp [h8, hi]
    show (xorBytes a b).foldl _ (((x ^^^ y) <<< 8) ||| (p ^^^ q).setWidth 128) = _
    rw [e]
    exact blockFold_xor a b _ _ (by simpa using h)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem blockOfBytes_xor (a b : List (BitVec 8)) (h : a.length = b.length) :
    blockOfBytes (xorBytes a b) = blockOfBytes a ^^^ blockOfBytes b := by
  have := blockFold_xor a b 0#128 0#128 h
  simpa [blockOfBytes] using this

theorem xorBytes_zeros (a : List (BitVec 8)) (n : Nat) (h : a.length = n) :
    xorBytes a (List.replicate n 0) = a := by
  subst h
  induction a with
  | nil => rfl
  | cons x a ih =>
    show (x ^^^ 0) :: xorBytes a (List.replicate a.length 0) = x :: a
    rw [ih]; simp

theorem chunks16_one (t : List (BitVec 8)) (h : t.length = 16) : chunks16 t = [t] := by
  unfold chunks16
  rw [h]
  simp [List.range_succ, List.take_of_length_le (show t.length ≤ 16 by omega)]

theorem ghash_snoc (H : BitVec 128) (P t : List (BitVec 8)) (hP : P.length % 16 = 0)
    (ht : t.length = 16) :
    ghashBytes H (P ++ t) = Sp80038D.mul (ghashBytes H P ^^^ blockOfBytes t) H := by
  unfold ghashBytes ghash
  rw [chunks16_append P t (P.length / 16) (by omega), List.map_append, List.foldl_append,
    chunks16_one t ht]
  rfl

theorem ghash_nil (H : BitVec 128) : ghashBytes H [] = 0#128 := rfl

theorem ghashFrom_nil_start (H : BitVec 128) (t : List (BitVec 8)) :
    ghashFrom H (bytesOfBlock 0#128) t = bytesOfBlock (ghashBytes H t) := by
  have := ghashFrom_ghashBytes H [] t rfl
  simpa [ghash_nil] using this

theorem zeroPad16_of_mod (A : List (BitVec 8)) (h : A.length % 16 = 0) : zeroPad16 A = A := by
  simp [zeroPad16, h]

theorem aadXi_length (H : BitVec 128) (A : List (BitVec 8)) : (aadXi H A).length = 16 := by
  simp only [aadXi, xorBytes, List.length_zipWith, bytesOfBlock_length, List.length_append,
    List.length_drop, List.length_replicate]
  omega

theorem aadXi_whole (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 = 0) :
    aadXi H A = bytesOfBlock (ghashBytes H (zeroPad16 A)) := by
  have e : 16 * (A.length / 16) = A.length := by omega
  unfold aadXi
  rw [e, List.take_length, List.drop_length, List.nil_append, h, zeroPad16_of_mod A h,
    Nat.sub_zero, xorBytes_zeros _ _ (bytesOfBlock_length _)]

theorem aadXi_part (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 ≠ 0) :
    Sp80038D.mul (blockOfBytes (aadXi H A)) H = ghashBytes H (zeroPad16 A) := by
  have tl : (A.drop (16 * (A.length / 16)) ++ List.replicate (16 - A.length % 16) 0).length
      = 16 := by
    simp; omega
  have wl : (A.take (16 * (A.length / 16))).length % 16 = 0 := by
    rw [List.length_take]; omega
  unfold aadXi
  rw [blockOfBytes_xor _ _ (by rw [bytesOfBlock_length, tl]), blockOfBytes_bytesOfBlock,
    ← ghash_snoc H _ _ wl tl, ← List.append_assoc, List.take_append_drop]
  unfold zeroPad16
  rw [show (16 - A.length % 16) % 16 = 16 - A.length % 16 by omega]

/-! ## Vector loads from the context -/

/-! ## The tag -/

end AesGcmAll128.B

end
end

section
section
/-! # Counter blocks, key stream and pending GHASH of the block-at-a-time functions -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000

namespace AesGcm128.D

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-! ## The 32-bit counter -/

/-- `REV` on a 32-bit register. -/
def brev32 (w : BitVec 32) : BitVec 32 :=
  (rev32_64 (w.zeroExtend 64)).truncate 32

theorem leBytes_brev32 (w : BitVec 32) :
    leBytes 4 (brev32 w) = [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8,
      w.extractLsb' 0 8] := by
  simp only [leBytes, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true, brev32, rev32_64]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.zeroExtend_eq_setWidth]
    interval_cases i <;> simp

theorem eq_of_bytes4 (a b : BitVec 32) (h : ∀ j < 4, a.extractLsb' (8 * j) 8 = b.extractLsb' (8 * j) 8) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun v : BitVec 8 => v.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb'] at this
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  simpa [show i % 8 < 8 by omega] using this

theorem brev32_brev32 (w : BitVec 32) : brev32 (brev32 w) = w := by
  refine eq_of_bytes4 _ _ fun j hj => ?_
  have e : ∀ u : BitVec 32, (leBytes 4 (brev32 u))[j]'(by rw [leBytes_length]; exact hj) =
      u.extractLsb' (8 * (3 - j)) 8 := by
    intro u
    simp only [leBytes_brev32]
    interval_cases j <;> rfl
  have h1 := e (brev32 w)
  rw [leBytes_getElem] at h1
  rw [h1]
  have h2 : (leBytes 4 (brev32 w))[3 - j]'(by rw [leBytes_length]; omega) =
      w.extractLsb' (8 * j) 8 := by
    simp only [leBytes_brev32]
    interval_cases j <;> rfl
  rwa [leBytes_getElem] at h2

theorem inc32_lo (J : BitVec 128) : (inc32 J).extractLsb' 0 32 = J.extractLsb' 0 32 + 1#32 := by
  unfold inc32
  have e : (J + 1#128).extractLsb' 0 32 = J.extractLsb' 0 32 + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_add]
  rw [← e]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  interval_cases i <;> simp

theorem inc32_hi (J : BitVec 128) (k : Nat) (hk : 32 ≤ k) (hk2 : k + 8 ≤ 128) :
    (inc32 J).extractLsb' k 8 = J.extractLsb' k 8 := by
  unfold inc32
  have m : ∀ i, 32 ≤ i → (0xffffffff#128 : BitVec 128).getLsbD i = false := by
    intro i hi
    rw [show (0xffffffff#128 : BitVec 128) = (BitVec.allOnes 32).setWidth 128 from rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge (BitVec.allOnes 32) i hi, Bool.and_false]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, m (k + i) (by omega)]
  simp [show k + i < 128 by omega]

theorem bytesOfBlock_list (y : BitVec 128) : bytesOfBlock y = [y.extractLsb' 120 8,
    y.extractLsb' 112 8, y.extractLsb' 104 8, y.extractLsb' 96 8, y.extractLsb' 88 8,
    y.extractLsb' 80 8, y.extractLsb' 72 8, y.extractLsb' 64 8, y.extractLsb' 56 8,
    y.extractLsb' 48 8, y.extractLsb' 40 8, y.extractLsb' 32 8, y.extractLsb' 24 8,
    y.extractLsb' 16 8, y.extractLsb' 8 8, y.extractLsb' 0 8] := rfl

theorem extract_low (X : BitVec 128) (k : Nat) (hk : k + 8 ≤ 32) :
    (X.extractLsb' 0 32).extractLsb' k 8 = X.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add]
  simp [hi, show k + i < 32 by omega]

/-- Storing the byte-reversed counter at offset 12 of the counter block applies `inc_32`. -/
theorem bytesOfBlock_inc32 (J : BitVec 128) :
    splice (bytesOfBlock J) 12 (leBytes 4 (brev32 (J.extractLsb' 0 32 + 1#32))) =
      bytesOfBlock (inc32 J) := by
  rw [leBytes_brev32, ← inc32_lo]
  rw [bytesOfBlock_list J, bytesOfBlock_list (inc32 J), inc32_hi J 120 (by omega) (by omega),
    inc32_hi J 112 (by omega) (by omega), inc32_hi J 104 (by omega) (by omega),
    inc32_hi J 96 (by omega) (by omega), inc32_hi J 88 (by omega) (by omega),
    inc32_hi J 80 (by omega) (by omega), inc32_hi J 72 (by omega) (by omega),
    inc32_hi J 64 (by omega) (by omega), inc32_hi J 56 (by omega) (by omega),
    inc32_hi J 48 (by omega) (by omega), inc32_hi J 40 (by omega) (by omega),
    inc32_hi J 32 (by omega) (by omega), extract_low _ 24 (by omega), extract_low _ 16 (by omega),
    extract_low _ 8 (by omega), extract_low _ 0 (by omega)]
  rfl

theorem bytesOfBlock_tail (X : BitVec 128) :
    sl (bytesOfBlock X) 12 4 = leBytes 4 (brev32 (X.extractLsb' 0 32)) := by
  rw [leBytes_brev32, bytesOfBlock_list]
  rw [extract_low _ 24 (by omega), extract_low _ 16 (by omega), extract_low _ 8 (by omega),
    extract_low _ 0 (by omega)]
  rfl

theorem incN_succ (n : Nat) (X : BitVec 128) : incN (n + 1) X = inc32 (incN n X) := by
  induction n generalizing X with
  | zero => rfl
  | succ k ih => exact ih (inc32 X)

/-- The low word of the `n`-th counter block. -/
def ctrW (J : BitVec 128) (n : Nat) : BitVec 32 := (incN n J).extractLsb' 0 32

theorem ctrW_succ (J : BitVec 128) (n : Nat) : ctrW J (n + 1) = ctrW J n + 1#32 := by
  unfold ctrW; rw [incN_succ, inc32_lo]

theorem ctrW_add (J : BitVec 128) (n k : Nat) : ctrW J (n + k) = ctrW J n + BitVec.ofNat 32 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, ctrW_succ, ih, BitVec.add_assoc,
      ← BitVec.ofNat_add]

theorem yi_step (J : BitVec 128) (n : Nat) :
    splice (bytesOfBlock (incN n J)) 12 (leBytes 4 (brev32 (ctrW J (n + 1)))) =
      bytesOfBlock (incN (n + 1) J) := by
  rw [ctrW_succ, incN_succ]
  exact bytesOfBlock_inc32 _

/-! ## The key stream -/

theorem gctr_fold (E : BitVec 128 → List (BitVec 8)) (c : BitVec 128) (L : List (List (BitVec 8))) :
    ∀ (k : Nat) (acc : List (BitVec 8)),
    (L.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
      (acc.1 ++ xorBytes Xi (E acc.2), inc32 acc.2)) (acc, incN k c)).1 =
    acc ++ ((L.zipIdx k).flatMap fun p => xorBytes p.1 (E (incN p.2 c))) := by
  induction L with
  | nil => intro k acc; simp
  | cons a L ih =>
    intro k acc
    simp only [List.foldl_cons, ← incN_succ, List.zipIdx_cons, List.flatMap_cons]
    rw [ih (k + 1), List.append_assoc]

theorem gctr_eq_flatMap (key x : List (BitVec 8)) (icb : BitVec 128) :
    gctr key icb x =
      (chunks16 x).zipIdx.flatMap fun p => xorBytes p.1 (encrypt key (bytesOfBlock (incN p.2 icb))) := by
  have h := gctr_fold (fun b => encrypt key (bytesOfBlock b)) icb (chunks16 x) 0 []
  rw [show incN 0 icb = icb from rfl, List.nil_append] at h
  exact h

theorem flat16_getElem? (f : Nat → List (BitVec 8)) (hf : ∀ i, (f i).length ≤ 16) :
    ∀ (n : Nat), (∀ i, i + 1 < n → (f i).length = 16) → ∀ j, j / 16 < n →
      ((List.range n).flatMap f)[j]? = (f (j / 16))[j % 16]? := by
  intro n
  induction n with
  | zero => intro _ j h; omega
  | succ n ih =>
    intro h16 j hj
    have hlen : ∀ m, m ≤ n → ((List.range m).flatMap f).length = 16 * m := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        rw [List.range_succ, List.flatMap_append, List.length_append, ihm (by omega)]
        simp [h16 m (by omega)]; omega
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : j / 16 < n
    · rw [List.getElem?_append_left (by rw [hlen n (Nat.le_refl _)]; omega)]
      exact ih (fun i hi => h16 i (by omega)) j h
    · have e : j / 16 = n := by omega
      rw [List.getElem?_append_right (by rw [hlen n (Nat.le_refl _)]; omega), hlen n (Nat.le_refl _),
        show j - 16 * n = j % 16 by omega, e]

section
variable {key : List (BitVec 8)} (hks : KeyLenOk key.length)
include hks

theorem E_length (p : List (BitVec 8)) : (Fips197.encrypt key p).length = 16 :=
  encrypt_length_k key p hks

theorem gctr_zeros_getElem? (icb : BitVec 128) (n j : Nat) (hj : j < n) :
    (gctr key icb (List.replicate n 0))[j]? =
      (encrypt key (bytesOfBlock (incN (j / 16) icb)))[j % 16]? := by
  rw [gctr_eq_flatMap]
  have e : (chunks16 (List.replicate n (0 : BitVec 8))).zipIdx =
      (List.range ((n + 15) / 16)).map fun i => (List.replicate (min 16 (n - 16 * i)) 0, i) := by
    apply List.ext_getElem
    · simp [chunks16]
    · intro i h1 h2
      simp [chunks16, List.drop_replicate, List.take_replicate]
  have x : ∀ i, xorBytes (List.replicate (min 16 (n - 16 * i)) 0)
      (encrypt key (bytesOfBlock (incN i icb))) =
      (encrypt key (bytesOfBlock (incN i icb))).take (min 16 (n - 16 * i)) := by
    intro i
    have l := E_length hks (bytesOfBlock (incN i icb))
    apply List.ext_getElem
    · simp [xorBytes, l]
    · intro t h1 h2
      simp [xorBytes]
  rw [e, List.flatMap_map]
  simp only [x]
  rw [flat16_getElem? _ (fun i => by simp only [List.length_take]; omega) _ (fun i hi => by
    rw [List.length_take, E_length hks]; omega) j (by omega)]
  rw [List.getElem?_take, if_pos (by omega)]

end

/-- Byte `p` of the key stream of a message with pre-counter block `J`. -/
def ksb (key : List (BitVec 8)) (J : BitVec 128) (p : Nat) : BitVec 8 :=
  (encrypt key (bytesOfBlock (incN (p / 16 + 1) J))).getD (p % 16) 0

section
variable {key : List (BitVec 8)} (hks : KeyLenOk key.length) (iv : List (BitVec 8)) (off : Nat)
  (x : List (BitVec 8))
include hks

theorem ctr_getElem? (i : Nat) (hi : i < x.length) :
    (ctrBytes key iv off x)[i]? = some (x[i] ^^^ ksb key (preCounter key iv) (off + i)) := by
  unfold ctrBytes xorBytes
  rw [List.getElem?_zipWith, List.getElem?_eq_getElem hi, List.getElem?_drop,
    gctr_zeros_getElem? hks _ _ _ (by omega)]
  have l := E_length hks (bytesOfBlock (incN ((off + i) / 16) (inc32 (preCounter key iv))))
  rw [List.getElem?_eq_getElem (by omega)]
  unfold ksb
  rw [List.getD_eq_getElem?_getD, show incN ((off + i) / 16 + 1) (preCounter key iv) =
    incN ((off + i) / 16) (inc32 (preCounter key iv)) from rfl,
    List.getElem?_eq_getElem (by omega)]
  rfl

theorem ctr_length : (ctrBytes key iv off x).length = x.length := by
  apply Nat.le_antisymm
  · unfold ctrBytes xorBytes; rw [List.length_zipWith]; omega
  · by_cases h : x.length = 0
    · omega
    have := ctr_getElem? hks iv off x (x.length - 1) (by omega)
    have := (List.getElem?_eq_some_iff.mp this).1
    omega

theorem ctr_getElem (i : Nat) (hi : i < x.length) :
    (ctrBytes key iv off x)[i]'(by rw [ctr_length hks]; exact hi) =
      x[i] ^^^ ksb key (preCounter key iv) (off + i) := by
  have := ctr_getElem? hks iv off x i hi
  rw [List.getElem?_eq_getElem (by rw [ctr_length hks]; exact hi)] at this
  exact Option.some.inj this

/-- A run of bytes inside one key-stream block. -/
theorem ctr_slice (k n : Nat) (hk : k + n ≤ x.length) (a : Nat) (ha : a + n ≤ 16)
    (hoff : (off + k) % 16 = a) :
    sl (ctrBytes key iv off x) k n =
      xorBytes (sl x k n)
        (sl (encrypt key (bytesOfBlock (incN ((off + k) / 16 + 1) (preCounter key iv)))) a n) := by
  have l := E_length hks (bytesOfBlock (incN ((off + k) / 16 + 1) (preCounter key iv)))
  apply List.ext_getElem
  · simp [sl, xorBytes, ctr_length hks, l]; omega
  · intro i h1 h2
    have hi : i < n := by simp [sl] at h1; omega
    simp only [sl, xorBytes, List.getElem_take, List.getElem_drop, List.getElem_zipWith]
    rw [ctr_getElem hks iv off x (k + i) (by omega)]
    unfold ksb
    have e1 : (off + (k + i)) / 16 = (off + k) / 16 := by omega
    have e2 : (off + (k + i)) % 16 = a + i := by omega
    rw [e1, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl

end

/-! ## Pending GHASH -/

theorem ghashFrom_append (H : BitVec 128) (xi a b : List (BitVec 8)) (ha : a.length % 16 = 0) :
    ghashFrom H (ghashFrom H xi a) b = ghashFrom H xi (a ++ b) := by
  have e : ∀ (z t : List (BitVec 8)), ghashFrom H z t =
      bytesOfBlock (((chunks16 t).map blockOfBytes).foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H)
        (blockOfBytes z)) := fun _ _ => rfl
  rw [e (ghashFrom H xi a), e xi (a ++ b), e xi a, blockOfBytes_bytesOfBlock,
    AesGcmAll128.chunks16_append a b (a.length / 16) (by omega), List.map_append, List.foldl_append]

/-- With `Xi = xi`, `μ` buffered bytes in `buf` and the ciphertext so far `T`, hashing the buffer
and any completion gives the GHASH of the message. -/
def PG (H : BitVec 128) (A T xi buf : List (BitVec 8)) (μ : Nat) : Prop :=
  ∀ t : List (BitVec 8), (μ + t.length) % 16 = 0 →
    ghashFrom H xi (buf.take μ ++ t) = bytesOfBlock (ghashBytes H (zeroPad16 A ++ T ++ t))

theorem PG_push {H : BitVec 128} {A T xi buf : List (BitVec 8)} {μ : Nat} (b : BitVec 8)
    (hμ : μ < buf.length) (h : PG H A T xi buf μ) :
    PG H A (T ++ [b]) xi (buf.set μ b) (μ + 1) := by
  intro t ht
  have e : (buf.set μ b).take (μ + 1) = buf.take μ ++ [b] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hμ), List.take_set_of_le (Nat.le_refl _),
      List.getElem_set_self]
  rw [e, List.append_assoc, h ([b] ++ t) (by simp; omega)]
  simp only [List.append_assoc]

theorem PG_flush {H : BitVec 128} {A T xi buf buf' : List (BitVec 8)} {μ : Nat}
    (hμ : μ % 16 = 0) (hl : μ ≤ buf.length) (h : PG H A T xi buf μ) :
    PG H A T (ghashFrom H xi (buf.take μ)) buf' 0 := by
  intro t ht
  rw [List.take_zero, List.nil_append,
    ghashFrom_append _ _ _ _ (by rw [List.length_take]; omega), h t (by omega)]

theorem PG_blocks {H : BitVec 128} {A T xi buf buf' W : List (BitVec 8)}
    (hW : W.length % 16 = 0) (h : PG H A T xi buf 0) :
    PG H A (T ++ W) (ghashFrom H xi W) buf' 0 := by
  intro t ht
  have h1 := h (W ++ t) (by rw [List.length_append]; omega)
  rw [List.take_zero, List.nil_append] at h1 ⊢
  rw [ghashFrom_append _ _ _ _ hW, h1]
  simp only [List.append_assoc]

theorem PG_aad0 (H : BitVec 128) (A buf : List (BitVec 8)) (hA : A.length % 16 = 0) :
    PG H A [] (aadXi H A) buf 0 := by
  intro t _
  rw [List.take_zero, List.nil_append, List.append_nil, aadXi_whole H A hA, zeroPad16_of_mod A hA,
    AesGcmAll128.ghashFrom_ghashBytes H A t hA]

theorem PG_aadMul (H : BitVec 128) (A buf : List (BitVec 8)) (hA : A.length % 16 ≠ 0) :
    PG H A [] (bytesOfBlock (Sp80038D.mul (blockOfBytes (aadXi H A)) H)) buf 0 := by
  intro t _
  rw [List.take_zero, List.nil_append, List.append_nil, aadXi_part H A hA,
    AesGcmAll128.ghashFrom_ghashBytes H _ t (AesGcmAll128.zeroPad16_length_mod A)]

theorem PG_aadMove (H : BitVec 128) (A rest : List (BitVec 8)) (hA : A.length % 16 ≠ 0) :
    PG H A [] (bytesOfBlock 0#128) (aadXi H A ++ rest) 16 := by
  intro t _
  have l := B.aadXi_length H A
  have e1 : ghashFrom H (bytesOfBlock 0#128) (aadXi H A) = bytesOfBlock (ghashBytes H (zeroPad16 A)) := by
    rw [ghashFrom_nil_start]
    have := ghash_snoc H [] (aadXi H A) rfl l
    rw [List.nil_append, ghash_nil, BitVec.zero_xor, aadXi_part H A hA] at this
    rw [this]
  rw [List.take_left' l, List.append_nil, ← ghashFrom_append _ _ _ _ (by omega), e1,
    AesGcmAll128.ghashFrom_ghashBytes H _ t (AesGcmAll128.zeroPad16_length_mod A)]

end AesGcm128.D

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

theorem ex_cmp_shift (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v :=
  ex_cmp_reg n k hn hk

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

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

theorem fetch_list {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} {I : List Instr} (S : Slice F W)
    (hr : noRel F (4 * W.length) = true) (hd : W.map decode = I.map some)
    (hF : F % 4 = 0 ∧ F + 4 * W.length ≤ 79792)
    (i off : Nat) (ins : Instr) (hi : I[i]? = some ins) (hoff : off = F + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hl : W.length = I.length := by simpa using congrArg List.length hd
  obtain ⟨hiI, hi'⟩ := List.getElem?_eq_some_iff.mp hi
  have hiW : i < W.length := by omega
  have hdi : decode W[i] = some ins := by
    have := congrArg (fun l : List (Option Instr) => l[i]?) hd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hiW, hi, Option.map_some,
      Option.some.injEq] at this
    exact this
  exact fseg hP hCL S hr i off W[i] ins (List.getElem?_eq_getElem hiW) (by omega) hdi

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
/-! # The frame of the `gcm128` encryption functions on their refusal path -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

/-- Four saved pairs at offsets `0`, `16`, `32` and `o` of the frame at `T`. -/
def Cells4 (T : BitVec 64) (o : Nat) (a b c d e f g h : BitVec 64) : SepProp :=
  (T ↦₆₄ a) ∗ ((T + 8#64) ↦₆₄ b) ∗ ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗
  ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗
  ((T + BitVec.ofNat 64 o + 8#64) ↦₆₄ h)

def Rest4 (T : BitVec 64) (o P : Nat) : SepProp :=
  memRegion (T + 48#64) (o - 48) ∗ memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16)

theorem frame4 {m : Memory} {T : BitVec 64} {o P : Nat} {F : SepProp}
    (h : m ⊨ memRegion T P ∗ F) (h1 : 48 ≤ o) (h2 : o + 16 ≤ P) (hP : P < 2 ^ 32) :
    ∃ a b c d e f g i : BitVec 64, m ⊨ Cells4 T o a b c d e f g i ∗ Rest4 T o P ∗ F := by
  obtain ⟨g, i, h3⟩ := carve_pair h o (P - o - 16) (by omega) (by omega)
  have h4 := sat_sep_mono (Satisfies.of_eq h3 (Q := memRegion T o ∗
    (((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗ ((T + BitVec.ofNat 64 (o + 8)) ↦₆₄ i) ∗
      memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16) ∗ F)) (by ac_rfl))
    (show memRegion T o ⊢ memRegion T 48 ∗ memRegion (T + BitVec.ofNat 64 48) (o - 48) from by
      have := memRegion_split T 48 (o - 48) (by omega)
      rwa [show 48 + (o - 48) = o by omega] at this)
  rw [sepConj_assoc] at h4
  obtain ⟨e, f, h5⟩ := carve_pair h4 32 0 (by omega) (by omega)
  rw [memRegion_zero, emp_sepConj] at h5
  obtain ⟨c, d, h6⟩ := carve_pair (a := T) (n := 32) (Satisfies.of_eq h5
    (Q := memRegion T 32 ∗ (((T + BitVec.ofNat 64 32) ↦₆₄ e) ∗
      ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ f) ∗ memRegion (T + BitVec.ofNat 64 48) (o - 48) ∗
      ((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗ ((T + BitVec.ofNat 64 (o + 8)) ↦₆₄ i) ∗
      memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16) ∗ F)) (by ac_rfl)) 16 0 (by omega)
    (by omega)
  rw [memRegion_zero, emp_sepConj] at h6
  obtain ⟨a, b, h7⟩ := carve_pair (a := T) (n := 16) (Satisfies.of_eq h6
    (Q := memRegion T 16 ∗ (((T + BitVec.ofNat 64 16) ↦₆₄ c) ∗
      ((T + BitVec.ofNat 64 (16 + 8)) ↦₆₄ d) ∗ ((T + BitVec.ofNat 64 32) ↦₆₄ e) ∗
      ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ f) ∗ memRegion (T + BitVec.ofNat 64 48) (o - 48) ∗
      ((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗ ((T + BitVec.ofNat 64 (o + 8)) ↦₆₄ i) ∗
      memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16) ∗ F)) (by ac_rfl)) 0 0 (by omega)
    (by omega)
  rw [memRegion_zero, emp_sepConj, memRegion_zero, emp_sepConj] at h7
  refine ⟨a, b, c, d, e, f, g, i, Satisfies.of_eq h7 ?_⟩
  have e8 : T + BitVec.ofNat 64 o + 8#64 = T + BitVec.ofNat 64 (o + 8) := add_add_ofNat _ _ _
  unfold Cells4 Rest4
  rw [e8]
  simp only [show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T, Nat.zero_add, Nat.reduceAdd,
    BitVec.reduceOfNat, sepConj_assoc]
  ac_rfl

theorem unframe4 (T a b c d e f g i : BitVec 64) (o P : Nat) (h1 : 48 ≤ o) (h2 : o + 16 ≤ P)
    (hP : P < 2 ^ 32) : Cells4 T o a b c d e f g i ∗ Rest4 T o P ⊢ memRegion T P := by
  have p0 := uncarve_pair T a b 0 0 16 rfl (by omega)
  have p1 := uncarve_pair T c d 16 0 32 rfl (by omega)
  have p2 := uncarve_pair T e f 32 0 48 rfl (by omega)
  have p3 := uncarve_pair T g i o (P - o - 16) P (by omega) (by omega)
  have sp := memRegion_merge T (T + BitVec.ofNat 64 48) 48 (o - 48) rfl (by omega) (by omega)
  rw [show 48 + (o - 48) = o by omega] at sp
  simp only [memRegion_zero, emp_sepConj, sepConj_emp,
    show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T, Nat.zero_add, Nat.reduceAdd] at p0 p1 p2
  have e8 : T + BitVec.ofNat 64 o + 8#64 = T + BitVec.ofNat 64 (o + 8) := add_add_ofNat _ _ _
  unfold Cells4 Rest4
  rw [e8]
  have q1 : (T ↦₆₄ a) ∗ ((T + 8#64) ↦₆₄ b) ∗ ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗
      ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ⊢ memRegion T 48 := by
    refine Entails.trans (Entails.of_eq (Q := (((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗
      (((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗ ((T ↦₆₄ a) ∗ ((T + 8#64) ↦₆₄ b)))))
      (by ac_rfl)) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) p0)) p1))) p2
  refine Entails.trans (Entails.of_eq (Q := (((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗
    ((T + BitVec.ofNat 64 (o + 8)) ↦₆₄ i) ∗
    ((((T ↦₆₄ a) ∗ ((T + 8#64) ↦₆₄ b) ∗ ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗
      ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f)) ∗ memRegion (T + 48#64) (o - 48))) ∗
    memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16))) (by simp only [sepConj_assoc]; ac_rfl)) ?_
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.trans (sepConj_mono q1 (Entails.refl _)) sp) (Entails.refl _)))) p3

/-- The refusal epilogue: three pairs and the frame record, `autiasp`, zeroed registers, `ret`. -/
def epiI (o4 : BitVec 64) (ra rb : BitVec 5) (P : BitVec 64) (ks : List (BitVec 5)) : List Instr :=
  [.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64),
   .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64),
   .ldp .W64 false (.gpr ra) (.gpr rb) (.Offset .sp o4),
   .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp P),
   .hint 0x1d#7] ++ ks.map (fun k => .moveWide .W64 .MOVZ (.gpr k) 0x0000#16 0) ++
  [.ret (.gpr 30#5)]

theorem refuse_epilogue {pl : Placement} {ex : String → Option (State → State)}
    {s0 : State} (hrun : s0.status = .Running)
    {r0 r : BitVec 5 → BitVec 64} {T : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {G : SepProp}
    (E o : Nat) (P : BitVec 64) (ra rb : BitVec 5) (ks : List (BitVec 5))
    (hra : ra ≠ 31#5) (hrb : rb ≠ 31#5)
    (hks : ∀ k ∈ ks, k ≠ 31#5 ∧ k ≠ 30#5 ∧ k ≠ 0#5 ∧ k.toNat < 19)
    (hf : ∀ i off ins, (epiI (BitVec.ofNat 64 o) ra rb P ks)[i]? = some ins → off = E + 4 * i →
      (AesGcmAllFw.P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins)
    (hal : T &&& 0b1111#64 = 0#64)
    (hm : m ⊨ Cells4 T o (r0 29#5) (r0 30#5) (r0 19#5) (r0 20#5) (r0 21#5) (r0 22#5) (r0 ra)
      (r0 rb) ∗ G)
    (hcont : ∀ r' : BitVec 5 → BitVec 64, r' 0#5 = r 0#5 →
      (∀ k : BitVec 5, k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 29#5 ∨ k = ra ∨ k = rb →
        r' k = r0 k) →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → ¬(k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨
        k = 22#5 ∨ k = ra ∨ k = rb) → r' k = r k) →
      Reach cpu (AesGcmAllFw.P pl ex) (mkS s0 (r0 30#5) r' (T + P) ps m v) Q)
    (hrab : (ra = 25#5 ∧ rb = 26#5) ∨ (ra = 27#5 ∧ rb = 28#5)) :
    Reach cpu (AesGcmAllFw.P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 E) r T ps m v) Q := by
  have e8 : ∀ k : Nat, T + BitVec.ofNat 64 k + 8#64 = T + BitVec.ofNat 64 (k + 8) :=
    fun k => add_add_ofNat _ _ _
  unfold Cells4 at hm
  simp only [sepConj_assoc] at hm
  have p1 := ldp_pair (a := T + 16#64) (b := T + 24#64) (u := r0 19#5) (w := r0 20#5)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗
      ((T + 40#64) ↦₆₄ r0 22#5) ∗ ((T + BitVec.ofNat 64 o) ↦₆₄ r0 ra) ∗
      ((T + BitVec.ofNat 64 o + 8#64) ↦₆₄ r0 rb) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p2 := ldp_pair (a := T + 32#64) (b := T + 40#64) (u := r0 21#5) (w := r0 22#5)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 16#64) ↦₆₄ r0 19#5) ∗
      ((T + 24#64) ↦₆₄ r0 20#5) ∗ ((T + BitVec.ofNat 64 o) ↦₆₄ r0 ra) ∗
      ((T + BitVec.ofNat 64 o + 8#64) ↦₆₄ r0 rb) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p3 := ldp_pair (a := T + BitVec.ofNat 64 o) (b := T + BitVec.ofNat 64 o + 8#64)
    (u := r0 ra) (w := r0 rb)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 16#64) ↦₆₄ r0 19#5) ∗
      ((T + 24#64) ↦₆₄ r0 20#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗ ((T + 40#64) ↦₆₄ r0 22#5) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl)) rfl
  have p4 := ldp_pair (a := T) (b := T + 8#64) (u := r0 29#5) (w := r0 30#5)
    (F := ((T + 16#64) ↦₆₄ r0 19#5) ∗ ((T + 24#64) ↦₆₄ r0 20#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗
      ((T + 40#64) ↦₆₄ r0 22#5) ∗ ((T + BitVec.ofNat 64 o) ↦₆₄ r0 ra) ∗
      ((T + BitVec.ofNat 64 o + 8#64) ↦₆₄ r0 rb) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl)) rfl
  refine Reach.mk hrun (hf 0 E _ rfl (by omega)) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal p1.1 p1.2.1, p1.2.2.1, p1.2.2.2, pc4]
  refine Reach.mk hrun (hf 1 (E + 4) _ rfl (by omega)) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal p2.1 p2.2.1, p2.2.2.1, p2.2.2.2, pc4]
  refine Reach.mk hrun (hf 2 (E + 4 + 4) _ rfl (by omega)) ?_
  rw [ex_ldp64_sp _ _ hra hrb _ hal p3.1 p3.2.1, p3.2.2.1, p3.2.2.2, pc4]
  refine Reach.mk hrun (hf 3 (E + 4 + 4 + 4) _ rfl (by omega)) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hal p4.1 p4.2.1, p4.2.2.1, p4.2.2.2, pc4]
  refine Reach.mk hrun (hf 4 (E + 4 + 4 + 4 + 4) _ rfl (by omega)) ?_
  rw [ex_hint, pc4]
  refine zero_run hrun ks _ _ (fun j hj => ?_) (fun r' hr' => ?_)
  · refine ⟨(hks _ (List.getElem_mem hj)).1, hf (5 + j) _ _ ?_ (by omega)⟩
    unfold epiI
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
    simp [hj]
  refine Reach.mk hrun (hf (5 + ks.length) (E + 4 + 4 + 4 + 4 + 4 + 4 * ks.length)
    (.ret (.gpr 30#5)) ?_ (by omega)) ?_
  · unfold epiI
    have hl : ∀ l : List Instr, l.length = 5 + ks.length →
        (l ++ [Instr.ret (.gpr 30#5)])[5 + ks.length]? = some (.ret (.gpr 30#5)) := by
      intro l hl
      rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl
    exact hl _ (by simp; omega)
  rw [ex_ret]
  have nk : ∀ k : BitVec 5, (k = 30#5 ∨ k = 0#5 ∨ 19 ≤ k.toNat) → k ∉ ks := by
    intro k hk hmem
    obtain ⟨_, h30, h0, hlt⟩ := hks k hmem
    rcases hk with h | h | h
    · exact h30 h
    · exact h0 h
    · omega
  have e30 : r' 30#5 = r0 30#5 := by
    rw [hr' 30#5 (nk _ (Or.inl rfl))]; simp (config := { decide := true }) [upd_apply]
  rw [e30]
  refine hcont r' ?_ ?_ ?_
  · rw [hr' 0#5 (nk _ (Or.inr (Or.inl rfl)))]
    rcases hrab with ⟨a, b⟩ | ⟨a, b⟩ <;> subst a b <;>
      simp (config := { decide := true }) [upd_apply]
  · intro k hk
    rcases hrab with ⟨a, b⟩ | ⟨a, b⟩ <;> subst a b <;>
      rcases hk with h | h | h | h | h | h | h <;> subst h <;>
      (rw [hr' _ (nk _ (Or.inr (Or.inr (by decide))))]; simp (config := { decide := true }) [upd_apply])
  · intro k h1 h2 hne
    simp only [not_or] at hne
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
    rw [hr' k (nk _ (Or.inr (Or.inr h1)))]
    have n29 : k ≠ 29#5 := by intro e; subst e; simp at h2
    have n30 : k ≠ 30#5 := by intro e; subst e; simp at h2
    simp only [upd_apply, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6,
      if_neg n29, if_neg n30]

end AesGcm128.A

end
end

section
section
/-! # The block-at-a-time functions: state of a run, memory accesses, the three calls -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000

namespace AesGcm128.D

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_strw_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (sp + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ht,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_strw_sp_xzr (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (sp + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_strw_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldrw_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead (sp + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (sp + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ht,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strb_post1 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw : m.canWrite (r n) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + off)) sp ps (m.write8 (r n) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldur64 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.UnscaledOffset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_stur64 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr t) (.UnscaledOffset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_add32_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + (r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, awc32_add, hd, hn, hk]

theorem ex_cset_ne (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr .EQ) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ps.z = true then 0#64 else 1#64)) sp ps m v := by
  cases h : ps.z <;>
    simp [execInstWithSvc, ConditionHolds, h, State.readReg, State.readReg32, State.writeReg, hd]

end exec

/-! ## Values read from owned bytes -/

theorem read32_val {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) (v : BitVec 32) (hv : sl bs off 4 = leBytes 4 v) :
    m.read32 (a + BitVec.ofNat 64 off) = v := by
  refine eq_of_bytes4 _ _ fun j hj => ?_
  rw [read32_of h off hn j hj]
  have e := congrArg (fun l : List (BitVec 8) => l[j]?) hv
  simp only [sl, List.getElem?_take, if_pos hj, List.getElem?_drop] at e
  rw [List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by rw [leBytes_length]; exact hj), leBytes_getElem] at e
  exact Option.some.inj e

theorem unpack64_read64 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    unpack64 (m.read64 (a + BitVec.ofNat 64 off)) = sl bs off 8 := by
  apply List.ext_getElem
  · simp [sl_length _ _ _ hn]
  · intro j h1 h2
    have hj : j < 8 := by simpa using h1
    rw [unpack64_getElem _ j hj, read64_of h off hn j hj]
    simp [sl]

theorem unpack64_inj (a b : BitVec 64) (h : unpack64 a = unpack64 b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  rw [← A.uAt8_unpack a, ← A.uAt8_unpack b, h]

theorem read64_val {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (v : BitVec 64) (hv : sl bs off 8 = unpack64 v) :
    m.read64 (a + BitVec.ofNat 64 off) = v :=
  unpack64_inj _ _ (by rw [unpack64_read64 h off hn, hv])

theorem unpack64_xor (a b : BitVec 64) :
    unpack64 (a ^^^ b) = xorBytes (unpack64 a) (unpack64 b) := by
  simp [unpack64, xorBytes, BitVec.extractLsb'_xor]

/-! ## Slices of a splice -/

/-! ## The caller's buffers while `k` bytes have been written -/

def ioMid (io : Option Bool) (inp out : BitVec 64) (x o y : List (BitVec 8)) (k : Nat) : SepProp :=
  match io with
  | none => ⌜inp = out⌝ ∗ (out ↦ₛ (y.take k ++ x.drop k))
  | some ro => bytesIn ro inp x ∗ (out ↦ₛ (y.take k ++ o.drop k))

theorem ioMid_zero (io : Option Bool) (inp out : BitVec 64) (x o y : List (BitVec 8)) :
    ioPre io inp out x o = ioMid io inp out x o y 0 := by
  cases io with
  | some ro => simp [ioPre, ioMid]
  | none =>
    simp only [ioPre, ioMid, List.take_zero, List.drop_zero, List.nil_append]
    by_cases h : inp = out
    · subst h; rfl
    · apply SepProp.ext
      funext hp
      apply propext
      simp [SepProp.holds_sepConj_iff, SepProp.holds_pure_iff, h]

section
variable {m : Memory} {io : Option Bool} {inp out : BitVec 64} {x o y : List (BitVec 8)} {k : Nat}
  {F : SepProp}

theorem ioMid_end (h : m ⊨ ioMid io inp out x o y x.length ∗ F) (hy : y.length = x.length)
    (ho : o.length = x.length) : m ⊨ ioPost io inp out x y ∗ F := by
  have e1 : y.take x.length = y := List.take_of_length_le (by omega)
  cases io with
  | none =>
    simp only [ioMid, List.drop_length, List.append_nil, e1] at h
    rw [sepConj_assoc, sat_pure_sep] at h
    obtain ⟨rfl, h⟩ := h
    exact h
  | some ro =>
    have e2 : o.drop x.length = [] := List.drop_of_length_le (by omega)
    simp only [ioMid, e1, e2, List.append_nil] at h
    exact h

/-- The unprocessed input is readable. -/
theorem ioMid_read (h : m ⊨ ioMid io inp out x o y k ∗ F) (hy : k ≤ y.length) (j n : Nat)
    (hj : k ≤ j) (hn : j + n ≤ x.length) : Readable m (inp + BitVec.ofNat 64 j) (sl x j n) := by
  cases io with
  | none =>
    simp only [ioMid] at h
    rw [sepConj_assoc, sat_pure_sep] at h
    obtain ⟨rfl, h⟩ := h
    have r := readable_take_drop (readable_of_rw h) j n
    have e : ((y.take k ++ x.drop k).drop j).take n = sl x j n := by
      have l : (y.take k).length = k := List.length_take_of_le hy
      rw [List.drop_append, l, List.drop_of_length_le (by omega), List.nil_append, List.drop_drop,
        show k + (j - k) = j by omega]
    rwa [e] at r
  | some ro =>
    simp only [ioMid] at h
    rw [sepConj_assoc] at h
    exact readable_take_drop (readable_of_bytesIn h) j n

/-- Writing the next `n` output bytes: the owned output buffer and the way back. -/
theorem ioMid_write (h : m ⊨ ioMid io inp out x o y k ∗ F) (hy : y.length = x.length)
    (ho : o.length = x.length) (n : Nat) (hk : k + n ≤ x.length) :
    ∃ buf : List (BitVec 8), buf.length = x.length ∧ ∃ G : SepProp, (m ⊨ (out ↦ₛ buf) ∗ G) ∧
      ∀ (m' : Memory), (m' ⊨ (out ↦ₛ splice buf k (sl y k n)) ∗ G) →
        m' ⊨ ioMid io inp out x o y (k + n) ∗ F := by
  have key : ∀ z : List (BitVec 8), z.length = x.length →
      splice (y.take k ++ z.drop k) k (sl y k n) = y.take (k + n) ++ z.drop (k + n) := by
    intro z hz
    have l : (y.take k).length = k := List.length_take_of_le (by omega)
    unfold splice
    rw [List.take_left' l, sl_length _ _ _ (by omega), List.drop_append, l,
      List.drop_of_length_le (show (y.take k).length ≤ k + n by omega), List.nil_append,
      List.drop_drop, show k + (k + n - k) = k + n by omega, List.take_add]
  have len : ∀ z : List (BitVec 8), z.length = x.length →
      (y.take k ++ z.drop k).length = x.length := by
    intro z hz; simp; omega
  cases io with
  | none =>
    simp only [ioMid] at h ⊢
    rw [sepConj_assoc, sat_pure_sep] at h
    obtain ⟨e, h⟩ := h
    refine ⟨_, len x rfl, F, h, fun m' h' => ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    rw [key x rfl] at h'
    exact ⟨e, h'⟩
  | some ro =>
    simp only [ioMid] at h ⊢
    refine ⟨_, len o ho, bytesIn ro inp x ∗ F, Satisfies.of_eq h (by ac_rfl), fun m' h' => ?_⟩
    rw [key o ho] at h'
    exact Satisfies.of_eq h' (by ac_rfl)

end

/-- The next `n` input bytes as a region of their own (for a call that reads them). -/
theorem ioMid_ext (io : Option Bool) (inp out : BitVec 64) (x o y : List (BitVec 8)) (k n : Nat)
    (hy : k ≤ y.length) (hn : k + n ≤ x.length) :
    ∃ (ro : Bool) (G : SepProp), ioMid io inp out x o y k =
      bytesIn ro (inp + BitVec.ofNat 64 k) (sl x k n) ∗ G := by
  have lm : (sl x k n).length = n := sl_length _ _ _ hn
  have split : x = x.take k ++ (sl x k n ++ x.drop (k + n)) := by
    conv => lhs; rw [← List.take_append_drop k x, ← List.take_append_drop n (x.drop k),
      List.drop_drop]
  cases io with
  | none =>
    refine ⟨false, ⌜inp = out⌝ ∗ (out ↦ₛ y.take k) ∗
      ((out + BitVec.ofNat 64 (k + n)) ↦ₛ x.drop (k + n)) ∗ emp, ?_⟩
    have l : (y.take k).length = k := List.length_take_of_le hy
    have e : x.drop k = sl x k n ++ x.drop (k + n) := by
      rw [← List.drop_drop]; exact (List.take_append_drop _ _).symm
    simp only [ioMid, bytesIn, Bool.false_eq_true, if_false]
    by_cases h : inp = out
    · subst h
      rw [e, pointsToBytes_append, pointsToBytes_append, l, lm, add_add_ofNat, sepConj_emp]
      ac_rfl
    · have f : (⌜inp = out⌝ : SepProp) = ⌜False⌝ := by simp [h]
      rw [f]
      apply SepProp.ext
      funext hp
      apply propext
      simp [SepProp.holds_sepConj_iff, SepProp.holds_pure_iff]
  | some ro =>
    cases ro with
    | false =>
      refine ⟨false, (inp ↦ₛ x.take k) ∗ ((inp + BitVec.ofNat 64 (k + n)) ↦ₛ x.drop (k + n)) ∗
        (out ↦ₛ (y.take k ++ o.drop k)), ?_⟩
      have l : (x.take k).length = k := List.length_take_of_le (by omega)
      have e : (inp ↦ₛ x) = (inp ↦ₛ x.take k) ∗ ((inp + BitVec.ofNat 64 k) ↦ₛ sl x k n) ∗
          ((inp + BitVec.ofNat 64 (k + n)) ↦ₛ x.drop (k + n)) := by
        conv => lhs; rw [split]
        rw [pointsToBytes_append, pointsToBytes_append, l, lm, add_add_ofNat]
      simp only [ioMid, bytesIn, Bool.false_eq_true, if_false]
      rw [e]; ac_rfl
    | true =>
      refine ⟨true, (inp ↦ᵣ x.take k) ∗ ((inp + BitVec.ofNat 64 (k + n)) ↦ᵣ x.drop (k + n)) ∗
        (out ↦ₛ (y.take k ++ o.drop k)), ?_⟩
      have l : (x.take k).length = k := List.length_take_of_le (by omega)
      have e : (inp ↦ᵣ x) = (inp ↦ᵣ x.take k) ∗ ((inp + BitVec.ofNat 64 k) ↦ᵣ sl x k n) ∗
          ((inp + BitVec.ofNat 64 (k + n)) ↦ᵣ x.drop (k + n)) := by
        rw [pointsToBytesRO_split inp x k (by omega),
          pointsToBytesRO_split _ (x.drop k) n (by simp; omega), List.drop_drop, add_add_ofNat]
      simp only [ioMid, bytesIn, if_true]
      rw [e]; ac_rfl

/-! ## Calls -/

section calls
variable {pl : Placement} {ex : String → Option (State → State)} {sb : State} {tgt : BitVec 64}
  {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c : BitVec 64} {cb : List (BitVec 8)}
  {F : SepProp}

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := by
  simp [bytesIn]

/-- `block(ctx->Yi, ctx->EKi, key)` through `ctx->block`: `EKi := E_K(Yi)`. -/
theorem call_blockY (hE : EnvOk pl ex) {impl : AesImpl} (hcpu : impl = .v8 → ReqAes cpu)
    {key ks : List (BitVec 8)} {roK : Bool} {kp : BitVec 64}
    (hks : KeyOk impl key ks)
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (blockFn impl))
    (h0 : r 0#5 = c) (h1 : r 1#5 = c + 16#64) (h2 : r 2#5 = kp) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (hrc : UserSpace.Range c 448) (hrk : UserSpace.Range kp ks.length) (hro : Bnd (roData pl))
    (hrs : impl = .c → UserSpace.Range (sp - BitVec.ofNat 64 80) 80)
    (hm : m ⊨ (c ↦ₛ cb) ∗ bytesIn roK kp ks ∗ roData pl ∗ blockFrame impl sp ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 16 (Fips197.encrypt key (sl cb 0 16))) ∗ bytesIn roK kp ks ∗
        roData pl ∗ blockFrame impl sp ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hxl : (sl cb 0 16).length = 16 := sl_length _ _ _ (by omega)
  have hol : (sl cb 16 16).length = 16 := sl_length _ _ _ (by omega)
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have hel := encrypt_length_k key (sl cb 0 16) (keyLenOk_of impl hks)
  have split : ∀ a : List (BitVec 8), a.length = 16 →
      (c ↦ₛ (sl cb 0 16 ++ (a ++ cb.drop 32))) =
      (c ↦ₛ sl cb 0 16) ∗ ((c + BitVec.ofNat 64 16) ↦ₛ a) ∗
        ((c + BitVec.ofNat 64 32) ↦ₛ cb.drop 32) := by
    intro a ha
    rw [pointsToBytes_append, pointsToBytes_append, hxl, ha, add_add_ofNat]
  have whole : cb = sl cb 0 16 ++ (sl cb 16 16 ++ cb.drop 32) := by
    have a : sl cb 16 16 ++ cb.drop 32 = cb.drop 16 := by
      show (cb.drop 16).take 16 ++ cb.drop (16 + 16) = _
      rw [← List.drop_drop, List.take_append_drop]
    rw [a]; exact (List.take_append_drop 16 cb).symm
  have new : ∀ a : List (BitVec 8), a.length = 16 →
      splice cb 16 a = sl cb 0 16 ++ (a ++ cb.drop 32) := by
    intro a ha
    unfold splice
    rw [ha, List.append_assoc]; rfl
  have e1 : (c ↦ₛ cb) = (c ↦ₛ sl cb 0 16) ∗ ((c + BitVec.ofNat 64 16) ↦ₛ sl cb 16 16) ∗
      ((c + BitVec.ofNat 64 32) ↦ₛ cb.drop 32) :=
    (congrArg (fun l => c ↦ₛ l) whole).trans (split _ hol)
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c := h0
  have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 16#64 := h1
  have e2' : (mkS sb tgt r sp ps m v).readReg64 .x2 = kp := h2
  have r0 : UserSpace.Range c 16 := Range_mono hrc (by omega)
  have r16 : UserSpace.Range (c + 16#64) 16 := Range_add_ofNat hrc (o := 16) (by omega)
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  cases impl with
  | v8 =>
    have hrq := hcpu rfl
    refine call_internal (cpu := cpu) (some false, roK, key, ks, sl cb 0 16, sl cb 16 16)
      publicOk_aes_v8_encrypt.2 hE (off := 0x2a0)
      (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_encrypt_v8 pl))
      (((c + BitVec.ofNat 64 32) ↦ₛ cb.drop 32) ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [onCpu, withPure, encryptSpec, e0, e1', e2', ioPre, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_) hro))))
        · rw [hxl]; exact r0
        · rw [hol]; exact r16
        · exact hrk
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hks, hxl, hol⟩, ?_⟩
        rw [e1] at hm
        exact Satisfies.of_eq hm (by
          simp only [blockFrame, bytesIn, Bool.false_eq_true, if_false, e16, emp_sepConj]; ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, encryptSpec, e0, e1', e2', ioPost, sepConj_assoc] at hpost
      rw [new _ hel, split _ hel]
      exact Satisfies.of_eq hpost (by
        simp only [blockFrame, bytesIn, Bool.false_eq_true, if_false, e16, emp_sepConj]; ac_rfl)
  | c =>
    have hs80 := hrs rfl
    refine call_internal (cpu := cpu) (some false, roK, key, ks, sl cb 0 16, sl cb 16 16)
      publicOk_AES_encrypt.2 hE (off := 0x111c0)
      (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_encrypt_c pl))
      (((c + BitVec.ofNat 64 32) ↦ₛ cb.drop 32) ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [encryptCSpec, e0, e1', e2', ioPre, sepConj_assoc, stackFrame, mkS_sp]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_)
            (Bnd_sep (Bnd_memRegion' _ _ fun _ => hs80) hro))))
        · rw [hxl]; exact r0
        · rw [hol]; exact r16
        · exact hrk
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hks, hxl, hol⟩, ?_⟩
        rw [e1] at hm
        exact Satisfies.of_eq hm (by
          simp only [blockFrame, bytesIn, Bool.false_eq_true, if_false, e16]; ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [encryptCSpec, e0, e1', e2', ioPost, sepConj_assoc, stackFrame, mkS_sp] at hpost
      rw [new _ hel, split _ hel]
      exact Satisfies.of_eq hpost (by
        simp only [blockFrame, bytesIn, Bool.false_eq_true, if_false, e16]; ac_rfl)

/-- `ghash(ctx->Xi, ctx->Htable, p, n)` through `ctx->funcs.ghash` on bytes `W` outside the context. -/
theorem call_ghashE (hE : EnvOk pl ex) {pm : Bool} (hcpu : pm = true → ReqPmull cpu)
    {H : BitVec 128} (n : Nat) (hn : 16 ≤ n) (hn3 : n % 16 = 0) {ro : Bool} {p : BitVec 64}
    {W : List (BitVec 8)} (hW : W.length = n)
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (ghashName pm))
    (h0 : r 0#5 = c + 64#64) (h1 : r 1#5 = c + 96#64) (h2 : r 2#5 = p)
    (h3 : (r 3#5).toNat = n) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (ht : sl cb 96 (htLen pm) = htab pm H)
    (hrc : UserSpace.Range c 448) (hrp : UserSpace.Range p n) (hro : Bnd (roData pl))
    (hm : m ⊨ (c ↦ₛ cb) ∗ bytesIn ro p W ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 64 (ghashFrom H (sl cb 64 16) W)) ∗ bytesIn ro p W ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hL : 96 + htLen pm ≤ 448 := by cases pm <;> decide
  obtain ⟨G, e1, e2⟩ := carve2 c cb 64 16 96 (htLen pm) (by omega) (by omega)
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
  have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
  have e2' : (mkS sb tgt r sp ps m v).readReg64 .x2 = p := h2
  have e3' : (mkS sb tgt r sp ps m v).readReg64 .x3 = r 3#5 := rfl
  have r64 : UserSpace.Range (c + 64#64) 16 := Range_add_ofNat hrc (o := 64) (by omega)
  have r96 : UserSpace.Range (c + 96#64) (htLen pm) := Range_add_ofNat hrc (o := 96) (by omega)
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  have hlen : (r 3#5).toNat = W.length := by rw [h3, hW]
  cases pm with
  | true =>
    have hrq := hcpu rfl
    have ht' : sl cb 96 (htLen true) = htable H := by simpa [htab] using ht
    refine call_internal (cpu := cpu) (false, ro, H, sl cb 64 16, W) publicOk_gcm_ghash_v8.2 hE
      (off := 0x3820) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_ghash_v8 pl)) (G ∗ F) hrun hal hCL
      hpc ?_ ?_
    · simp only [onCpu, withPure, ghashSpec, e0, e1', e2', e3', bytesIn_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_) hro))))
        · rw [hxl]; exact r64
        · rw [show (htable H).length = 192 from rfl]; exact r96
        · rw [hW]; exact hrp
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hxl, hlen, by omega, by omega⟩, ?_⟩
        rw [e1, ht'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, ghashSpec, e0, e1', e2', bytesIn_false, sepConj_assoc] at hpost
      rw [e2 _ (ghashFrom_length _ _ _), ht']
      exact Satisfies.of_eq hpost (by ac_rfl)
  | false =>
    have ht' : sl cb 96 (htLen false) = htable4 H := by simpa [htab] using ht
    refine call_internal (cpu := cpu) (false, ro, H, sl cb 64 16, W) internalOk_gcm_ghash_4bit hE
      (off := 0xe440) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_ghash_4 pl)) (G ∗ F) hrun hal hCL
      hpc ?_ ?_
    · simp only [ghash4Spec, e0, e1', e2', e3', bytesIn_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytesIn' _ _ _ fun _ => ?_) hro)))
        · rw [hxl]; exact r64
        · rw [show (htable4 H).length = 256 from rfl]; exact r96
        · rw [hW]; exact hrp
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hxl, hlen, by omega, by omega⟩, ?_⟩
        rw [e1, ht'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [ghash4Spec, e0, e1', e2', bytesIn_false, sepConj_assoc] at hpost
      rw [e2 _ (ghashFrom_length _ _ _), ht']
      exact Satisfies.of_eq hpost (by ac_rfl)

end calls

/-! ## The run -/

structure Run where
  cfg : GcmCfg
  pl : Placement
  ex : String → Option (State → State)
  s0 : State
  R : SepProp
  roK : Bool
  kp : BitVec 64
  ks : List (BitVec 8)
  key : List (BitVec 8)
  iv : List (BitVec 8)
  A : List (BitVec 8)
  ct : Option (List (BitVec 8))
  io : Option Bool
  x : List (BitVec 8)
  o : List (BitVec 8)
  cb : List (BitVec 8)
  /-- The size of the frame. -/
  F : Nat

namespace Run
variable (g : Run)
abbrev r0 : BitVec 5 → BitVec 64 := g.s0.regs.regs
abbrev c : BitVec 64 := g.s0.regs.regs 0#5
abbrev ip : BitVec 64 := g.s0.regs.regs 1#5
abbrev op : BitVec 64 := g.s0.regs.regs 2#5
abbrev T : BitVec 64 := g.s0.sp - BitVec.ofNat 64 g.F
abbrev H : BitVec 128 := hashKey g.key
abbrev J : BitVec 128 := preCounter g.key g.iv
abbrev C : List (BitVec 8) := g.ct.getD []
abbrev off : Nat := g.C.length
abbrev N : Nat := g.x.length
abbrev y : List (BitVec 8) := ctrBytes g.key g.iv g.off g.x
/-- The read-only data and the 80 spare bytes of the frame below the locals (`AES_encrypt`'s frame). -/
def D : SepProp := roData g.pl ∗ memRegion (g.T - BitVec.ofNat 64 80) 80
abbrev E (n : Nat) : List (BitVec 8) := Fips197.encrypt g.key (bytesOfBlock (incN n g.J))
abbrev fnE : BitVec 64 := opensslDebianAesGcmAllLib.fnAddr g.pl (blockFn g.cfg.impl)
abbrev fnH : BitVec 64 := opensslDebianAesGcmAllLib.fnAddr g.pl (ghashName g.cfg.pmull)
abbrev fnM : BitVec 64 := opensslDebianAesGcmAllLib.fnAddr g.pl (gmultName g.cfg.pmull)

/-- The context while the message is processed: `pos` message bytes through the counter, the
ciphertext `T` through GHASH with `μ` bytes buffered. -/
structure Ctx (cbx : List (BitVec 8)) (pos μ : Nat) (T : List (BitVec 8)) : Prop where
  len : cbx.length = 448
  yi : sl cbx 0 16 = bytesOfBlock (incN (1 + (pos + 15) / 16) g.J)
  ek : pos % 16 ≠ 0 → sl cbx 16 16 = g.E ((pos + 15) / 16)
  mid : sl cbx 32 24 = sl g.cb 32 24
  lmsg : uAt 8 cbx 56 = g.off + g.N
  tab : sl cbx 80 296 = sl g.cb 80 296
  ares : uAt 4 cbx 380 = 0
  ptr : sl cbx 384 16 = sl g.cb 384 16
  gh : PG g.H g.A T (sl cbx 64 16) (sl cbx 400 48) μ

/-- The memory while `k` bytes of output have been written: the context bytes `cbx`, the locals
`ls` at offset 104 of the frame, the buffers, and the rest `Sav` of the frame. -/
def Mem (Sav : SepProp) (k : Nat) (m : Memory) (cbx ls : List (BitVec 8)) : Prop :=
  m ⊨ (g.c ↦ₛ cbx) ∗ ((g.T + 104#64) ↦ₛ ls) ∗ ioMid g.io g.ip g.op g.x g.o g.y k ∗
    bytesIn g.roK g.kp g.ks ∗ g.D ∗ Sav ∗ g.R

def VK (v : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (v k).truncate 64 = (g.s0.vregs.regs k).truncate 64

/-- The registers kept by the main part. -/
structure Regs (r : BitVec 5 → BitVec 64) : Prop where
  x27 : r 27#5 = g.c
  x20 : r 20#5 = g.fnE
  x21 : r 21#5 = g.kp
end Run

structure Hyp (cpu : Arm64.V2.Cpu) (g : Run) : Prop where
  env : EnvOk g.pl g.ex
  cb : g.cb.length = 448
  rep : gcmRepAll g.cfg g.pl g.c g.kp g.cb ⟨g.key, some g.iv, g.A, g.ct⟩
  ks : KeyOk g.cfg.impl g.key g.ks
  hcfg : CfgCpu cpu g.cfg
  rc : UserSpace.Range g.c 448
  hbro : Bnd (roData g.pl)
  hrk : UserSpace.Range g.kp g.ks.length
  ri : 0 < g.x.length → UserSpace.Range g.ip g.x.length
  ro : 0 < g.x.length → UserSpace.Range g.op g.x.length
  rs : UserSpace.Range (g.T - BitVec.ofNat 64 80) 80
  len : (g.s0.regs.regs 3#5).toNat = g.x.length
  olen : g.o.length = g.x.length
  lim : g.off + g.N ≤ 2 ^ 36 - 32
  al : g.s0.sp &&& 0b1111#64 = 0#64
  run : g.s0.status = .Running
  F : g.F % 16 = 0 ∧ 144 ≤ g.F ∧ g.F < 2 ^ 32

namespace Run
variable {g : Run}

theorem VK.kept {v : BitVec 5 → BitVec 128} (h : g.VK v) {sf : State}
    (k : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (v k).truncate 64) : g.VK sf.vregs.regs :=
  fun j a b => (k j a b).trans (h j a b)

theorem Regs.upd {r : BitVec 5 → BitVec 64} (h : g.Regs r) (j : BitVec 5) (w : BitVec 64)
    (hj : j ≠ 27#5 ∧ j ≠ 20#5 ∧ j ≠ 21#5) : g.Regs (AesGcmAllFw.upd r j w) :=
  ⟨(upd_ne _ _ hj.1.symm).trans h.x27, (upd_ne _ _ hj.2.1.symm).trans h.x20,
    (upd_ne _ _ hj.2.2.symm).trans h.x21⟩

end Run

variable {g : Run}

theorem Hyp.Tal (h : Hyp cpu g) : g.T &&& 0b1111#64 = 0#64 :=
  al16_sub _ g.F h.F.1 (Nat.lt_trans h.F.2.2 (by decide)) h.al

theorem Hyp.kl (h : Hyp cpu g) : KeyLenOk g.key.length := keyLenOk_of _ h.ks

theorem Hyp.ylen (h : Hyp cpu g) : g.y.length = g.x.length := ctr_length h.kl _ _ _

/-! ## Facts of the representation -/

theorem Hyp.fnE_read (h : Hyp cpu g) : sl g.cb 384 8 = unpack64 g.fnE := by
  refine A.uAt8_inj _ (sl_length _ _ _ (by rw [h.cb]; decide)) _ ?_
  rw [uAt_sl 8 g.cb 384 8 (Nat.le_refl _)]; exact h.rep.2.1

theorem Hyp.fnH_read (h : Hyp cpu g) : sl g.cb 360 8 = unpack64 g.fnH := by
  refine A.uAt8_inj _ (sl_length _ _ _ (by rw [h.cb]; decide)) _ ?_
  rw [uAt_sl 8 g.cb 360 8 (Nat.le_refl _)]; exact ghashRep_360 h.rep.1

theorem Hyp.fnM_read (h : Hyp cpu g) : sl g.cb 368 8 = unpack64 g.fnM := by
  refine A.uAt8_inj _ (sl_length _ _ _ (by rw [h.cb]; decide)) _ ?_
  rw [uAt_sl 8 g.cb 368 8 (Nat.le_refl _)]; exact ghashRep_368 h.rep.1

theorem Hyp.key_read (h : Hyp cpu g) : sl g.cb 392 8 = unpack64 g.kp := by
  refine A.uAt8_inj _ (sl_length _ _ _ (by rw [h.cb]; decide)) _ ?_
  rw [uAt_sl 8 g.cb 392 8 (Nat.le_refl _)]; exact h.rep.2.2.1

theorem Hyp.htab (h : Hyp cpu g) : sl g.cb 96 (htLen g.cfg.pmull) = htab g.cfg.pmull g.H :=
  ghashRep_ht h.rep.1

theorem Hyp.reqAes (h : Hyp cpu g) : g.cfg.impl = .v8 → ReqAes cpu := reqAes_of h.hcfg

theorem Hyp.reqPmull (h : Hyp cpu g) : g.cfg.pmull = true → ReqPmull cpu := reqPmull_of h.hcfg

namespace Run

variable {cbx : List (BitVec 8)} {pos μ : Nat} {T : List (BitVec 8)}

theorem Ctx.sub_tab (h : g.Ctx cbx pos μ T) (hcb : g.cb.length = 448) (a n : Nat) (h1 : 80 ≤ a)
    (h2 : a + n ≤ 376) : sl cbx a n = sl g.cb a n := by
  have e : ∀ bs : List (BitVec 8), sl bs a n = sl (sl bs 80 296) (a - 80) n := by
    intro bs
    rw [sl_sl _ _ _ _ _ (by omega), show 80 + (a - 80) = a by omega]
  rw [e cbx, e g.cb, h.tab]

theorem Ctx.htab (h : g.Ctx cbx pos μ T) (hy : Hyp cpu g) :
    sl cbx 96 (htLen g.cfg.pmull) = htab g.cfg.pmull g.H := by
  rw [h.sub_tab hy.cb 96 (htLen g.cfg.pmull) (by omega) (by cases g.cfg.pmull <;> decide)]
  exact hy.htab

theorem Ctx.fnH (h : g.Ctx cbx pos μ T) (hy : Hyp cpu g) : sl cbx 360 8 = unpack64 g.fnH := by
  rw [h.sub_tab hy.cb 360 8 (by omega) (by omega)]; exact hy.fnH_read

/-- A write that leaves every field of the invariant alone (`mres`). -/
theorem Ctx.mres (h : g.Ctx cbx pos μ T) (new : List (BitVec 8)) (hn : new.length = 4) :
    g.Ctx (splice cbx 376 new) pos μ T := by
  have l := h.len
  have e : ∀ a n, a + n ≤ 376 ∨ 380 ≤ a → sl (splice cbx 376 new) a n = sl cbx a n := by
    intro a n ha
    exact sl_splice_ne _ _ _ _ _ (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [splice_length _ _ _ (by omega), l]
  · rw [e _ _ (by omega)]; exact h.yi
  · intro hp; rw [e _ _ (by omega)]; exact h.ek hp
  · rw [e _ _ (by omega)]; exact h.mid
  · rw [uAt_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact h.lmsg
  · rw [e _ _ (by omega)]; exact h.tab
  · rw [uAt_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact h.ares
  · rw [e _ _ (by omega)]; exact h.ptr
  · rw [e _ _ (by omega), e _ _ (by omega)]; exact h.gh

/-- A new `Xi`. -/
theorem Ctx.xi (h : g.Ctx cbx pos μ T) (new : List (BitVec 8)) (hn : new.length = 16)
    {T' : List (BitVec 8)} {μ' : Nat} (hg : PG g.H g.A T' new (sl cbx 400 48) μ') :
    g.Ctx (splice cbx 64 new) pos μ' T' := by
  have l := h.len
  have e : ∀ a n, a + n ≤ 64 ∨ 80 ≤ a → sl (splice cbx 64 new) a n = sl cbx a n := by
    intro a n ha
    exact sl_splice_ne _ _ _ _ _ (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [splice_length _ _ _ (by omega), l]
  · rw [e _ _ (by omega)]; exact h.yi
  · intro hp; rw [e _ _ (by omega)]; exact h.ek hp
  · rw [e _ _ (by omega)]; exact h.mid
  · rw [uAt_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact h.lmsg
  · rw [e _ _ (by omega)]; exact h.tab
  · rw [uAt_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact h.ares
  · rw [e _ _ (by omega)]; exact h.ptr
  · have e1 : sl (splice cbx 64 new) 64 16 = new := by
      rw [sl_splice_same _ _ _ _ (by omega) (by omega)]
    rw [e 400 48 (by omega), e1]
    exact hg

/-- One more byte in the buffer `Xn`. -/
theorem Ctx.xn (h : g.Ctx cbx pos μ T) (hμ : μ < 48) (b : BitVec 8) :
    g.Ctx (cbx.set (400 + μ) b) pos (μ + 1) (T ++ [b]) := by
  have l := h.len
  have es : cbx.set (400 + μ) b = splice cbx (400 + μ) [b] := by
    unfold splice
    rw [List.set_eq_take_append_cons_drop, if_pos (by omega)]; simp
  have e : ∀ a n, a + n ≤ 400 → sl (cbx.set (400 + μ) b) a n = sl cbx a n := by
    intro a n ha
    rw [es]; exact sl_splice_ne _ _ _ _ _ (by simp; omega) (by omega)
  have u : ∀ n a, a + n ≤ 400 → uAt n (cbx.set (400 + μ) b) a = uAt n cbx a := by
    intro n a ha
    rw [es]; exact uAt_splice_ne _ _ _ _ _ (by simp; omega) (by omega)
  have buf : sl (cbx.set (400 + μ) b) 400 48 = (sl cbx 400 48).set μ b := by
    unfold sl
    rw [List.drop_set, if_neg (by omega), show 400 + μ - 400 = μ by omega, List.take_set]
  refine ⟨by simpa using l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e _ _ (by omega)]; exact h.yi
  · intro hp; rw [e _ _ (by omega)]; exact h.ek hp
  · rw [e _ _ (by omega)]; exact h.mid
  · rw [u _ _ (by omega)]; exact h.lmsg
  · rw [e _ _ (by omega)]; exact h.tab
  · rw [u _ _ (by omega)]; exact h.ares
  · rw [e _ _ (by omega)]; exact h.ptr
  · rw [e _ _ (by omega), buf]
    exact PG_push b (by rw [sl_length _ _ _ (by omega)]; omega) h.gh

/-- Moving the counter position inside the current block. -/
theorem Ctx.move (h : g.Ctx cbx pos μ T) (pos' : Nat) (hp : (pos' + 15) / 16 = (pos + 15) / 16)
    (hm : pos' % 16 ≠ 0 → pos % 16 ≠ 0) : g.Ctx cbx pos' μ T :=
  ⟨h.len, by rw [hp]; exact h.yi, fun q => by rw [hp]; exact h.ek (hm q), h.mid, h.lmsg, h.tab,
    h.ares, h.ptr, h.gh⟩

/-- The context after `block` and the counter store. -/
def blk (g : Run) (cbx : List (BitVec 8)) (pos : Nat) : List (BitVec 8) :=
  splice (splice cbx 16 (g.E (1 + (pos + 15) / 16))) 12
    (leBytes 4 (brev32 (ctrW g.J (1 + (pos + 15) / 16 + 1))))

theorem Ctx.block (h : g.Ctx cbx pos μ T) (hy : Hyp cpu g) (pos' : Nat)
    (hp : (pos' + 15) / 16 = (pos + 15) / 16 + 1) : g.Ctx (g.blk cbx pos) pos' μ T ∧
      sl (g.blk cbx pos) 16 16 = g.E (1 + (pos + 15) / 16) := by
  have l := h.len
  have lE : (g.E (1 + (pos + 15) / 16)).length = 16 := E_length hy.kl _
  have lw : ∀ w : BitVec 32, (leBytes 4 w).length = 4 := fun w => leBytes_length _ _
  have l1 : (splice cbx 16 (g.E (1 + (pos + 15) / 16))).length = 448 := by
    rw [splice_length _ _ _ (by omega), l]
  have e : ∀ a n, 32 ≤ a → sl (g.blk cbx pos) a n = sl cbx a n := by
    intro a n ha
    unfold blk
    rw [sl_splice_ne _ _ _ _ _ (by rw [lw]; omega) (by rw [lw]; omega),
      sl_splice_ne _ _ _ _ _ (by omega) (by omega)]
  have u : ∀ n a, 32 ≤ a → uAt n (g.blk cbx pos) a = uAt n cbx a := by
    intro n a ha
    unfold blk
    rw [uAt_splice_ne _ _ _ _ _ (by rw [lw]; omega) (by rw [lw]; omega),
      uAt_splice_ne _ _ _ _ _ (by omega) (by omega)]
  have ek : sl (g.blk cbx pos) 16 16 = g.E (1 + (pos + 15) / 16) := by
    unfold blk
    rw [sl_splice_ne _ _ _ _ _ (by rw [lw]; omega) (by rw [lw]; omega),
      sl_splice_same _ _ _ _ (by omega) (by omega)]
  have yi : sl (g.blk cbx pos) 0 16 = bytesOfBlock (incN (1 + (pos + 15) / 16 + 1) g.J) := by
    have a : ∀ z : List (BitVec 8), z.length = 448 → ∀ w : List (BitVec 8), w.length = 4 →
        sl (splice z 12 w) 0 16 = splice (sl z 0 16) 12 w := by
      intro z hz w hw
      unfold splice sl
      rw [List.drop_zero, List.drop_zero, List.take_take,
        show min 12 16 = 12 from rfl, hw, List.drop_of_length_le (l := z.take 16) (by simp),
        List.append_nil, List.take_append_of_le_length (by simp [hz, hw]),
        List.take_of_length_le (by simp [hz, hw])]
    unfold blk
    rw [a _ l1 _ (lw _), sl_splice_ne _ _ _ _ _ (by omega) (by omega), h.yi]
    exact yi_step _ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ek⟩
  · unfold blk; rw [splice_length _ _ _ (by rw [lw]; omega), l1]
  · rw [yi, hp, Nat.add_assoc]
  · intro _; rw [ek, hp, Nat.add_comm]
  · rw [e _ _ (by omega)]; exact h.mid
  · rw [u _ _ (by omega)]; exact h.lmsg
  · rw [e _ _ (by omega)]; exact h.tab
  · rw [u _ _ (by omega)]; exact h.ares
  · rw [e _ _ (by omega)]; exact h.ptr
  · rw [e _ _ (by omega), e _ _ (by omega)]; exact h.gh

/-! ## Memory accesses -/

variable {Sav : SepProp} {k : Nat} {m : Memory} {ls : List (BitVec 8)}

theorem Mem.rdC (h : g.Mem Sav k m cbx ls) : Readable m g.c cbx := readable_of_rw h

theorem Mem.rdL (h : g.Mem Sav k m cbx ls) : Readable m (g.T + 104#64) ls :=
  readable_of_rw (Satisfies.of_eq h (Q := ((g.T + 104#64) ↦ₛ ls) ∗ ((g.c ↦ₛ cbx) ∗
    ioMid g.io g.ip g.op g.x g.o g.y k ∗ bytesIn g.roK g.kp g.ks ∗ g.D ∗ Sav ∗ g.R))
    (by ac_rfl))

theorem Mem.c32 (h : g.Mem Sav k m cbx ls) (o : Nat) (ho : o + 4 ≤ cbx.length) (w : BitVec 32) :
    m.canWrite (g.c + BitVec.ofNat 64 o) 4 = true ∧
    g.Mem Sav k (m.write32 (g.c + BitVec.ofNat 64 o) w) (splice cbx o (leBytes 4 w)) ls :=
  A.sat_write32 h o ho w

theorem Mem.c64 (h : g.Mem Sav k m cbx ls) (o : Nat) (ho : o + 8 ≤ cbx.length) (w : BitVec 64) :
    m.canWrite (g.c + BitVec.ofNat 64 o) 8 = true ∧
    g.Mem Sav k (m.write64 (g.c + BitVec.ofNat 64 o) w) (splice cbx o (unpack64 w)) ls :=
  sat_write64' h o ho w

theorem Mem.c8 (h : g.Mem Sav k m cbx ls) (o : Nat) (ho : o < cbx.length) (b : BitVec 8) :
    m.canWrite (g.c + BitVec.ofNat 64 o) 1 = true ∧
    g.Mem Sav k (m.write8 (g.c + BitVec.ofNat 64 o) b) (cbx.set o b) ls :=
  A.sat_write8 h o ho b

theorem Mem.l32 (h : g.Mem Sav k m cbx ls) (o : Nat) (ho : o + 4 ≤ ls.length) (w : BitVec 32) :
    m.canWrite (g.T + 104#64 + BitVec.ofNat 64 o) 4 = true ∧
    g.Mem Sav k (m.write32 (g.T + 104#64 + BitVec.ofNat 64 o) w) cbx (splice ls o (leBytes 4 w)) := by
  have h' := Satisfies.of_eq h (Q := ((g.T + 104#64) ↦ₛ ls) ∗ ((g.c ↦ₛ cbx) ∗
    ioMid g.io g.ip g.op g.x g.o g.y k ∗ bytesIn g.roK g.kp g.ks ∗ g.D ∗ Sav ∗ g.R)) (by ac_rfl)
  have s := A.sat_write32 h' o ho w
  exact ⟨s.1, Satisfies.of_eq s.2 (by ac_rfl)⟩

theorem Mem.l64 (h : g.Mem Sav k m cbx ls) (o : Nat) (ho : o + 8 ≤ ls.length) (w : BitVec 64) :
    m.canWrite (g.T + 104#64 + BitVec.ofNat 64 o) 8 = true ∧
    g.Mem Sav k (m.write64 (g.T + 104#64 + BitVec.ofNat 64 o) w) cbx (splice ls o (unpack64 w)) := by
  have h' := Satisfies.of_eq h (Q := ((g.T + 104#64) ↦ₛ ls) ∗ ((g.c ↦ₛ cbx) ∗
    ioMid g.io g.ip g.op g.x g.o g.y k ∗ bytesIn g.roK g.kp g.ks ∗ g.D ∗ Sav ∗ g.R)) (by ac_rfl)
  have s := sat_write64' h' o ho w
  exact ⟨s.1, Satisfies.of_eq s.2 (by ac_rfl)⟩

/-- The unprocessed input. -/
theorem Mem.rdIn (h : g.Mem Sav k m cbx ls) (hy : Hyp cpu g) (hk : k ≤ g.N) (j n : Nat) (hj : k ≤ j)
    (hn : j + n ≤ g.N) : Readable m (g.ip + BitVec.ofNat 64 j) (sl g.x j n) := by
  have h' := Satisfies.of_eq h (Q := ioMid g.io g.ip g.op g.x g.o g.y k ∗ ((g.c ↦ₛ cbx) ∗
    ((g.T + 104#64) ↦ₛ ls) ∗ bytesIn g.roK g.kp g.ks ∗ g.D ∗ Sav ∗ g.R)) (by ac_rfl)
  exact ioMid_read h' (by rw [hy.ylen]; exact hk) j n hj hn

/-- A store of the next `n` output bytes. -/
theorem Mem.out (h : g.Mem Sav k m cbx ls) (hy : Hyp cpu g) (n : Nat) (hk : k + n ≤ g.N) :
    ∃ buf : List (BitVec 8), buf.length = g.N ∧ ∃ G : SepProp, (m ⊨ (g.op ↦ₛ buf) ∗ G) ∧
      ∀ (m' : Memory), (m' ⊨ (g.op ↦ₛ splice buf k (sl g.y k n)) ∗ G) →
        g.Mem Sav (k + n) m' cbx ls := by
  have h' := Satisfies.of_eq h (Q := ioMid g.io g.ip g.op g.x g.o g.y k ∗ ((g.c ↦ₛ cbx) ∗
    ((g.T + 104#64) ↦ₛ ls) ∗ bytesIn g.roK g.kp g.ks ∗ g.D ∗ Sav ∗ g.R)) (by ac_rfl)
  obtain ⟨buf, hb, G, h1, h2⟩ := ioMid_write h' hy.ylen hy.olen n hk
  exact ⟨buf, hb, G, h1, fun m' h3 => Satisfies.of_eq (h2 m' h3) (by ac_rfl)⟩

theorem Mem.out64 (h : g.Mem Sav k m cbx ls) (hy : Hyp cpu g) (hk : k + 8 ≤ g.N) (w : BitVec 64)
    (hw : unpack64 w = sl g.y k 8) :
    m.canWrite (g.op + BitVec.ofNat 64 k) 8 = true ∧
    g.Mem Sav (k + 8) (m.write64 (g.op + BitVec.ofNat 64 k) w) cbx ls := by
  obtain ⟨buf, hb, G, h1, h2⟩ := h.out hy 8 hk
  have s := sat_write64' h1 k (by omega) w
  rw [hw] at s
  exact ⟨s.1, h2 _ s.2⟩

theorem Mem.out8 (h : g.Mem Sav k m cbx ls) (hy : Hyp cpu g) (hk : k < g.N) (b : BitVec 8)
    (hw : [b] = sl g.y k 1) :
    m.canWrite (g.op + BitVec.ofNat 64 k) 1 = true ∧
    g.Mem Sav (k + 1) (m.write8 (g.op + BitVec.ofNat 64 k) b) cbx ls := by
  obtain ⟨buf, hb, G, h1, h2⟩ := h.out hy 1 hk
  have s := A.sat_write8 h1 k (by omega) b
  have e : buf.set k b = splice buf k (sl g.y k 1) := by
    rw [← hw]; unfold splice
    rw [List.set_eq_take_append_cons_drop, if_pos (by omega)]; simp
  rw [e] at s
  exact ⟨s.1, h2 _ s.2⟩

end Run

end AesGcm128.D

end
end

section
section
/-! # The block-at-a-time functions: the representation at entry and at return, the saved registers -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000

namespace AesGcm128.D

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem bytesOfBlock_blockOfBytes (bs : List (BitVec 8)) (h : bs.length = 16) :
    bytesOfBlock (blockOfBytes bs) = bs := by
  match bs, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    rw [bytesOfBlock_list]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      interval_cases i <;> simp

theorem uAt4_leBytes (bs : List (BitVec 8)) (off : Nat) (v : BitVec 32)
    (h : sl bs off 4 = leBytes 4 v) : uAt 4 bs off = v.toNat := by
  rw [← uAt_sl 4 bs off 4 (Nat.le_refl _), h]
  have e : ∀ j < 4, ((leBytes 4 v).getD (0 + j) 0).toNat = v.toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [Nat.zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [leBytes_length]; exact hj), Option.getD_some,
      leBytes_getElem, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := v.isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

variable {g : Run}


def Hyp.oldMsg (h : Hyp cpu g) : MsgRep g.cb g.key g.iv g.A g.ct := h.rep.2.2.2

theorem Hyp.lmsg0 (h : Hyp cpu g) : uAt 8 g.cb 56 = g.off := h.oldMsg.2.2.1

/-- The context with the new message length stored. -/
def cb1 (g : Run) : List (BitVec 8) :=
  splice g.cb 56 (unpack64 (BitVec.ofNat 64 (g.off + g.N)))

theorem Hyp.cb1_len (h : Hyp cpu g) : (cb1 g).length = 448 := by
  unfold cb1; rw [splice_length _ _ _ (by rw [unpack64_length, h.cb]; omega), h.cb]

theorem Hyp.cb1_ne (h : Hyp cpu g) (a n : Nat) (ha : a + n ≤ 56 ∨ 64 ≤ a) :
    sl (cb1 g) a n = sl g.cb a n := by
  unfold cb1
  exact sl_splice_ne _ _ _ _ _ (by rw [unpack64_length, h.cb]; omega)
    (by rw [unpack64_length]; omega)

theorem Hyp.cb1_uAt (h : Hyp cpu g) (k a : Nat) (ha : a + k ≤ 56 ∨ 64 ≤ a) :
    uAt k (cb1 g) a = uAt k g.cb a :=
  uAt_of_sl k _ _ a k (Nat.le_refl _) (h.cb1_ne a k ha)

/-- A context agreeing with the old one outside `len.msg`, `Xi`, `mres`, `ares` and `Xn`. -/
theorem Hyp.ctx0 (h : Hyp cpu g) (cbx : List (BitVec 8)) (μ : Nat) (T : List (BitVec 8))
    (hl : cbx.length = 448) (h0 : sl cbx 0 56 = sl g.cb 0 56)
    (h56 : sl cbx 56 8 = sl (cb1 g) 56 8) (htab : sl cbx 80 296 = sl g.cb 80 296)
    (hares : uAt 4 cbx 380 = 0) (hptr : sl cbx 384 16 = sl g.cb 384 16)
    (hgh : PG g.H g.A T (sl cbx 64 16) (sl cbx 400 48) μ) : g.Ctx cbx g.off μ T := by
  have sub : ∀ a n, a + n ≤ 56 → sl cbx a n = sl g.cb a n := by
    intro a n ha
    have e : ∀ bs : List (BitVec 8), sl bs a n = sl (sl bs 0 56) a n := by
      intro bs; rw [sl_sl _ _ _ _ _ ha, Nat.zero_add]
    rw [e cbx, e g.cb, h0]
  have m := h.oldMsg
  refine ⟨hl, ?_, ?_, sub 32 24 (by omega), ?_, htab, hares, hptr, hgh⟩
  · rw [sub 0 16 (by omega)]; exact m.2.2.2.1
  · intro hp
    rw [sub 16 16 (by omega)]; exact m.2.2.2.2.1 hp
  · have e : sl (cb1 g) 56 8 = unpack64 (BitVec.ofNat 64 (g.off + g.N)) := by
      unfold cb1
      rw [sl_splice_same _ _ _ _ (by rw [unpack64_length, h.cb]; omega) (by simp)]
    rw [← uAt_sl 8 cbx 56 8 (Nat.le_refl _), h56, e, A.uAt8_unpack, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt]
    have := h.lim; omega

/-- Entry with no pending AAD: the buffered bytes are those of the representation. -/
theorem Hyp.entry0 (h : Hyp cpu g) (hares : uAt 4 g.cb 380 = 0) :
    ∃ μ : Nat, uAt 4 g.cb 376 = μ ∧ μ < 32 ∧ μ % 16 = g.off % 16 ∧ (g.off % 16 = 0 → μ = 0) ∧
      g.Ctx (cb1 g) g.off μ g.C := by
  have m := h.oldMsg
  obtain ⟨_, _, _, _, _, m6, m7, m8, m9⟩ := m
  refine ⟨_, rfl, m6, m7, m8, ?_⟩
  refine h.ctx0 (cb1 g) _ _ h.cb1_len (h.cb1_ne 0 56 (by omega)) rfl (h.cb1_ne 80 296 (by omega))
    (by rw [h.cb1_uAt 4 380 (by omega)]; exact hares) (h.cb1_ne 384 16 (by omega)) ?_
  rw [h.cb1_ne 64 16 (by omega), h.cb1_ne 400 48 (by omega)]
  have hC : g.C = g.ct.getD [] := rfl
  cases hct : g.ct with
  | some C0 =>
    rw [hct] at m9 hC
    simp only [Option.getD_some] at m9 hC
    intro t ht
    have e : (sl g.cb 400 48).take (uAt 4 g.cb 376) = (g.cb.drop 400).take (uAt 4 g.cb 376) := by
      show ((g.cb.drop 400).take 48).take _ = _
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [e, hC]
    exact m9.2 t ht
  | none =>
    rw [hct] at m9 hC m7 m8
    simp only [Option.getD_none] at m9 hC m7 m8
    have e0 : uAt 4 g.cb 376 = 0 := m8 rfl
    have hA : g.A.length % 16 = 0 := by rw [← m9.1]; exact hares
    rw [e0, hC]
    have e : sl g.cb 64 16 = aadXi g.H g.A := m9.2
    rw [e]
    exact PG_aad0 _ _ _ hA

/-- With pending AAD there is no message yet, and nothing is buffered. -/
theorem Hyp.entry_aad (h : Hyp cpu g) (hares : uAt 4 g.cb 380 ≠ 0) :
    g.ct = none ∧ g.off = 0 ∧ g.C = [] ∧ uAt 4 g.cb 376 = 0 ∧ g.A.length % 16 ≠ 0 ∧
      sl g.cb 64 16 = aadXi g.H g.A := by
  have m := h.oldMsg
  obtain ⟨_, _, _, _, _, _, _, m8, m9⟩ := m
  have hC : g.C = g.ct.getD [] := rfl
  cases hct : g.ct with
  | some C0 =>
    rw [hct] at m9
    exact absurd m9.1 hares
  | none =>
    rw [hct] at m9 hC m8
    simp only [Option.getD_none] at m9 hC m8
    refine ⟨rfl, ?_, hC, m8 rfl, ?_, m9.2⟩
    · show g.C.length = 0
      rw [hC]; rfl
    · rw [← m9.1]; exact hares

/-! ## The representation at return -/

theorem Hyp.final (h : Hyp cpu g) (cbx Z : List (BitVec 8)) (μ : Nat) (hZ : Z.length = g.N)
    (hC : g.Ctx cbx (g.off + g.N) μ (g.C ++ Z))
    (hmres : sl cbx 376 4 = leBytes 4 (BitVec.ofNat 32 μ)) (h1 : μ < 32)
    (h2 : μ % 16 = (g.off + g.N) % 16) (h3 : (g.off + g.N) % 16 = 0 → μ = 0) :
    gcmRepAll g.cfg g.pl g.c g.kp cbx ⟨g.key, some g.iv, g.A, some (g.C ++ Z)⟩ ∧
      (g.cfg = bulkCfg → (g.C ++ Z).length % 16 = 0 →
        GcmView g.pl g.kp cbx g.key g.iv g.A (g.C ++ Z)) := by
  have L : (g.C ++ Z).length = g.off + g.N := by rw [List.length_append, hZ]
  have um : uAt 4 cbx 376 = μ := by
    rw [uAt4_leBytes _ _ _ hmres, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have m := h.oldMsg
  have mid : ∀ a n, 32 ≤ a → a + n ≤ 56 → sl cbx a n = sl g.cb a n := by
    intro a n ha hb
    have e : ∀ bs : List (BitVec 8), sl bs a n = sl (sl bs 32 24) (a - 32) n := by
      intro bs; rw [sl_sl _ _ _ _ _ (by omega), show 32 + (a - 32) = a by omega]
    rw [e cbx, e g.cb, hC.mid]
  have ptr : ∀ a n, 384 ≤ a → a + n ≤ 400 → uAt n cbx a = uAt n g.cb a := by
    intro a n ha hb
    refine uAt_of_sl n _ _ a n (Nat.le_refl _) ?_
    have e : ∀ bs : List (BitVec 8), sl bs a n = sl (sl bs 384 16) (a - 384) n := by
      intro bs; rw [sl_sl _ _ _ _ _ (by omega), show 384 + (a - 384) = a by omega]
    rw [e cbx, e g.cb, hC.ptr]
  have tab : ∀ a n, 80 ≤ a → a + n ≤ 376 → uAt n cbx a = uAt n g.cb a := by
    intro a n ha hb
    exact uAt_of_sl n _ _ a n (Nat.le_refl _) (hC.sub_tab h.cb a n ha hb)
  have h48 : uAt 8 cbx 48 = g.A.length := by
    rw [uAt_of_sl 8 cbx g.cb 48 8 (Nat.le_refl _) (mid 48 8 (by omega) (by omega))]
    exact m.2.1
  have htab : sl cbx 96 (htLen g.cfg.pmull) = AesGcmAll128.B.htab g.cfg.pmull g.H := hC.htab h
  have hfn : uAt 8 cbx 360 = g.fnH.toNat := by
    rw [tab 360 8 (by omega) (by omega)]; exact ghashRep_360 h.rep.1
  have hks : uAt 8 cbx 392 = g.kp.toNat := by
    rw [ptr 392 8 (by omega) (by omega)]; exact h.rep.2.2.1
  have yi : cbx.take 16 = bytesOfBlock (incN (1 + (g.off + g.N + 15) / 16) g.J) := hC.yi
  have ebuf : (sl cbx 400 48).take μ = (cbx.drop 400).take μ := by
    show ((cbx.drop 400).take 48).take _ = _
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have gh : ∀ t : List (BitVec 8), (μ + t.length) % 16 = 0 →
      ghashFrom g.H ((cbx.drop 64).take 16) ((cbx.drop 400).take μ ++ t) =
        bytesOfBlock (ghashBytes g.H (zeroPad16 g.A ++ (g.C ++ Z) ++ t)) := by
    intro t ht
    rw [← ebuf]; exact hC.gh t ht
  refine ⟨⟨ghashRep_mk htab hfn ?_, ?_, hks, ?_⟩, fun hbulk hz => ?_⟩
  · rw [tab 368 8 (by omega) (by omega)]; exact ghashRep_368 h.rep.1
  · rw [ptr 384 8 (by omega) (by omega)]; exact h.rep.2.1
  · refine ⟨?_, h48, ?_, ?_, ?_, ?_, ?_, ?_, hC.ares, ?_⟩
    · show sl cbx 32 16 = _
      rw [mid 32 16 (by omega) (by omega)]; exact m.1
    · simp only [Option.getD_some, L]; exact hC.lmsg
    · simp only [Option.getD_some, L]; exact yi
    · simp only [Option.getD_some, L]; exact hC.ek
    · rw [um]; exact h1
    · simp only [Option.getD_some, L, um]; exact h2
    · simp only [Option.getD_some, L, um]; exact h3
    · simp only [um]; exact gh
  · rw [L] at hz
    have e0 : μ = 0 := h3 hz
    have hp : g.cfg.pmull = true := by rw [hbulk]; rfl
    have htab' : sl cbx 96 192 = htable g.H := by rw [hp] at htab; exact htab
    have hfn' : uAt 8 cbx 360 = (opensslDebianAesGcmAllLib.fnAddr g.pl "gcm_ghash_v8").toNat := by
      have := hfn; rw [show g.fnH = opensslDebianAesGcmAllLib.fnAddr g.pl (ghashName true) by
        simp only [Run.fnH, hp]] at this
      exact this
    refine ⟨by rw [L]; exact hz, ?_, h48, by rw [L]; exact hC.lmsg, ?_, htab', hfn',
      by rw [um, e0], hC.ares, hks⟩
    · rw [L, yi, show (g.off + g.N + 15) / 16 = (g.off + g.N) / 16 by omega]
    · have := gh [] (by rw [e0]; rfl)
      rw [e0, List.take_zero, List.nil_append, List.append_nil] at this
      have e : ∀ z : List (BitVec 8), ghashFrom g.H z [] = bytesOfBlock (blockOfBytes z) :=
        fun _ => rfl
      rw [e, bytesOfBlock_blockOfBytes] at this
      · exact this
      · exact sl_length _ _ _ (by rw [hC.len]; omega)

end AesGcm128.D

end
end

section
section
/-! # Code of `CRYPTO_gcm128_decrypt` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000

namespace AesGcm128.D.Dec

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

def W_dA : List (BitVec 32) :=
  [0xd503233f, 0xa9b77bfd, 0xaa0103e7, 0xb27b7be1, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90573fb,
   0xaa0003fb, 0xa9585414, 0xf9401c00, 0xab030000, 0xfa413002, 0x54001d28]
theorem sl_dA : Slice 60804 W_dA := by unfold Slice W_dA; decide +kernel
theorem nr_dA : A.noRel 60804 (4 * W_dA.length) = true := by unfold A.noRel; decide +kernel
def I_dA : List Instr :=
  [.hint 0x19#7,
   .stp (RegWidth.W64) (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PreIndex (Reg.sp) 0xffffffffffffff70#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x07#5) (Reg.xzr) (Reg.gpr 0x01#5) (ShiftType.LSL) 0,
   .logicalImm (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) 0x0000000fffffffe0#64,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1d#5) (Reg.sp) 0x000#12 false,
   .stp (RegWidth.W64) (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64),
   .stp (RegWidth.W64) (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64),
   .stp (RegWidth.W64) (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1b#5) (Reg.xzr) (Reg.gpr 0x00#5) (ShiftType.LSL) 0,
   .ldp (RegWidth.W64) false (Reg.gpr 0x14#5) (Reg.gpr 0x15#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000180#64),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.gpr 0x00#5) 0x0000000000000038#64),
   .addSubShift (RegWidth.W64) (AddSubOp.ADDS) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5) (Reg.gpr 0x03#5) (ShiftType.LSL) 0,
   .condCompareReg (RegWidth.W64) true (Reg.gpr 0x00#5) (Reg.gpr 0x01#5) 0x2#4 (CondCode.CC),
   .bCond (CondCode.HI) 0x00000000000003a4#64]
theorem dc_dA : W_dA.map decode = I_dA.map some := by rfl
/-- Fetch of instruction `i` of the segment at 60804. -/
theorem f_dA {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    (ins : Instr) (hi : I_dA[i]? = some ins) (hoff : off = 60804 + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  A.fetch_list hP hCL sl_dA nr_dA dc_dA (by decide) i off ins hi hoff

def W_dB : List (BitVec 32) :=
  [0xa90363f7, 0xaa0303f7, 0xa9046bf9, 0xaa0203fa, 0xb9417f61, 0xf9001f60, 0x34000321, 0xb5001803,
   0xf940bb62, 0x91018361, 0x91010360, 0xd63f0040, 0xb9017f7f, 0xa94363f7, 0x52800000, 0xa9446bf9,
   0xa94153f3, 0xa9425bf5, 0xa94573fb, 0xa8c97bfd, 0xd50323bf, 0xd2800001, 0xd2800002, 0xd2800003,
   0xd2800004, 0xd2800005, 0xd2800006, 0xd2800007, 0xd2800010, 0xd2800011, 0xd65f03c0]
theorem sl_dB : Slice 60860 W_dB := by unfold Slice W_dB; decide +kernel
theorem nr_dB : A.noRel 60860 (4 * W_dB.length) = true := by unfold A.noRel; decide +kernel
def I_dB : List Instr :=
  [.stp (RegWidth.W64) (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x17#5) (Reg.xzr) (Reg.gpr 0x03#5) (ShiftType.LSL) 0,
   .stp (RegWidth.W64) (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1a#5) (Reg.xzr) (Reg.gpr 0x02#5) (ShiftType.LSL) 0,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x000000000000017c#64),
   .str (MemWidth.X64) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000038#64),
   .cbz (RegWidth.W32) false (Reg.gpr 0x01#5) 0x0000000000000064#64,
   .cbz (RegWidth.W64) true (Reg.gpr 0x03#5) 0x0000000000000300#64,
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x02#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000170#64),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x01#5) (Reg.gpr 0x1b#5) 0x060#12 false,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x1b#5) 0x040#12 false,
   .blr (Reg.gpr 0x02#5),
   .str (MemWidth.W32) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x000000000000017c#64),
   .ldp (RegWidth.W64) false (Reg.gpr 0x17#5) (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x0000000000000030#64),
   .moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0000#16 0,
   .ldp (RegWidth.W64) false (Reg.gpr 0x19#5) (Reg.gpr 0x1a#5) (AddrMode.Offset (Reg.sp) 0x0000000000000040#64),
   .ldp (RegWidth.W64) false (Reg.gpr 0x13#5) (Reg.gpr 0x14#5) (AddrMode.Offset (Reg.sp) 0x0000000000000010#64),
   .ldp (RegWidth.W64) false (Reg.gpr 0x15#5) (Reg.gpr 0x16#5) (AddrMode.Offset (Reg.sp) 0x0000000000000020#64),
   .ldp (RegWidth.W64) false (Reg.gpr 0x1b#5) (Reg.gpr 0x1c#5) (AddrMode.Offset (Reg.sp) 0x0000000000000050#64),
   .ldp (RegWidth.W64) false (Reg.gpr 0x1d#5) (Reg.gpr 0x1e#5) (AddrMode.PostIndex (Reg.sp) 0x0000000000000090#64),
   .hint 0x1d#7,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x01#5) 0x0000#16 0,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x02#5) 0x0000#16 0,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x03#5) 0x0000#16 0,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x04#5) 0x0000#16 0,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x05#5) 0x0000#16 0,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x06#5) 0x0000#16 0,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x07#5) 0x0000#16 0,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x10#5) 0x0000#16 0,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x11#5) 0x0000#16 0,
   .ret (Reg.gpr 0x1e#5)]
theorem dc_dB : W_dB.map decode = I_dB.map some := by rfl
/-- Fetch of instruction `i` of the segment at 60860. -/
theorem f_dB {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    (ins : Instr) (hi : I_dB[i]? = some ins) (hoff : off = 60860 + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  A.fetch_list hP hCL sl_dB nr_dB dc_dB (by decide) i off ins hi hoff

def W_dC : List (BitVec 32) :=
  [0xb9417b63, 0xb9400f79, 0x72000c60, 0xb9006be0, 0x5ac00b20, 0xb9006fe0, 0x54001780, 0xb4000d37,
   0xb9406be4, 0x8b234361, 0x384014e0, 0xd10006f7, 0x11000498, 0x11000463, 0x8b244362, 0x39064020,
   0x72000f04, 0xb9006be4, 0xfa401ae4, 0x39404041, 0x4a010000, 0x38001740, 0x54fffe41, 0xf9003be7,
   0x2a0403e0, 0x35000ae0, 0xf940b765, 0x91064362, 0x91018361, 0x91010360, 0xd63f00a0, 0xf9403be7,
   0x91018360, 0xf9003be0, 0x91010360, 0xf9003fe0, 0xf12ffeff, 0x54000529, 0x913000fc, 0x91004376,
   0xa94703e1, 0xd1300393, 0xf940b765, 0xaa1303e2, 0xd2818003, 0xaa1a03f9, 0xd63f00a0, 0xb9406ff8,
   0xd503201f, 0xd503201f, 0xaa1603e1, 0xaa1b03e0, 0xaa1503e2, 0x11000718, 0xd63f0280, 0x91004273,
   0x5ac00b00, 0xb9000f60, 0xaa1c03e7, 0xf9400b61, 0x91004339, 0xf85f0260, 0xca010000, 0xf81f0320,
   0xf85f8260, 0xf9400f61, 0xca010000, 0xf81f8320, 0xeb1c027f, 0x54fffda1, 0xb9406fe0, 0xd13002f7,
   0x9130035a, 0x9130039c, 0x11030000, 0xb9006fe0, 0xf12ffeff, 0x54fffb68]
theorem sl_dC : Slice 60984 W_dC := by unfold Slice W_dC; decide +kernel
theorem nr_dC : A.noRel 60984 (4 * W_dC.length) = true := by unfold A.noRel; decide +kernel
def I_dC : List Instr :=
  [.ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x03#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000178#64),
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x000000000000000c#64),
   .logicalImm (RegWidth.W32) (LogicalOp.ANDS) (Reg.gpr 0x00#5) (Reg.gpr 0x03#5) 0x0000000f0000000f#64,
   .str (MemWidth.W32) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .dataProc1 (RegWidth.W32) (DataProc1Op.REV) (Reg.gpr 0x00#5) (Reg.gpr 0x19#5),
   .str (MemWidth.W32) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x000000000000006c#64),
   .bCond (CondCode.EQ) 0x00000000000002f0#64,
   .cbz (RegWidth.W64) false (Reg.gpr 0x17#5) 0x00000000000001a4#64,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x04#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .addSubExt (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x01#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x03#5) (ExtendType.UXTW) 0,
   .ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x00#5) (AddrMode.PostIndex (Reg.gpr 0x07#5) 0x0000000000000001#64),
   .addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x17#5) (Reg.gpr 0x17#5) 0x001#12 false,
   .addSubImm (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x04#5) 0x001#12 false,
   .addSubImm (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.gpr 0x03#5) 0x001#12 false,
   .addSubExt (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x04#5) (ExtendType.UXTW) 0,
   .str (MemWidth.B8) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.gpr 0x01#5) 0x0000000000000190#64),
   .logicalImm (RegWidth.W32) (LogicalOp.ANDS) (Reg.gpr 0x04#5) (Reg.gpr 0x18#5) 0x0000000f0000000f#64,
   .str (MemWidth.W32) (Reg.gpr 0x04#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .condCompareImm (RegWidth.W64) true (Reg.gpr 0x17#5) 0x00#5 0x4#4 (CondCode.NE),
   .ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x02#5) 0x0000000000000010#64),
   .logicalShift (RegWidth.W32) (LogicalOp.EOR) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5) (Reg.gpr 0x01#5) (ShiftType.LSL) 0,
   .str (MemWidth.B8) (Reg.gpr 0x00#5) (AddrMode.PostIndex (Reg.gpr 0x1a#5) 0x0000000000000001#64),
   .bCond (CondCode.NE) 0xffffffffffffffc8#64,
   .str (MemWidth.X64) (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .logicalShift (RegWidth.W32) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x04#5) (ShiftType.LSL) 0,
   .cbz (RegWidth.W32) true (Reg.gpr 0x00#5) 0x000000000000015c#64,
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x05#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000168#64),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x1b#5) 0x190#12 false,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x01#5) (Reg.gpr 0x1b#5) 0x060#12 false,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x1b#5) 0x040#12 false,
   .blr (Reg.gpr 0x05#5),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x1b#5) 0x060#12 false,
   .str (MemWidth.X64) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x1b#5) 0x040#12 false,
   .str (MemWidth.X64) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64),
   .addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x17#5) 0xbff#12 false,
   .bCond (CondCode.LS) 0x00000000000000a4#64,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x07#5) 0xc00#12 false,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x16#5) (Reg.gpr 0x1b#5) 0x010#12 false,
   .ldp (RegWidth.W64) false (Reg.gpr 0x01#5) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x13#5) (Reg.gpr 0x1c#5) 0xc00#12 false,
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x05#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000168#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x03#5) 0x0c00#16 0,
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x19#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0,
   .blr (Reg.gpr 0x05#5),
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x18#5) (AddrMode.Offset (Reg.sp) 0x000000000000006c#64),
   .nop,
   .nop,
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0,
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0,
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
   .addSubImm (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x18#5) 0x001#12 false,
   .blr (Reg.gpr 0x14#5),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 0x010#12 false,
   .dataProc1 (RegWidth.W32) (DataProc1Op.REV) (Reg.gpr 0x00#5) (Reg.gpr 0x18#5),
   .str (MemWidth.W32) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x000000000000000c#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x07#5) (Reg.xzr) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0,
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000010#64),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x19#5) (Reg.gpr 0x19#5) 0x010#12 false,
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x00#5) (AddrMode.UnscaledOffset (Reg.gpr 0x13#5) 0xfffffffffffffff0#64),
   .logicalShift (RegWidth.W64) (LogicalOp.EOR) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5) (Reg.gpr 0x01#5) (ShiftType.LSL) 0,
   .str (MemWidth.X64) (Reg.gpr 0x00#5) (AddrMode.UnscaledOffset (Reg.gpr 0x19#5) 0xfffffffffffffff0#64),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x00#5) (AddrMode.UnscaledOffset (Reg.gpr 0x13#5) 0xfffffffffffffff8#64),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000018#64),
   .logicalShift (RegWidth.W64) (LogicalOp.EOR) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5) (Reg.gpr 0x01#5) (ShiftType.LSL) 0,
   .str (MemWidth.X64) (Reg.gpr 0x00#5) (AddrMode.UnscaledOffset (Reg.gpr 0x19#5) 0xfffffffffffffff8#64),
   .addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x13#5) (Reg.gpr 0x1c#5) (ShiftType.LSL) 0,
   .bCond (CondCode.NE) 0xffffffffffffffb4#64,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x000000000000006c#64),
   .addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x17#5) (Reg.gpr 0x17#5) 0xc00#12 false,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) 0xc00#12 false,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) 0xc00#12 false,
   .addSubImm (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5) 0x0c0#12 false,
   .str (MemWidth.W32) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x000000000000006c#64),
   .addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x17#5) 0xbff#12 false,
   .bCond (CondCode.HI) 0xffffffffffffff6c#64]
theorem dc_dC : W_dC.map decode = I_dC.map some := by rfl
/-- Fetch of instruction `i` of the segment at 60984. -/
theorem f_dC {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    (ins : Instr) (hi : I_dC[i]? = some ins) (hoff : off = 60984 + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  A.fetch_list hP hCL sl_dC nr_dC dc_dC (by decide) i off ins hi hoff

def W_dD : List (BitVec 32) :=
  [0xf27ceee3, 0x54000461, 0xf9003be7, 0xb4000397, 0x91004373, 0xaa1503e2, 0xaa1303e1, 0xaa1b03e0,
   0xd63f0280, 0xf9403be7, 0xd10006e1, 0xb9406fe0, 0xd2800002, 0x11000400, 0x5ac00800, 0xb9000f60,
   0xb9406be0, 0xb020003, 0x386268e0, 0x8b030363, 0x39064060, 0x38626a63, 0x4a030000, 0x38226b40,
   0x91000442, 0xeb17005f, 0x54fffec1, 0xb9406be0, 0x11000418, 0xb010300, 0xb9006be0, 0xb9406be0,
   0xb9017b60, 0x17ffff7f, 0xb9017b63, 0x17ffff7d]
theorem sl_dD : Slice 61296 W_dD := by unfold Slice W_dD; decide +kernel
theorem nr_dD : A.noRel 61296 (4 * W_dD.length) = true := by unfold A.noRel; decide +kernel
def I_dD : List Instr :=
  [.logicalImm (RegWidth.W64) (LogicalOp.ANDS) (Reg.gpr 0x03#5) (Reg.gpr 0x17#5) 0xfffffffffffffff0#64,
   .bCond (CondCode.NE) 0x000000000000008c#64,
   .str (MemWidth.X64) (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .cbz (RegWidth.W64) false (Reg.gpr 0x17#5) 0x0000000000000070#64,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x1b#5) 0x010#12 false,
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x13#5) (ShiftType.LSL) 0,
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0,
   .blr (Reg.gpr 0x14#5),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x01#5) (Reg.gpr 0x17#5) 0x001#12 false,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x000000000000006c#64),
   .moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x02#5) 0x0000#16 0,
   .addSubImm (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5) 0x001#12 false,
   .dataProc1 (RegWidth.W32) (DataProc1Op.REV) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5),
   .str (MemWidth.W32) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x000000000000000c#64),
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .addSubShift (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.gpr 0x00#5) (Reg.gpr 0x02#5) (ShiftType.LSL) 0,
   .ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x00#5) (AddrMode.RegOffset (Reg.gpr 0x07#5) (Reg.gpr 0x02#5) (ExtendType.UXTX) 0),
   .addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.gpr 0x1b#5) (Reg.gpr 0x03#5) (ShiftType.LSL) 0,
   .str (MemWidth.B8) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.gpr 0x03#5) 0x0000000000000190#64),
   .ldr (RegWidth.W32) (MemWidth.B8) false (Reg.gpr 0x03#5) (AddrMode.RegOffset (Reg.gpr 0x13#5) (Reg.gpr 0x02#5) (ExtendType.UXTX) 0),
   .logicalShift (RegWidth.W32) (LogicalOp.EOR) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5) (Reg.gpr 0x03#5) (ShiftType.LSL) 0,
   .str (MemWidth.B8) (Reg.gpr 0x00#5) (AddrMode.RegOffset (Reg.gpr 0x1a#5) (Reg.gpr 0x02#5) (ExtendType.UXTX) 0),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x02#5) 0x001#12 false,
   .addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x02#5) (Reg.gpr 0x17#5) (ShiftType.LSL) 0,
   .bCond (CondCode.NE) 0xffffffffffffffd8#64,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .addSubImm (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x18#5) (Reg.gpr 0x00#5) 0x001#12 false,
   .addSubShift (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x18#5) (Reg.gpr 0x01#5) (ShiftType.LSL) 0,
   .str (MemWidth.W32) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .str (MemWidth.W32) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000178#64),
   .b 0xfffffffffffffdfc#64,
   .str (MemWidth.W32) (Reg.gpr 0x03#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000178#64),
   .b 0xfffffffffffffdf4#64]
theorem dc_dD : W_dD.map decode = I_dD.map some := by rfl
/-- Fetch of instruction `i` of the segment at 61296. -/
theorem f_dD {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    (ins : Instr) (hi : I_dD[i]? = some ins) (hoff : off = 61296 + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  A.fetch_list hP hCL sl_dD nr_dD dc_dD (by decide) i off ins hi hoff

def W_dE : List (BitVec 32) :=
  [0x91018360, 0xf9003be0, 0x91010360, 0xf9003fe0, 0xa94703e1, 0xaa0703e2, 0xf940b765, 0xf9003be7,
   0xd10042f8, 0xaa1a03f3, 0x91004376, 0xd63f00a0, 0xf9403be7, 0xd344fee0, 0xb9406fe5, 0xd1000406,
   0x8b001343, 0xaa0703fc, 0xf9003be6, 0xaa1603e1, 0xb9007be5, 0xaa1b03e0, 0xa9081fe3, 0xaa1503e2,
   0x91004273, 0xd63f0280, 0x9100439c, 0xb9407be5, 0xa9481fe3, 0x110004a5, 0x5ac008a0, 0xb9000f60,
   0xf9400b61, 0xf85f0380, 0xf9403be6, 0xca010000, 0xf81f0260, 0xf85f8380, 0xf9400f61, 0xca010000,
   0xf81f8260, 0xeb03027f, 0x54fffd01, 0xb9406fe1, 0x927cef00, 0x910040e7, 0x9100435a, 0x11000439,
   0x8b0000e7, 0x8b00035a, 0x92400ef7, 0xb060320, 0xb9006fe0, 0x17ffffa9]
theorem sl_dE : Slice 61440 W_dE := by unfold Slice W_dE; decide +kernel
theorem nr_dE : A.noRel 61440 (4 * W_dE.length) = true := by unfold A.noRel; decide +kernel
def I_dE : List Instr :=
  [.addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x1b#5) 0x060#12 false,
   .str (MemWidth.X64) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x1b#5) 0x040#12 false,
   .str (MemWidth.X64) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64),
   .ldp (RegWidth.W64) false (Reg.gpr 0x01#5) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x05#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000168#64),
   .str (MemWidth.X64) (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x18#5) (Reg.gpr 0x17#5) 0x010#12 false,
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x13#5) (Reg.xzr) (Reg.gpr 0x1a#5) (ShiftType.LSL) 0,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x16#5) (Reg.gpr 0x1b#5) 0x010#12 false,
   .blr (Reg.gpr 0x05#5),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .bitfield (RegWidth.W64) (BitfieldOp.UBFM) (Reg.gpr 0x00#5) (Reg.gpr 0x17#5) 4 63,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x05#5) (AddrMode.Offset (Reg.sp) 0x000000000000006c#64),
   .addSubImm (RegWidth.W64) (AddSubOp.SUB) (Reg.gpr 0x06#5) (Reg.gpr 0x00#5) 0x001#12 false,
   .addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x03#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x00#5) (ShiftType.LSL) 4,
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x1c#5) (Reg.xzr) (Reg.gpr 0x07#5) (ShiftType.LSL) 0,
   .str (MemWidth.X64) (Reg.gpr 0x06#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x01#5) (Reg.xzr) (Reg.gpr 0x16#5) (ShiftType.LSL) 0,
   .str (MemWidth.W32) (Reg.gpr 0x05#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.gpr 0x1b#5) (ShiftType.LSL) 0,
   .stp (RegWidth.W64) (Reg.gpr 0x03#5) (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64),
   .logicalShift (RegWidth.W64) (LogicalOp.ORR) (Reg.gpr 0x02#5) (Reg.xzr) (Reg.gpr 0x15#5) (ShiftType.LSL) 0,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x13#5) (Reg.gpr 0x13#5) 0x010#12 false,
   .blr (Reg.gpr 0x14#5),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1c#5) (Reg.gpr 0x1c#5) 0x010#12 false,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x05#5) (AddrMode.Offset (Reg.sp) 0x0000000000000078#64),
   .ldp (RegWidth.W64) false (Reg.gpr 0x03#5) (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64),
   .addSubImm (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x05#5) (Reg.gpr 0x05#5) 0x001#12 false,
   .dataProc1 (RegWidth.W32) (DataProc1Op.REV) (Reg.gpr 0x00#5) (Reg.gpr 0x05#5),
   .str (MemWidth.W32) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x000000000000000c#64),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000010#64),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x00#5) (AddrMode.UnscaledOffset (Reg.gpr 0x1c#5) 0xfffffffffffffff0#64),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x06#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .logicalShift (RegWidth.W64) (LogicalOp.EOR) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5) (Reg.gpr 0x01#5) (ShiftType.LSL) 0,
   .str (MemWidth.X64) (Reg.gpr 0x00#5) (AddrMode.UnscaledOffset (Reg.gpr 0x13#5) 0xfffffffffffffff0#64),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x00#5) (AddrMode.UnscaledOffset (Reg.gpr 0x1c#5) 0xfffffffffffffff8#64),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000018#64),
   .logicalShift (RegWidth.W64) (LogicalOp.EOR) (Reg.gpr 0x00#5) (Reg.gpr 0x00#5) (Reg.gpr 0x01#5) (ShiftType.LSL) 0,
   .str (MemWidth.X64) (Reg.gpr 0x00#5) (AddrMode.UnscaledOffset (Reg.gpr 0x13#5) 0xfffffffffffffff8#64),
   .addSubShift (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x13#5) (Reg.gpr 0x03#5) (ShiftType.LSL) 0,
   .bCond (CondCode.NE) 0xffffffffffffffa0#64,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.sp) 0x000000000000006c#64),
   .logicalImm (RegWidth.W64) (LogicalOp.AND) (Reg.gpr 0x00#5) (Reg.gpr 0x18#5) 0xfffffffffffffff0#64,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) 0x010#12 false,
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) 0x010#12 false,
   .addSubImm (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x19#5) (Reg.gpr 0x01#5) 0x001#12 false,
   .addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x07#5) (Reg.gpr 0x07#5) (Reg.gpr 0x00#5) (ShiftType.LSL) 0,
   .addSubShift (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x1a#5) (Reg.gpr 0x1a#5) (Reg.gpr 0x00#5) (ShiftType.LSL) 0,
   .logicalImm (RegWidth.W64) (LogicalOp.AND) (Reg.gpr 0x17#5) (Reg.gpr 0x17#5) 0x000000000000000f#64,
   .addSubShift (RegWidth.W32) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x19#5) (Reg.gpr 0x06#5) (ShiftType.LSL) 0,
   .str (MemWidth.W32) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x000000000000006c#64),
   .b 0xfffffffffffffea4#64]
theorem dc_dE : W_dE.map decode = I_dE.map some := by rfl
/-- Fetch of instruction `i` of the segment at 61440. -/
theorem f_dE {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    (ins : Instr) (hi : I_dE[i]? = some ins) (hoff : off = 61440 + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  A.fetch_list hP hCL sl_dE nr_dE dc_dE (by decide) i off ins hi hoff

def W_dF : List (BitVec 32) :=
  [0xa9440f62, 0x52800201, 0xb9400f79, 0x52800020, 0xa9047f7f, 0xb9006be1, 0x5ac00b21, 0xb9006fe1,
   0xb9017f7f, 0xa9190f62, 0x7100001f, 0xfa4f1ae0, 0x54ffed89, 0xf940b765, 0x91018361, 0xb9406be3,
   0x91010360, 0xa90703e1, 0x91064362, 0xf90043e7, 0xd63f00a0, 0xf94043e7, 0xf12ffeff, 0x540000e9,
   0xb9006bff, 0x17ffff65, 0x7100007f, 0xb9006be3, 0x1a9f07e0, 0x17ffffed, 0x927ceee3, 0xb9006bff,
   0x17ffffae]
theorem sl_dF : Slice 61656 W_dF := by unfold Slice W_dF; decide +kernel
theorem nr_dF : A.noRel 61656 (4 * W_dF.length) = true := by unfold A.noRel; decide +kernel
def I_dF : List Instr :=
  [.ldp (RegWidth.W64) false (Reg.gpr 0x02#5) (Reg.gpr 0x03#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000040#64),
   .moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x01#5) 0x0010#16 0,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x19#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x000000000000000c#64),
   .moveWide (RegWidth.W32) (MoveWideOp.MOVZ) (Reg.gpr 0x00#5) 0x0001#16 0,
   .stp (RegWidth.W64) (Reg.xzr) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000040#64),
   .str (MemWidth.W32) (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .dataProc1 (RegWidth.W32) (DataProc1Op.REV) (Reg.gpr 0x01#5) (Reg.gpr 0x19#5),
   .str (MemWidth.W32) (Reg.gpr 0x01#5) (AddrMode.Offset (Reg.sp) 0x000000000000006c#64),
   .str (MemWidth.W32) (Reg.xzr) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x000000000000017c#64),
   .stp (RegWidth.W64) (Reg.gpr 0x02#5) (Reg.gpr 0x03#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000190#64),
   .addSubImm (RegWidth.W32) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x00#5) 0x000#12 false,
   .condCompareImm (RegWidth.W64) true (Reg.gpr 0x17#5) 0x0f#5 0x0#4 (CondCode.NE),
   .bCond (CondCode.LS) 0xfffffffffffffdb0#64,
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x05#5) (AddrMode.Offset (Reg.gpr 0x1b#5) 0x0000000000000168#64),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x01#5) (Reg.gpr 0x1b#5) 0x060#12 false,
   .ldr (RegWidth.W32) (MemWidth.W32) false (Reg.gpr 0x03#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x00#5) (Reg.gpr 0x1b#5) 0x040#12 false,
   .stp (RegWidth.W64) (Reg.gpr 0x01#5) (Reg.gpr 0x00#5) (AddrMode.Offset (Reg.sp) 0x0000000000000070#64),
   .addSubImm (RegWidth.W64) (AddSubOp.ADD) (Reg.gpr 0x02#5) (Reg.gpr 0x1b#5) 0x190#12 false,
   .str (MemWidth.X64) (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64),
   .blr (Reg.gpr 0x05#5),
   .ldr (RegWidth.W64) (MemWidth.X64) false (Reg.gpr 0x07#5) (AddrMode.Offset (Reg.sp) 0x0000000000000080#64),
   .addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x17#5) 0xbff#12 false,
   .bCond (CondCode.LS) 0x000000000000001c#64,
   .str (MemWidth.W32) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .b 0xfffffffffffffd94#64,
   .addSubImm (RegWidth.W32) (AddSubOp.SUBS) (Reg.xzr) (Reg.gpr 0x03#5) 0x000#12 false,
   .str (MemWidth.W32) (Reg.gpr 0x03#5) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .condSelect (RegWidth.W32) (CondSelectOp.CSINC) (Reg.gpr 0x00#5) (Reg.xzr) (Reg.xzr) (CondCode.EQ),
   .b 0xffffffffffffffb4#64,
   .logicalImm (RegWidth.W64) (LogicalOp.AND) (Reg.gpr 0x03#5) (Reg.gpr 0x17#5) 0xfffffffffffffff0#64,
   .str (MemWidth.W32) (Reg.xzr) (AddrMode.Offset (Reg.sp) 0x0000000000000068#64),
   .b 0xfffffffffffffeb8#64]
theorem dc_dF : W_dF.map decode = I_dF.map some := by rfl
/-- Fetch of instruction `i` of the segment at 61656. -/
theorem f_dF {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    (ins : Instr) (hi : I_dF[i]? = some ins) (hoff : off = 61656 + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  A.fetch_list hP hCL sl_dF nr_dF dc_dF (by decide) i off ins hi hoff

end AesGcm128.D.Dec

end
end

section
section
/-! # The calls on a run's memory, and the key-stream XOR -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000

namespace AesGcm128.D

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

variable {g : Run} {Sav : SepProp} {k : Nat} {m : Memory} {cbx ls : List (BitVec 8)}
  {sb : State} {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop}

theorem spare_split (impl : AesImpl) (sp : BitVec 64) :
    ∃ S' : SepProp, memRegion (sp - BitVec.ofNat 64 80) 80 = blockFrame impl sp ∗ S' := by
  cases impl
  · exact ⟨_, (emp_sepConj _).symm⟩
  · exact ⟨emp, (sepConj_emp _).symm⟩

/-- `block(ctx->Yi, ctx->EKi, key)` in a run. -/
theorem Run.Mem.block (hm : g.Mem Sav k m cbx ls) (h : Hyp cpu g)
    (htgt : tgt = g.fnE) (h0 : r 0#5 = g.c) (h1 : r 1#5 = g.c + 16#64) (h2 : r 2#5 = g.kp)
    (hrun : sb.status = .Running) (hal : g.T &&& 0b1111#64 = 0#64)
    (hCL : (P g.pl g.ex).CodeLoaded m) (hcb : cbx.length = 448)
    (hc : ∀ sf : State, Ret (P g.pl g.ex) r g.T v sf →
      g.Mem Sav k sf.mem (splice cbx 16 (Fips197.encrypt g.key (sl cbx 0 16))) ls →
      Reach cpu (P g.pl g.ex) sf Q) :
    Reach cpu (P g.pl g.ex) (mkS sb tgt r g.T ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  obtain ⟨S', eS⟩ := spare_split g.cfg.impl g.T
  refine call_blockY h.env (impl := g.cfg.impl) h.reqAes (key := g.key) (ks := g.ks) (roK := g.roK)
    (kp := g.kp) (c := g.c) (cb := cbx) h.ks htgt h0 h1 h2 hrun hal hCL hcb h.rc h.hrk h.hbro
    (fun _ => h.rs)
    (F := ((g.T + 104#64) ↦ₛ ls) ∗ ioMid g.io g.ip g.op g.x g.o g.y k ∗ Sav ∗ g.R ∗ S')
    (Satisfies.of_eq hm (by simp only [Run.D, eS]; ac_rfl)) (fun sf hret hpost => ?_)
  exact hc sf hret (Satisfies.of_eq hpost (by simp only [Run.D, eS]; ac_rfl))

/-- `ghash(ctx->Xi, ctx->Htable, in, n)` on the next `n` input bytes. -/
theorem Run.Mem.ghashIn (hm : g.Mem Sav k m cbx ls) (h : Hyp cpu g) (n : Nat) (hn : 16 ≤ n)
    (hn3 : n % 16 = 0) (hk : k + n ≤ g.N)
    (htgt : tgt = g.fnH) (h0 : r 0#5 = g.c + 64#64) (h1 : r 1#5 = g.c + 96#64)
    (h2 : r 2#5 = g.ip + BitVec.ofNat 64 k) (h3 : (r 3#5).toNat = n)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P g.pl g.ex).CodeLoaded m) (hcb : cbx.length = 448)
    (ht : sl cbx 96 (htLen g.cfg.pmull) = htab g.cfg.pmull g.H)
    (hc : ∀ sf : State, Ret (P g.pl g.ex) r sp v sf →
      g.Mem Sav k sf.mem (splice cbx 64 (ghashFrom g.H (sl cbx 64 16) (sl g.x k n))) ls →
      Reach cpu (P g.pl g.ex) sf Q) :
    Reach cpu (P g.pl g.ex) (mkS sb tgt r sp ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  obtain ⟨ro, G, e⟩ := ioMid_ext g.io g.ip g.op g.x g.o g.y k n (by rw [h.ylen]; show k ≤ g.N; omega) hk
  unfold Run.Mem at hm
  rw [e] at hm
  have hrp : UserSpace.Range (g.ip + BitVec.ofNat 64 k) n :=
    Range_add_ofNat (h.ri (by show 0 < g.N; omega)) (o := k) (by show k + n ≤ g.N; omega)
  refine call_ghashE h.env h.reqPmull (H := g.H) n hn hn3 (ro := ro) (p := g.ip + BitVec.ofNat 64 k)
    (W := sl g.x k n) (sl_length _ _ _ hk) (c := g.c) (cb := cbx) htgt h0 h1 h2 h3 hrun hal hCL
    hcb ht h.rc hrp h.hbro (F := ((g.T + 104#64) ↦ₛ ls) ∗ G ∗ bytesIn g.roK g.kp g.ks ∗ Sav ∗ g.R ∗
      memRegion (g.T - BitVec.ofNat 64 80) 80)
    (Satisfies.of_eq hm (by simp only [Run.D]; ac_rfl)) (fun sf hret hpost => ?_)
  refine hc sf hret ?_
  unfold Run.Mem
  rw [e]
  exact Satisfies.of_eq hpost (by simp only [Run.D]; ac_rfl)

/-- `ghash(ctx->Xi, ctx->Htable, ctx->Xn, n)`. -/
theorem Run.Mem.ghashXn (hm : g.Mem Sav k m cbx ls) (h : Hyp cpu g) (n : Nat) (hn : 16 ≤ n)
    (hn2 : n ≤ 48) (hn3 : n % 16 = 0)
    (htgt : tgt = g.fnH) (h0 : r 0#5 = g.c + 64#64) (h1 : r 1#5 = g.c + 96#64)
    (h2 : r 2#5 = g.c + 400#64) (h3 : (r 3#5).toNat = n)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P g.pl g.ex).CodeLoaded m) (hcb : cbx.length = 448)
    (ht : sl cbx 96 (htLen g.cfg.pmull) = htab g.cfg.pmull g.H)
    (hc : ∀ sf : State, Ret (P g.pl g.ex) r sp v sf →
      g.Mem Sav k sf.mem (splice cbx 64 (ghashFrom g.H (sl cbx 64 16) (sl cbx 400 n))) ls →
      Reach cpu (P g.pl g.ex) sf Q) :
    Reach cpu (P g.pl g.ex) (mkS sb tgt r sp ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  refine call_ghash h.env h.reqPmull (H := g.H) n hn hn2 hn3 (c := g.c) (cb := cbx) htgt h0 h1 h2 h3
    hrun hal hCL hcb ht h.rc h.hbro
    (F := ((g.T + 104#64) ↦ₛ ls) ∗ ioMid g.io g.ip g.op g.x g.o g.y k ∗
      bytesIn g.roK g.kp g.ks ∗ Sav ∗ g.R ∗ memRegion (g.T - BitVec.ofNat 64 80) 80)
    (Satisfies.of_eq hm (by simp only [Run.D]; ac_rfl)) (fun sf hret hpost => ?_)
  exact hc sf hret (Satisfies.of_eq hpost (by simp only [Run.D]; ac_rfl))

/-- `gmult(ctx->Xi, ctx->Htable)`. -/
theorem Run.Mem.gmult (hm : g.Mem Sav k m cbx ls) (h : Hyp cpu g)
    (htgt : tgt = g.fnM) (h0 : r 0#5 = g.c + 64#64) (h1 : r 1#5 = g.c + 96#64)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P g.pl g.ex).CodeLoaded m) (hcb : cbx.length = 448)
    (ht : sl cbx 96 (htLen g.cfg.pmull) = htab g.cfg.pmull g.H)
    (hc : ∀ sf : State, Ret (P g.pl g.ex) r sp v sf →
      g.Mem Sav k sf.mem (splice cbx 64
        (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cbx 64 16)) g.H))) ls →
      Reach cpu (P g.pl g.ex) sf Q) :
    Reach cpu (P g.pl g.ex) (mkS sb tgt r sp ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  refine call_gmult h.env h.reqPmull (H := g.H) (c := g.c) (cb := cbx) htgt h0 h1 hrun hal hCL hcb ht
    h.rc h.hbro
    (F := ((g.T + 104#64) ↦ₛ ls) ∗ ioMid g.io g.ip g.op g.x g.o g.y k ∗
      bytesIn g.roK g.kp g.ks ∗ Sav ∗ g.R ∗ memRegion (g.T - BitVec.ofNat 64 80) 80)
    (Satisfies.of_eq hm (by simp only [Run.D]; ac_rfl)) (fun sf hret hpost => ?_)
  exact hc sf hret (Satisfies.of_eq hpost (by simp only [Run.D]; ac_rfl))

theorem trunc32_zext (a : BitVec 32) : (a.zeroExtend 64).truncate 32 = a := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp [BitVec.toNat_setWidth] <;> omega

/-- What a caller knows after `blr` with return address `ra`. -/
theorem after_call {g : Run} {p : Program} {r : BitVec 5 → BitVec 64} {ra sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} {sf : State} (h : Ret p (upd r 30#5 ra) sp v sf) :
    mkS sf ra sf.regs.regs sp sf.pstate sf.mem sf.vregs.regs = sf ∧
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k) ∧
    (g.VK v → g.VK sf.vregs.regs) := by
  refine ⟨?_, fun k h1 h2 => ?_, fun hv => hv.kept h.vkept⟩
  · have e1 : sf.pc = ra := by rw [h.pc]; simp
    have e2 := h.sp
    subst e1 e2
    exact mkS_self sf
  · rw [h.kept k h1 h2, upd_ne]
    intro e; subst e; simp at h2

theorem ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have e : ∀ q : PState, ConditionHolds .LS q = !(ConditionHolds .HI q) := by
    intro q; simp only [ConditionHolds]
  rw [e, hi_cmp]
  by_cases h : y.toNat < x.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem and_f0_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff0#64).toNat = x.toNat / 16 * 16 := by
  have e : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have := x.isLt
  omega

/-- Eight bytes of an aligned block XORed with the key stream. -/
theorem Hyp.xor8 (h : Hyp cpu g) (k a : Nat) (hal : (g.off + k) % 16 = 0) (hk : k + 16 ≤ g.N)
    (ha : a = 0 ∨ a = 8) (vi ve : BitVec 64) (hi : unpack64 vi = sl g.x (k + a) 8)
    (he : unpack64 ve = sl (g.E ((g.off + k) / 16 + 1)) a 8) :
    unpack64 (vi ^^^ ve) = sl g.y (k + a) 8 := by
  have a8 : a ≤ 8 := by omega
  rw [unpack64_xor, hi, he]
  have hk' : k + a + 8 ≤ g.x.length := by show k + a + 8 ≤ g.N; omega
  have := ctr_slice h.kl g.iv g.off g.x (k + a) 8 hk' a (by omega) (by omega)
  rw [show (g.off + (k + a)) / 16 = (g.off + k) / 16 by omega] at this
  exact this.symm

/-- The slice `[a, a + 8)` of `EKi` as a word. -/
theorem Ek_read {m : Memory} {c : BitVec 64} {cbx E : List (BitVec 8)} (h : Readable m c cbx)
    (hl : cbx.length = 448) (hE : sl cbx 16 16 = E) (a : Nat) (ha : a + 8 ≤ 16) :
    unpack64 (m.read64 (c + BitVec.ofNat 64 (16 + a))) = sl E a 8 := by
  rw [unpack64_read64 h (16 + a) (by omega), ← hE, sl_sl _ _ _ _ _ ha]

theorem back16 (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 (k + 16) + 0xfffffffffffffff0#64 = a + BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (a + BitVec.ofNat 64 k),
    show (BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]

theorem back8 (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 (k + 16) + 0xfffffffffffffff8#64 = a + BitVec.ofNat 64 (k + 8) := by
  rw [show k + 16 = k + 8 + 8 by omega, BitVec.ofNat_add (k + 8) 8, ← BitVec.add_assoc,
    BitVec.add_assoc (a + BitVec.ofNat 64 (k + 8)),
    show (BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]

end AesGcm128.D

end
end

section
section
/-! # `CRYPTO_gcm128_decrypt`: the return and the last partial block -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.D

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-! ## Addresses -/

theorem t68 (g : Run) : g.T + 0x68#64 = g.T + 104#64 + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
theorem t6c (g : Run) : g.T + 0x6c#64 = g.T + 104#64 + BitVec.ofNat 64 4 := by
  rw [BitVec.add_assoc]; rfl
theorem t70 (g : Run) : g.T + 0x70#64 = g.T + 104#64 + BitVec.ofNat 64 8 := by
  rw [BitVec.add_assoc]; rfl
theorem t78 (g : Run) : g.T + 0x78#64 = g.T + 104#64 + BitVec.ofNat 64 16 := by
  rw [BitVec.add_assoc]; rfl
theorem t80 (g : Run) : g.T + 0x80#64 = g.T + 104#64 + BitVec.ofNat 64 24 := by
  rw [BitVec.add_assoc]; rfl

namespace Dec

variable (g : Run)

/-- The saved registers in the 144-byte frame. -/
def Sav : SepProp :=
  A.Cells4 g.T 80 (g.r0 29#5) (g.r0 30#5) (g.r0 19#5) (g.r0 20#5) (g.r0 21#5) (g.r0 22#5)
    (g.r0 27#5) (g.r0 28#5) ∗ ((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗ ((g.T + 56#64) ↦₆₄ g.r0 24#5) ∗
    ((g.T + 64#64) ↦₆₄ g.r0 25#5) ∗ ((g.T + 72#64) ↦₆₄ g.r0 26#5) ∗ memRegion (g.T + 96#64) 8

abbrev Mem (k : Nat) (m : Memory) (cbx ls : List (BitVec 8)) : Prop := g.Mem (Sav g) k m cbx ls

def Fin (cpu : Arm64.V2.Cpu) (g : Run) (sf : State) : Prop :=
  Done g.pl (gcmCryptSpec false false 224 gcmRepAll cpu g.pl)
    (g.cfg, g.roK, g.kp, g.ks, g.key, g.iv, g.A, g.ct, g.io, g.x, g.o) g.R g.s0 sf

variable {g}

/-- The message has been processed: restore the registers and return `0` (from `60912`). -/
theorem exit_ok (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m) (cbx ls : List (BitVec 8)) (μ : Nat)
    (hls : ls.length = 40) (hC : g.Ctx cbx (g.off + g.N) μ (g.C ++ g.x))
    (hmres : sl cbx 376 4 = leBytes 4 (BitVec.ofNat 32 μ)) (h1 : μ < 32)
    (h2 : μ % 16 = (g.off + g.N) % 16) (h3 : (g.off + g.N) % 16 = 0 → μ = 0)
    (hm : Mem g g.N m cbx ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 60912) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  have hfinal := h.final cbx g.x μ rfl hC hmres h1 h2 h3
  unfold Mem Run.Mem Sav at hm
  simp only [sepConj_assoc] at hm
  -- ldp x23, x24, [sp, #48]
  have p1 := A.ldp_pair (m := m) (a := g.T + 48#64) (b := g.T + 56#64) (u := g.r0 23#5)
    (w := g.r0 24#5)
    (F := A.Cells4 g.T 80 (g.r0 29#5) (g.r0 30#5) (g.r0 19#5) (g.r0 20#5) (g.r0 21#5) (g.r0 22#5)
      (g.r0 27#5) (g.r0 28#5) ∗ ((g.T + 64#64) ↦₆₄ g.r0 25#5) ∗ ((g.T + 72#64) ↦₆₄ g.r0 26#5) ∗
      memRegion (g.T + 96#64) 8 ∗ (g.c ↦ₛ cbx) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      ioMid g.io g.ip g.op g.x g.o g.y g.N ∗ bytesIn g.roK g.kp g.ks ∗ g.D ∗ g.R)
    (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  refine Reach.mk hrun (f_dB hP hCL 13 60912 _ rfl (by rfl)) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p1.1 p1.2.1, p1.2.2.1, p1.2.2.2, pc4]
  -- mov w0, #0
  refine Reach.mk hrun (f_dB hP hCL 14 _ _ rfl (by rfl)) ?_
  rw [ex_movz32 _ (by decide), pc4]
  -- ldp x25, x26, [sp, #64]
  have p2 := A.ldp_pair (m := m) (a := g.T + 64#64) (b := g.T + 72#64) (u := g.r0 25#5)
    (w := g.r0 26#5)
    (F := A.Cells4 g.T 80 (g.r0 29#5) (g.r0 30#5) (g.r0 19#5) (g.r0 20#5) (g.r0 21#5) (g.r0 22#5)
      (g.r0 27#5) (g.r0 28#5) ∗ ((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗ ((g.T + 56#64) ↦₆₄ g.r0 24#5) ∗
      memRegion (g.T + 96#64) 8 ∗ (g.c ↦ₛ cbx) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      ioMid g.io g.ip g.op g.x g.o g.y g.N ∗ bytesIn g.roK g.kp g.ks ∗ g.D ∗ g.R)
    (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  refine Reach.mk hrun (f_dB hP hCL 15 _ _ rfl (by rfl)) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p2.1 p2.2.1, p2.2.2.1, p2.2.2.2, pc4]
  have hep : I_dB.drop 16 = A.epiI (BitVec.ofNat 64 80) 27#5 28#5 0x90#64
      [1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5] := by rfl
  refine A.refuse_epilogue hrun (r0 := g.r0)
    (G := ((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗ ((g.T + 56#64) ↦₆₄ g.r0 24#5) ∗
      ((g.T + 64#64) ↦₆₄ g.r0 25#5) ∗ ((g.T + 72#64) ↦₆₄ g.r0 26#5) ∗
      memRegion (g.T + 96#64) 8 ∗ (g.c ↦ₛ cbx) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      ioMid g.io g.ip g.op g.x g.o g.y g.N ∗ bytesIn g.roK g.kp g.ks ∗ g.D ∗ g.R)
    60924 80 0x90#64 27#5 28#5 [1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5]
    (by decide) (by decide) (by decide)
    (fun i off ins hi ho => by
      rw [← hep, List.getElem?_drop] at hi
      exact f_dB hP hCL (16 + i) off ins hi (by omega))
    hTal (Satisfies.of_eq hm (by ac_rfl)) (fun r' h0' hsav hrest => ?_) (by decide)
  have esp : g.T + 0x90#64 = g.s0.sp := by
    show g.s0.sp - BitVec.ofNat 64 g.F + 0x90#64 = g.s0.sp
    rw [hF]; exact BitVec.sub_add_cancel _ _
  rw [esp]
  refine Reach.done (done_of_mkS hrun rfl rfl ?_ hv ?_)
  · intro k k1 k2
    by_cases hk : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 29#5 ∨ k = 27#5 ∨ k = 28#5
    · exact hsav k hk
    · have n29 : k ≠ 29#5 := fun e => hk (by tauto)
      have lt : k.toNat < 29 := by
        have : k.toNat ≠ 29 := fun e => n29 (BitVec.eq_of_toNat_eq e)
        omega
      rw [hrest k k1 lt (fun hh => hk (by tauto))]
      have : k = 23#5 ∨ k = 24#5 ∨ k = 25#5 ∨ k = 26#5 := by
        have e : ∀ j : Nat, j < 32 → k.toNat = j → k = BitVec.ofNat 5 j := by
          intro j _ hj; rw [← hj]; simp
        have : k.toNat = 23 ∨ k.toNat = 24 ∨ k.toNat = 25 ∨ k.toNat = 26 := by
          have n : ∀ j : BitVec 5, k ≠ j → k.toNat ≠ j.toNat :=
            fun j hj e => hj (BitVec.eq_of_toNat_eq e)
          have a := n 19#5 (fun e => hk (by tauto))
          have b := n 20#5 (fun e => hk (by tauto))
          have c := n 21#5 (fun e => hk (by tauto))
          have d := n 22#5 (fun e => hk (by tauto))
          have e' := n 27#5 (fun e => hk (by tauto))
          have f := n 28#5 (fun e => hk (by tauto))
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at a b c d e' f
          omega
        rcases this with q | q | q | q
        · exact Or.inl (e 23 (by omega) q)
        · exact Or.inr (Or.inl (e 24 (by omega) q))
        · exact Or.inr (Or.inr (Or.inl (e 25 (by omega) q)))
        · exact Or.inr (Or.inr (Or.inr (e 26 (by omega) q)))
      rcases this with q | q | q | q <;> subst q <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  simp only [gcmCryptSpec, Bool.false_eq_true, if_false, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨?_, ?_⟩
  · simp [State.readReg32, Reg.x0, h0', upd_apply]
  have hback : A.Cells4 g.T 80 (g.r0 29#5) (g.r0 30#5) (g.r0 19#5) (g.r0 20#5) (g.r0 21#5)
      (g.r0 22#5) (g.r0 27#5) (g.r0 28#5) ∗ ((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗
      ((g.T + 56#64) ↦₆₄ g.r0 24#5) ∗ ((g.T + 64#64) ↦₆₄ g.r0 25#5) ∗
      ((g.T + 72#64) ↦₆₄ g.r0 26#5) ∗ memRegion (g.T + 96#64) 8 ∗ ((g.T + 104#64) ↦ₛ ls) ⊢
      memRegion g.T 144 := by
    have a1 := A.uncarve_pair (g.T + 48#64) (g.r0 23#5) (g.r0 24#5) 0 0 16 rfl (by omega)
    have a2 := A.uncarve_pair (g.T + 48#64) (g.r0 25#5) (g.r0 26#5) 16 0 32 rfl (by omega)
    simp only [A.memRegion_zero, emp_sepConj, sepConj_emp,
      show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from fun a => BitVec.add_zero a,
      Nat.zero_add, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceAdd] at a1 a2
    have q1 : ((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗ ((g.T + 56#64) ↦₆₄ g.r0 24#5) ∗
        ((g.T + 64#64) ↦₆₄ g.r0 25#5) ∗ ((g.T + 72#64) ↦₆₄ g.r0 26#5) ⊢
        memRegion (g.T + 48#64) 32 := by
      refine Entails.trans (Entails.of_eq (Q := ((g.T + 64#64) ↦₆₄ g.r0 25#5) ∗
        ((g.T + 72#64) ↦₆₄ g.r0 26#5) ∗ (((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗
        ((g.T + 56#64) ↦₆₄ g.r0 24#5))) (by ac_rfl)) ?_
      exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) a1)) a2
    have q2 : memRegion (g.T + 96#64) 8 ∗ ((g.T + 104#64) ↦ₛ ls) ⊢ memRegion (g.T + 96#64) 48 := by
      have b := bytes_entails_memRegion (g.T + 104#64) ls
      rw [hls] at b
      refine Entails.trans (sepConj_mono (Entails.refl _) b) ?_
      exact memRegion_merge (g.T + 96#64) (g.T + 104#64) 8 40 (by rw [BitVec.add_assoc]; rfl)
        (by omega) (by omega)
    have u := A.unframe4 g.T (g.r0 29#5) (g.r0 30#5) (g.r0 19#5) (g.r0 20#5) (g.r0 21#5)
      (g.r0 22#5) (g.r0 27#5) (g.r0 28#5) 80 144 (by omega) (by omega) (by omega)
    unfold A.Rest4 at u
    refine Entails.trans (Entails.of_eq (Q := A.Cells4 g.T 80 (g.r0 29#5) (g.r0 30#5) (g.r0 19#5)
      (g.r0 20#5) (g.r0 21#5) (g.r0 22#5) (g.r0 27#5) (g.r0 28#5) ∗
      ((((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗ ((g.T + 56#64) ↦₆₄ g.r0 24#5) ∗
        ((g.T + 64#64) ↦₆₄ g.r0 25#5) ∗ ((g.T + 72#64) ↦₆₄ g.r0 26#5)) ∗
      (memRegion (g.T + 96#64) 8 ∗ ((g.T + 104#64) ↦ₛ ls)))) (by simp only [sepConj_assoc])) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono q1 q2)) u
  have hm2 := Satisfies.of_eq hm (Q := (A.Cells4 g.T 80 (g.r0 29#5) (g.r0 30#5) (g.r0 19#5)
      (g.r0 20#5) (g.r0 21#5) (g.r0 22#5) (g.r0 27#5) (g.r0 28#5) ∗
      ((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗ ((g.T + 56#64) ↦₆₄ g.r0 24#5) ∗
      ((g.T + 64#64) ↦₆₄ g.r0 25#5) ∗ ((g.T + 72#64) ↦₆₄ g.r0 26#5) ∗
      memRegion (g.T + 96#64) 8 ∗ ((g.T + 104#64) ↦ₛ ls)) ∗
      (ioMid g.io g.ip g.op g.x g.o g.y g.N ∗ (g.c ↦ₛ cbx) ∗ bytesIn g.roK g.kp g.ks ∗ g.D ∗ g.R))
    (by simp only [sepConj_assoc]; ac_rfl)
  have hm3 := sat_sep_mono hm2 hback
  have hm4 := ioMid_end (Satisfies.of_eq hm3 (Q := ioMid g.io g.ip g.op g.x g.o g.y g.N ∗
    ((memRegion (g.T - BitVec.ofNat 64 80) 80 ∗ memRegion g.T 144) ∗ (g.c ↦ₛ cbx) ∗
      bytesIn g.roK g.kp g.ks ∗ roData g.pl ∗ g.R)) (by simp only [Run.D]; ac_rfl))
    h.ylen h.olen
  have eT : g.T - BitVec.ofNat 64 80 = g.s0.sp - BitVec.ofNat 64 224 := by
    show g.s0.sp - BitVec.ofNat 64 g.F - BitVec.ofNat 64 80 = _
    rw [hF, BitVec.sub_sub]; rfl
  have fr : memRegion (g.T - BitVec.ofNat 64 80) 80 ∗ memRegion g.T 144 ⊢ stackFrame g.s0 224 := by
    have := memRegion_merge (g.T - BitVec.ofNat 64 80) g.T 80 144 (by rw [BitVec.sub_add_cancel])
      (by decide) (by decide)
    unfold stackFrame
    rw [← eT]; exact this
  have hm5 := sat_sep_mono (Satisfies.of_eq hm4 (Q := (memRegion (g.T - BitVec.ofNat 64 80) 80 ∗
    memRegion g.T 144) ∗ (ioPost g.io g.ip g.op g.x g.y ∗ (g.c ↦ₛ cbx) ∗
      bytesIn g.roK g.kp g.ks ∗ roData g.pl ∗ g.R)) (by ac_rfl)) fr
  have pre : m ⊨ gcmCtxV gcmRepAll g.cfg g.pl g.c g.kp g.key g.iv g.A (g.C ++ g.x) ∗
      (bytesIn g.roK g.kp g.ks ∗ ioPost g.io g.ip g.op g.x g.y ∗ stackFrame g.s0 224 ∗
        roData g.pl ∗ g.R) := by
    unfold gcmCtxV
    rw [sepExists_sepConj, sat_sepExists]
    refine ⟨cbx, ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨⟨hC.len, hfinal.1, hfinal.2⟩, Satisfies.of_eq hm5 (by ac_rfl)⟩
  change m ⊨ gcmCtxV gcmRepAll g.cfg g.pl g.c g.kp g.key g.iv g.A (g.C ++ g.x) ∗
    bytesIn g.roK g.kp g.ks ∗ ioPost g.io g.ip g.op g.x g.y ∗ stackFrame g.s0 224 ∗ roData g.pl ∗ g.R
  exact pre

/-- Store `mres` from the local at offset 104, then return (from `61420`). -/
theorem at_dec (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (cbx ls : List (BitVec 8)) (μ : Nat)
    (hls : ls.length = 40) (hC : g.Ctx cbx (g.off + g.N) μ (g.C ++ g.x))
    (hμ : sl ls 0 4 = leBytes 4 (BitVec.ofNat 32 μ)) (h1 : μ < 32)
    (h2 : μ % 16 = (g.off + g.N) % 16) (h3 : (g.off + g.N) % 16 = 0 → μ = 0)
    (hm : Mem g g.N m cbx ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61420) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  have rl := Run.Mem.rdL hm
  have c1 := canRead_slice rl 0 4 (by omega)
  have v1 := read32_val rl 0 (by omega) _ hμ
  refine Reach.mk hrun (f_dD hP hCL 31 61420 _ rfl (by rfl)) ?_
  rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t68]; exact c1), t68, v1, pc4]
  have w := Run.Mem.c32 hm 376 (by rw [hC.len]; omega) (BitVec.ofNat 32 μ)
  refine Reach.mkC hrun hCL (f_dD hP hCL 32 _ _ rfl (by rfl)) ?_
  rw [ex_strw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
    exact w.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27, trunc32_zext]
  intro hCL1; simp only [mkS_mem] at hCL1
  change Reach _ _ (mkS _ _ _ _ _ (m.write32 (g.c + BitVec.ofNat 64 376) _) _) _
  have hm1 := w.2
  generalize m.write32 (g.c + BitVec.ofNat 64 376) (BitVec.ofNat 32 μ) = m1 at hm1 hCL1 ⊢
  refine Reach.mk hrun (f_dD hP hCL1 33 _ _ rfl (by rfl)) ?_
  rw [ex_b, A.br_to _ _ _ 60912 (by rfl)]
  have lw : (leBytes 4 (BitVec.ofNat 32 μ)).length = 4 := leBytes_length _ _
  refine exit_ok h hF sb _ ps m1 v hrun hv hCL1 _ ls μ hls (hC.mres _ lw) ?_ h1 h2 h3 hm1
  rw [sl_splice_same _ _ _ _ (by rw [hC.len, lw]; omega) (by omega)]

/-- Store `mres` from `w3`, then return (from `61432`). -/
theorem at_df8 (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (cbx ls : List (BitVec 8)) (μ : Nat)
    (hls : ls.length = 40) (hC : g.Ctx cbx (g.off + g.N) μ (g.C ++ g.x))
    (h3r : (r 3#5).truncate 32 = BitVec.ofNat 32 μ) (h1 : μ < 32)
    (h2 : μ % 16 = (g.off + g.N) % 16) (h3 : (g.off + g.N) % 16 = 0 → μ = 0)
    (hm : Mem g g.N m cbx ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61432) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have w := Run.Mem.c32 hm 376 (by rw [hC.len]; omega) (BitVec.ofNat 32 μ)
  have e : r 27#5 + 0x178#64 = g.c + BitVec.ofNat 64 376 := by rw [hr.x27]
  refine Reach.mkC hrun hCL (f_dD hP hCL 34 61432 _ rfl (by rfl)) ?_
  rw [ex_strw _ _ (by decide) (by decide) _ (by rw [e]; exact w.1), e, h3r, pc4]
  intro hCL1; simp only [mkS_mem] at hCL1
  have hm1 := w.2
  generalize m.write32 (g.c + BitVec.ofNat 64 376) (BitVec.ofNat 32 μ) = m1 at hm1 hCL1 ⊢
  refine Reach.mk hrun (f_dD hP hCL1 35 _ _ rfl (by rfl)) ?_
  rw [ex_b, A.br_to _ _ _ 60912 (by rfl)]
  have lw : (leBytes 4 (BitVec.ofNat 32 μ)).length = 4 := leBytes_length _ _
  refine exit_ok h hF sb _ ps m1 v hrun hv hCL1 _ ls μ hls (hC.mres _ lw) ?_ h1 h2 h3 hm1
  rw [sl_splice_same _ _ _ _ (by rw [hC.len, lw]; omega) (by omega)]

/-- The byte loop of the last partial block (from `61360`). -/
theorem tail_loop (h : Hyp cpu g) (hF : g.F = 144) (k rem μ : Nat) (hk : k + rem = g.N)
    (hrem : 1 ≤ rem) (hrem2 : rem < 16) (hal : (g.off + k) % 16 = 0) (hμ : μ = 0 ∨ μ = 16)
    (ls : List (BitVec 8)) (hls : ls.length = 40)
    (hμl : sl ls 0 4 = leBytes 4 (BitVec.ofNat 32 μ)) :
    ∀ (n i : Nat), i + n = rem → 1 ≤ n → ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (cbx : List (BitVec 8)),
      sb.status = .Running → g.Regs r → g.VK v → (P g.pl g.ex).CodeLoaded m →
      r 1#5 = BitVec.ofNat 64 (rem - 1) → r 2#5 = BitVec.ofNat 64 i →
      r 7#5 = g.ip + BitVec.ofNat 64 k → r 19#5 = g.c + 16#64 →
      r 26#5 = g.op + BitVec.ofNat 64 k → r 23#5 = BitVec.ofNat 64 rem →
      g.Ctx cbx (g.off + g.N) (μ + i) (g.C ++ g.x.take (k + i)) →
      sl cbx 16 16 = g.E ((g.off + k) / 16 + 1) →
      Mem g (k + i) m cbx ls →
      Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61360) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  intro n
  induction n with
  | zero => intro i _ h1; omega
  | succ n ih =>
    intro i hin _ sb r ps m v cbx hrun hr hv hCL h1 h2 h7 h19 h26 h23 hC hEK hm
    have hP := placeable h.env
    have hTal := h.Tal
    have hi : i < rem := by omega
    have hki : k + i < g.N := by omega
    have rl := Run.Mem.rdL hm
    have v0 := read32_val rl 0 (by omega) _ hμl
    refine Reach.mk hrun (f_dD hP hCL 16 61360 _ rfl (by rfl)) ?_
    rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t68]; exact canRead_slice rl 0 4 (by omega)),
      t68, v0, pc4]
    refine Reach.mk hrun (f_dD hP hCL 17 _ _ rfl (by rfl)) ?_
    rw [ex_add32_shift _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h2, trunc32_zext]
    have eμ : (BitVec.ofNat 32 μ + (BitVec.ofNat 64 i).truncate 32).zeroExtend 64 =
        BitVec.ofNat 64 (μ + i) := by
      apply BitVec.eq_of_toNat_eq
      have : μ < 17 := by omega
      simp [BitVec.toNat_add, BitVec.toNat_setWidth]
      omega
    rw [eμ]
    -- the input byte
    have rin := Run.Mem.rdIn hm h (by omega) (k + i) 1 (Nat.le_refl _) (by omega)
    have lin : (sl g.x (k + i) 1).length = 1 := sl_length _ _ _ (show k + i + 1 ≤ g.N by omega)
    have ea : g.ip + BitVec.ofNat 64 k + BitVec.ofNat 64 i =
        g.ip + BitVec.ofNat 64 (k + i) + BitVec.ofNat 64 0 := by
      rw [add_add_ofNat]; exact (BitVec.add_zero _).symm
    have vin : m.read8 (g.ip + BitVec.ofNat 64 (k + i) + BitVec.ofNat 64 0) = g.x[k + i] := by
      rw [read8_of rin 0 (by omega)]
      simp [sl]
    refine Reach.mk hrun (f_dD hP hCL 18 _ _ rfl (by rfl)) ?_
    rw [ex_ldrb_reg _ _ _ (by decide) (by decide) (by decide) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7, h2]
      rw [ea]; exact canRead_slice rin 0 1 (by omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7, h2]
    rw [ea, vin]
    refine Reach.mk hrun (f_dD hP hCL 19 _ _ rfl (by rfl)) ?_
    rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
    -- strb into Xn
    have w1 := Run.Mem.c8 hm (400 + (μ + i)) (by rw [hC.len]; omega) g.x[k + i]
    have e1 : g.c + BitVec.ofNat 64 (μ + i) + 0x190#64 = g.c + BitVec.ofNat 64 (400 + (μ + i)) := by
      rw [show (0x190#64 : BitVec 64) = BitVec.ofNat 64 400 from rfl, add_add_ofNat,
        Nat.add_comm]
    refine Reach.mkC hrun hCL (f_dD hP hCL 20 _ _ rfl (by rfl)) ?_
    rw [ex_strb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [e1]; exact w1.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc_zext8]
    rw [e1]
    intro hCL1; simp only [mkS_mem] at hCL1
    have hm1 := w1.2
    generalize m.write8 (g.c + BitVec.ofNat 64 (400 + (μ + i))) g.x[k + i] = m1 at hm1 hCL1 ⊢
    have hC1 := hC.xn (by omega) g.x[k + i]
    have hEK1 : sl (cbx.set (400 + (μ + i)) g.x[k + i]) 16 16 = g.E ((g.off + k) / 16 + 1) := by
      rw [← hEK]
      unfold sl
      rw [List.drop_set, if_neg (by omega), List.take_set_of_le (by omega)]
    generalize cbx.set (400 + (μ + i)) g.x[k + i] = cbx1 at hm1 hC1 hEK1
    -- ldrb w3 from EKi
    have rc := Run.Mem.rdC hm1
    have ek : g.c + 16#64 + BitVec.ofNat 64 i = g.c + BitVec.ofNat 64 (16 + i) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
    have lE : (g.E ((g.off + k) / 16 + 1)).length = 16 := E_length h.kl _
    have vek : m1.read8 (g.c + BitVec.ofNat 64 (16 + i)) =
        (g.E ((g.off + k) / 16 + 1))[i]'(by omega) := by
      rw [read8_of rc (16 + i) (by rw [hC1.len]; omega)]
      have := congrArg (fun l : List (BitVec 8) => l[i]?) hEK1
      simp only [sl, List.getElem?_take, if_pos (show i < 16 by omega), List.getElem?_drop] at this
      rw [List.getElem?_eq_getElem (by rw [hC1.len]; omega),
        List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    refine Reach.mk hrun (f_dD hP hCL1 21 _ _ rfl (by rfl)) ?_
    rw [ex_ldrb_reg _ _ _ (by decide) (by decide) (by decide) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h2]
      rw [ek]; exact canRead_slice rc (16 + i) 1 (by rw [hC1.len]; omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h2]
    rw [ek, vek]
    refine Reach.mk hrun (f_dD hP hCL1 22 _ _ rfl (by rfl)) ?_
    rw [A.ex_eor32 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have eb : ((((g.x[k + i]).zeroExtend 64).truncate 32 ^^^
        (((g.E ((g.off + k) / 16 + 1))[i]'(by omega)).zeroExtend 64).truncate 32).zeroExtend
          64).truncate 8 = g.x[k + i] ^^^ (g.E ((g.off + k) / 16 + 1))[i]'(by omega) := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [hj, show j < 32 by omega, show j < 64 by omega]
    have ey : [g.x[k + i] ^^^ (g.E ((g.off + k) / 16 + 1))[i]'(by omega)] =
        sl g.y (k + i) 1 := by
      have lt : k + i < g.y.length := by rw [h.ylen]; exact hki
      have e2 : sl g.y (k + i) 1 = [g.y[k + i]] := by
        unfold sl
        rw [List.drop_eq_getElem_cons lt]; rfl
      rw [e2, ctr_getElem h.kl _ _ _ _ hki]
      unfold ksb
      have a : (g.off + (k + i)) / 16 = (g.off + k) / 16 := by omega
      have b : (g.off + (k + i)) % 16 = i := by omega
      rw [a, b, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        show i < (g.E ((g.off + k) / 16 + 1)).length; omega)]
      rfl
    have w2 := Run.Mem.out8 hm1 h hki _ ey
    have eo : g.op + BitVec.ofNat 64 k + BitVec.ofNat 64 i = g.op + BitVec.ofNat 64 (k + i) :=
      add_add_ofNat _ _ _
    refine Reach.mkC hrun hCL1 (f_dD hP hCL1 23 _ _ rfl (by rfl)) ?_
    rw [ex_strb_reg _ _ _ (by decide) (by decide) (by decide) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26, h2]
      rw [eo]; exact w2.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26, h2]
    rw [eo, eb]
    intro hCL2; simp only [mkS_mem] at hCL2
    have hm2 := w2.2
    generalize m1.write8 (g.op + BitVec.ofNat 64 (k + i))
      (g.x[k + i] ^^^ (g.E ((g.off + k) / 16 + 1))[i]'(by omega)) = m2 at hm2 hCL2 ⊢
    refine Reach.mk hrun (f_dD hP hCL2 24 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h2]
    rw [show BitVec.ofNat 64 i + (0x001#12).zeroExtend 64 = BitVec.ofNat 64 (i + 1) from
      by rw [BitVec.ofNat_add]; rfl]
    refine Reach.mk hrun (f_dD hP hCL2 25 _ _ rfl (by rfl)) ?_
    rw [A.ex_cmp_shift _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    refine Reach.mk hrun (f_dD hP hCL2 26 _ _ rfl (by rfl)) ?_
    rw [ex_bcond, ne_cmp]
    have hN64 : g.N < 2 ^ 64 := by have := h.lim; omega
    have ecmp : decide (BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 rem) = decide (i + 1 ≠ rem) := by
      apply decide_eq_decide.mpr
      rw [Ne, Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ecmp]
    have hT : g.C ++ g.x.take (k + i) ++ [g.x[k + i]] = g.C ++ g.x.take (k + (i + 1)) := by
      rw [List.append_assoc, List.take_append_getElem, Nat.add_assoc]
    rw [hT, Nat.add_assoc] at hC1
    by_cases hlast : i + 1 = rem
    · rw [if_neg (by simp [hlast]), pc4]
      have rl2 := Run.Mem.rdL hm2
      refine Reach.mk hrun (f_dD hP hCL2 27 _ _ rfl (by rfl)) ?_
      rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t68]; exact canRead_slice rl2 0 4 (by omega)),
        t68, read32_val rl2 0 (by omega) _ hμl, pc4]
      refine Reach.mk hrun (f_dD hP hCL2 28 _ _ rfl (by rfl)) ?_
      rw [A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
      refine Reach.mk hrun (f_dD hP hCL2 29 _ _ rfl (by rfl)) ?_
      rw [ex_add32_shift _ _ _ (by decide) (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext, h1]
      have es : BitVec.ofNat 32 μ + (0x001#12).zeroExtend 32 +
          (BitVec.ofNat 64 (rem - 1)).truncate 32 = BitVec.ofNat 32 (μ + rem) := by
        apply BitVec.eq_of_toNat_eq
        have : μ < 17 := by omega
        simp [BitVec.toNat_add, BitVec.toNat_setWidth]
        omega
      rw [es]
      have w3 := Run.Mem.l32 hm2 0 (by omega) (BitVec.ofNat 32 (μ + rem))
      refine Reach.mkC hrun hCL2 (f_dD hP hCL2 30 _ _ rfl (by rfl)) ?_
      rw [ex_strw_sp _ (by decide) _ hTal (by rw [t68]; exact w3.1), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
      rw [t68]
      intro hCL3; simp only [mkS_mem] at hCL3
      have hm3 := w3.2
      generalize m2.write32 (g.T + 104#64 + BitVec.ofNat 64 0) (BitVec.ofNat 32 (μ + rem)) = m3
        at hm3 hCL3 ⊢
      have e1' : k + i + 1 = g.N := by omega
      rw [e1'] at hm3
      have e2' : μ + (i + 1) = μ + rem := by omega
      have e3' : g.x.take (k + (i + 1)) = g.x :=
        List.take_of_length_le (show g.N ≤ k + (i + 1) by omega)
      rw [e2', e3'] at hC1
      have lw : (leBytes 4 (BitVec.ofNat 32 (μ + rem))).length = 4 := leBytes_length _ _
      refine at_dec h hF sb _ _ m3 v hrun ?_ hv hCL3 cbx1 _ (μ + rem)
        (by rw [splice_length _ _ _ (by omega), hls]) hC1 ?_ (by omega) (by omega) (by omega) hm3
      · refine (((((((hr.upd _ _ ?_).upd _ _ ?_).upd _ _ ?_).upd _ _ ?_).upd _ _ ?_).upd _ _ ?_).upd
          _ _ ?_ |>.upd _ _ ?_ |>.upd _ _ ?_ |>.upd _ _ ?_) <;> decide
      · rw [sl_splice_same _ _ _ _ (by rw [hls, lw]; omega) (by omega)]
    · rw [if_pos (by simp [hlast]), A.br_to _ _ _ 61360 (by rfl)]
      refine ih (i + 1) (by omega) (by omega) sb _ _ m2 v cbx1 hrun ?_ hv hCL2 ?_ ?_ ?_ ?_ ?_ ?_
        hC1 hEK1 (by rw [← Nat.add_assoc]; exact hm2)
      · refine ((((((hr.upd _ _ ?_).upd _ _ ?_).upd _ _ ?_).upd _ _ ?_).upd _ _ ?_).upd _ _ ?_).upd
          _ _ ?_ <;> decide
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h1, h7,
        h19, h26, h23]

/-- From `61304`: fewer than 16 bytes remain, the position is block aligned. -/
theorem at_tail (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (cbx ls : List (BitVec 8)) (k rem μ : Nat) (hk : k + rem = g.N) (hrem : rem < 16)
    (hal : (g.off + k) % 16 = 0) (hμ : μ = 0 ∨ (μ = 16 ∧ 1 ≤ rem))
    (hls : ls.length = 40) (hμl : sl ls 0 4 = leBytes 4 (BitVec.ofNat 32 μ))
    (hctr : sl ls 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + k + 15) / 16)))
    (h7 : r 7#5 = g.ip + BitVec.ofNat 64 k) (h26 : r 26#5 = g.op + BitVec.ofNat 64 k)
    (h23 : r 23#5 = BitVec.ofNat 64 rem)
    (hC : g.Ctx cbx (g.off + k) μ (g.C ++ g.x.take k)) (hm : Mem g k m cbx ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61304) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  -- str x7, [sp, #112]
  have w1 := Run.Mem.l64 hm 8 (by omega) (g.ip + BitVec.ofNat 64 k)
  refine Reach.mkC hrun hCL (f_dD hP hCL 2 61304 _ rfl (by rfl)) ?_
  rw [ex_str64_sp _ (by decide) _ hTal (by rw [t70]; exact w1.1), t70, h7, pc4]
  intro hCL1; simp only [mkS_mem] at hCL1
  have hm1 := w1.2
  generalize m.write64 (g.T + 104#64 + BitVec.ofNat 64 8) (g.ip + BitVec.ofNat 64 k) = m1
    at hm1 hCL1 ⊢
  have lu : (unpack64 (g.ip + BitVec.ofNat 64 k)).length = 8 := unpack64_length _
  have hls1 : (splice ls 8 (unpack64 (g.ip + BitVec.ofNat 64 k))).length = 40 := by
    rw [splice_length _ _ _ (by omega), hls]
  have s0 : sl (splice ls 8 (unpack64 (g.ip + BitVec.ofNat 64 k))) 0 4 =
      leBytes 4 (BitVec.ofNat 32 μ) := by
    rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact hμl
  have s4 : sl (splice ls 8 (unpack64 (g.ip + BitVec.ofNat 64 k))) 4 4 =
      leBytes 4 (ctrW g.J (1 + (g.off + k + 15) / 16)) := by
    rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact hctr
  have s8 : sl (splice ls 8 (unpack64 (g.ip + BitVec.ofNat 64 k))) 8 8 =
      unpack64 (g.ip + BitVec.ofNat 64 k) := by
    rw [sl_splice_same _ _ _ _ (by omega) (by omega)]
  generalize splice ls 8 (unpack64 (g.ip + BitVec.ofNat 64 k)) = ls1 at hm1 hls1 s0 s4 s8
  refine Reach.mk hrun (f_dD hP hCL1 3 _ _ rfl (by rfl)) ?_
  rw [ex_cbz _ (by decide), h23]
  have hN64 : g.N < 2 ^ 64 := by have := h.lim; omega
  by_cases h0 : rem = 0
  · subst h0
    rw [if_pos rfl, A.br_to _ _ _ 61420 (by rfl)]
    have kN : k = g.N := by omega
    have μ0 : μ = 0 := by rcases hμ with e | ⟨_, e⟩ <;> omega
    subst μ0
    have tk : g.x.take k = g.x := List.take_of_length_le (show g.N ≤ k by omega)
    rw [tk, kN] at hC
    rw [kN] at hm1 hal
    exact at_dec h hF sb r ps m1 v hrun hr hv hCL1 cbx ls1 0 hls1 hC s0 (by omega) (by omega)
      (fun _ => rfl) hm1
  have e0 : BitVec.ofNat 64 rem ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact h0 this
  rw [if_neg e0, pc4]
  refine Reach.mk hrun (f_dD hP hCL1 4 _ _ rfl (by rfl)) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [show g.c + (0x010#12).zeroExtend 64 = g.c + 16#64 from rfl]
  refine Reach.mk hrun (f_dD hP hCL1 5 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x21]
  refine Reach.mk hrun (f_dD hP hCL1 6 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Reach.mk hrun (f_dD hP hCL1 7 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  refine Reach.mk hrun (f_dD hP hCL1 8 _ _ rfl (by rfl)) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x20]
  refine Run.Mem.block hm1 h rfl ?_ ?_ ?_ hrun hTal hCL1 hC.len (fun sf hret hpost => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  obtain ⟨es, kept, vk⟩ := after_call (g := g) hret
  refine Reach.congr es ?_
  have hCL2 := hret.code
  have hrun2 := hret.running
  have hv2 := vk hv
  generalize sf.mem = m2 at hpost hCL2 ⊢
  generalize sf.vregs.regs = v2 at hv2 ⊢
  generalize sf.pstate = ps2
  have k19 : sf.regs.regs 19#5 = g.c + 16#64 := by
    rw [kept _ (by decide) (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 rem := by
    rw [kept _ (by decide) (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
  have k26 : sf.regs.regs 26#5 = g.op + BitVec.ofNat 64 k := by
    rw [kept _ (by decide) (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
  have hr2 : g.Regs sf.regs.regs := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide)] <;>
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27, hr.x20,
        hr.x21]
  generalize sf.regs.regs = r2 at k19 k23 k26 hr2 ⊢
  have eE : Fips197.encrypt g.key (sl cbx 0 16) = g.E (1 + (g.off + k + 15) / 16) := by
    rw [hC.yi]
  rw [eE] at hpost
  have hm2 : Mem g k m2 (splice cbx 16 (g.E (1 + (g.off + k + 15) / 16))) ls1 := hpost
  have lE : (g.E (1 + (g.off + k + 15) / 16)).length = 16 := E_length h.kl _
  have rl := Run.Mem.rdL hm2
  refine Reach.mk hrun2 (f_dD hP hCL2 9 _ _ rfl (by rfl)) ?_
  rw [ex_ldr64_sp _ (by decide) _ hTal (by rw [t70]; exact canRead_slice rl 8 8 (by omega)), t70,
    read64_val rl 8 (by omega) _ s8, pc4]
  refine Reach.mk hrun2 (f_dD hP hCL2 10 _ _ rfl (by rfl)) ?_
  rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k23]
  have es1 : BitVec.ofNat 64 rem - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 (rem - 1) := by
    rw [show ((0x001#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_sub_ofNat_of_le rem 1 (by omega) (by omega)]
  rw [es1]
  refine Reach.mk hrun2 (f_dD hP hCL2 11 _ _ rfl (by rfl)) ?_
  rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t6c]; exact canRead_slice rl 4 4 (by omega)), t6c,
    read32_val rl 4 (by omega) _ s4, pc4]
  refine Reach.mk hrun2 (f_dD hP hCL2 12 _ _ rfl (by rfl)) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hrun2 (f_dD hP hCL2 13 _ _ rfl (by rfl)) ?_
  rw [A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
  refine Reach.mk hrun2 (f_dD hP hCL2 14 _ _ rfl (by rfl)) ?_
  rw [ex_rev_w _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
  have ec : ctrW g.J (1 + (g.off + k + 15) / 16) + (0x001#12).zeroExtend 32 =
      ctrW g.J (1 + (g.off + k + 15) / 16 + 1) := (ctrW_succ _ _).symm
  rw [ec]
  have w2 := Run.Mem.c32 hm2 12 (by rw [splice_length _ _ _ (by rw [lE, hC.len]; omega), hC.len]; omega)
    (brev32 (ctrW g.J (1 + (g.off + k + 15) / 16 + 1)))
  have e12 : r2 27#5 + 0xc#64 = g.c + BitVec.ofNat 64 12 := by rw [hr2.x27]
  refine Reach.mkC hrun2 hCL2 (f_dD hP hCL2 15 _ _ rfl (by rfl)) ?_
  rw [ex_strw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false]
    rw [e12]; exact w2.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [e12, show ((rev32_64 ((ctrW g.J (1 + (g.off + k + 15) / 16 + 1)).zeroExtend 64)).truncate
    32) = brev32 (ctrW g.J (1 + (g.off + k + 15) / 16 + 1)) from rfl, trunc32_zext]
  intro hCL3; simp only [mkS_mem] at hCL3
  have hm3 := w2.2
  generalize m2.write32 (g.c + BitVec.ofNat 64 12)
    (brev32 (ctrW g.J (1 + (g.off + k + 15) / 16 + 1))) = m3 at hm3 hCL3 ⊢
  have hb := hC.block h (g.off + g.N) (by omega)
  have hm3' : Mem g (k + 0) m3 (g.blk cbx (g.off + k)) ls1 := by
    rw [Nat.add_zero]; exact hm3
  refine tail_loop h hF k rem μ hk (by omega) hrem hal (by omega) ls1 hls1 s0 rem 0 (by omega)
    (by omega) sf _ _ m3 v2 _ hrun2 ?_ hv2 hCL3 ?_ ?_ ?_ ?_ ?_ ?_ hb.1
    (by rw [hb.2, show 1 + (g.off + k + 15) / 16 = (g.off + k) / 16 + 1 by omega]) hm3'
  · refine ((((hr2.upd _ _ ?_).upd _ _ ?_).upd _ _ ?_).upd _ _ ?_ |>.upd _ _ ?_ |>.upd _ _ ?_) <;>
      decide
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19, k23, k26]
  all_goals rfl

end Dec

end AesGcm128.D

end
end

section
section
/-! # `CRYPTO_gcm128_decrypt`: whole blocks after the chunks -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.D.Dec

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

variable {g : Run}

attribute [local irreducible] AesGcm128.D.ctrW AesGcm128.D.brev32 AesGcmDebian.incN

theorem take_ext (C x : List (BitVec 8)) (k n : Nat) :
    C ++ x.take k ++ sl x k n = C ++ x.take (k + n) := by
  rw [List.append_assoc, List.take_add]

/-- The blocks loop after the whole-block `ghash` (from `61512`), `j` blocks done. -/
theorem blocks_loop (h : Hyp cpu g) (hF : g.F = 144) (k rem nb : Nat) (hk : k + rem = g.N)
    (hnb : nb = rem / 16) (hrem : rem < 3072) (hal : (g.off + k) % 16 = 0)
    (s08 : List (BitVec 8)) (h08a : sl s08 0 4 = leBytes 4 0#32)
    (h08b : sl s08 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + k) / 16))) :
    ∀ (n j : Nat), j + n = nb → 1 ≤ n → ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (cbx ls : List (BitVec 8)),
      sb.status = .Running → g.Regs r → g.VK v → (P g.pl g.ex).CodeLoaded m →
      r 28#5 = g.ip + BitVec.ofNat 64 (k + 16 * j) →
      r 19#5 = g.op + BitVec.ofNat 64 (k + 16 * j) →
      (r 5#5).truncate 32 = ctrW g.J (1 + (g.off + k) / 16 + j) →
      r 6#5 = BitVec.ofNat 64 (nb - 1) → r 22#5 = g.c + 16#64 →
      r 24#5 = BitVec.ofNat 64 (rem - 16) → r 23#5 = BitVec.ofNat 64 rem →
      r 3#5 = g.op + BitVec.ofNat 64 (k + 16 * nb) → r 7#5 = g.ip + BitVec.ofNat 64 k →
      r 26#5 = g.op + BitVec.ofNat 64 k →
      ls.length = 40 → sl ls 0 8 = s08 →
      g.Ctx cbx (g.off + k + 16 * j) 0 (g.C ++ g.x.take (k + 16 * nb)) →
      Mem g (k + 16 * j) m cbx ls →
      Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61512) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  intro n
  induction n with
  | zero => intro j _ h1; omega
  | succ n ih =>
    intro j hjn _ sb r ps m v cbx ls hrun hr hv hCL h28 h19 h5 h6 h22 h24 h23 h3 h7 h26 hls hl08
      hC hm
    have hP := placeable h.env
    have hTal := h.Tal
    have hN64 : g.N < 2 ^ 63 := by have := h.lim; omega
    have hj : j < nb := by omega
    have hkj : k + 16 * j + 16 ≤ g.N := by omega
    have alj : (g.off + (k + 16 * j)) % 16 = 0 := by omega
    -- str x6, [sp, #112]
    have w1 := Run.Mem.l64 hm 8 (by omega) (BitVec.ofNat 64 (nb - 1))
    refine Reach.mkC hrun hCL (f_dE hP hCL 18 61512 _ rfl (by rfl)) ?_
    rw [ex_str64_sp _ (by decide) _ hTal (by rw [t70]; exact w1.1), t70, h6, pc4]
    intro hCL1; simp only [mkS_mem] at hCL1
    have hm1 := w1.2
    generalize m.write64 (g.T + 104#64 + BitVec.ofNat 64 8) (BitVec.ofNat 64 (nb - 1)) = m1
      at hm1 hCL1 ⊢
    refine Reach.mk hrun (f_dE hP hCL1 19 _ _ rfl (by rfl)) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]
    -- str w5, [sp, #120]
    have hls1 : (splice ls 8 (unpack64 (BitVec.ofNat 64 (nb - 1)))).length = 40 := by
      rw [splice_length _ _ _ (by rw [unpack64_length]; omega), hls]
    have w2 := Run.Mem.l32 hm1 16 (by omega) (ctrW g.J (1 + (g.off + k) / 16 + j))
    refine Reach.mkC hrun hCL1 (f_dE hP hCL1 20 _ _ rfl (by rfl)) ?_
    rw [ex_strw_sp _ (by decide) _ hTal (by rw [t78]; exact w2.1), t78, pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h5]
    intro hCL2; simp only [mkS_mem] at hCL2
    have hm2 := w2.2
    generalize m1.write32 (g.T + 104#64 + BitVec.ofNat 64 16)
      (ctrW g.J (1 + (g.off + k) / 16 + j)) = m2 at hm2 hCL2 ⊢
    refine Reach.mk hrun (f_dE hP hCL2 21 _ _ rfl (by rfl)) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
    -- stp x3, x7, [sp, #128]
    have lw2 : (leBytes 4 (ctrW g.J (1 + (g.off + k) / 16 + j))).length = 4 := leBytes_length _ _
    have hls2 : (splice (splice ls 8 (unpack64 (BitVec.ofNat 64 (nb - 1)))) 16
        (leBytes 4 (ctrW g.J (1 + (g.off + k) / 16 + j)))).length = 40 := by
      rw [splice_length _ _ _ (by omega), hls1]
    have w3 := Run.Mem.l64 hm2 24 (by omega) (g.op + BitVec.ofNat 64 (k + 16 * nb))
    have w4 := Run.Mem.l64 w3.2 32 (by
      rw [splice_length _ _ _ (by rw [unpack64_length]; omega)]; omega) (g.ip + BitVec.ofNat 64 k)
    have e88 : g.T + 0x80#64 + 8#64 = g.T + 104#64 + BitVec.ofNat 64 32 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    refine Reach.mkC hrun hCL2 (f_dE hP hCL2 22 _ _ rfl (by rfl)) ?_
    rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by rw [t80]; exact w3.1)
      (by rw [e88]; exact (Run.Mem.l64 hm2 32 (by omega) 0#64).1), e88, t80, pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h3, h7]
    intro hCL3; simp only [mkS_mem] at hCL3
    have hm3 := w4.2
    generalize (m2.write64 (g.T + 104#64 + BitVec.ofNat 64 24)
      (g.op + BitVec.ofNat 64 (k + 16 * nb))).write64 (g.T + 104#64 + BitVec.ofNat 64 32)
      (g.ip + BitVec.ofNat 64 k) = m3 at hm3 hCL3 ⊢
    -- the locals now
    have L : ∃ ls3 : List (BitVec 8), ls3.length = 40 ∧ sl ls3 0 8 = s08 ∧
        sl ls3 8 8 = unpack64 (BitVec.ofNat 64 (nb - 1)) ∧
        sl ls3 16 4 = leBytes 4 (ctrW g.J (1 + (g.off + k) / 16 + j)) ∧
        sl ls3 24 8 = unpack64 (g.op + BitVec.ofNat 64 (k + 16 * nb)) ∧
        sl ls3 32 8 = unpack64 (g.ip + BitVec.ofNat 64 k) ∧ Mem g (k + 16 * j) m3 cbx ls3 := by
      refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, hm3⟩
      · have e1 := splice_length (splice (splice ls 8 (unpack64 (BitVec.ofNat 64 (nb - 1)))) 16
          (leBytes 4 (ctrW g.J (1 + (g.off + k) / 16 + j))))
          (unpack64 (g.op + BitVec.ofNat 64 (k + 16 * nb))) 24
          (by rw [unpack64_length, hls2]; omega)
        rw [splice_length _ _ _ (by rw [unpack64_length, e1, hls2]), e1, hls2]
      all_goals
        have u := fun w : BitVec 64 => unpack64_length w
        have l3 : (splice (splice (splice ls 8 (unpack64 (BitVec.ofNat 64 (nb - 1)))) 16
            (leBytes 4 (ctrW g.J (1 + (g.off + k) / 16 + j)))) 24
            (unpack64 (g.op + BitVec.ofNat 64 (k + 16 * nb)))).length = 40 := by
          rw [splice_length _ _ _ (by rw [u] <;> omega), hls2]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)]
        exact hl08
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by omega) (by omega),
          sl_splice_same _ _ _ _ (by rw [u] <;> omega) (by rw [u] <;> omega)]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega),
          sl_splice_same _ _ _ _ (by omega) (by omega)]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega),
          sl_splice_same _ _ _ _ (by rw [u] <;> omega) (by rw [u] <;> omega)]
      · rw [sl_splice_same _ _ _ _ (by rw [u] <;> omega) (by rw [u] <;> omega)]
    clear hm3
    obtain ⟨ls3, hls3, s0, s8, s16, s24, s32, hm3⟩ := L
    refine Reach.mk hrun (f_dE hP hCL3 23 _ _ rfl (by rfl)) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x21]
    refine Reach.mk hrun (f_dE hP hCL3 24 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
    rw [show g.op + BitVec.ofNat 64 (k + 16 * j) + (0x010#12).zeroExtend 64 =
      g.op + BitVec.ofNat 64 (k + 16 * j + 16) from add_add_ofNat g.op (k + 16 * j) 16]
    refine Reach.mk hrun (f_dE hP hCL3 25 _ _ rfl (by rfl)) ?_
    rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x20]
    refine Run.Mem.block hm3 h rfl ?_ ?_ ?_ hrun hTal hCL3 hC.len (fun sf hret hm4 => ?_)
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    obtain ⟨es, kept, vk⟩ := after_call (g := g) hret
    refine Reach.congr es ?_
    have hCL4 := hret.code
    have hrun4 := hret.running
    have hv4 := vk hv
    generalize sf.mem = m4 at hm4 hCL4 ⊢
    generalize sf.vregs.regs = v4 at hv4 ⊢
    generalize sf.pstate = ps4
    have k19 : sf.regs.regs 19#5 = g.op + BitVec.ofNat 64 (k + 16 * j + 16) := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have k22 : sf.regs.regs 22#5 = g.c + 16#64 := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]
    have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 rem := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    have k24 : sf.regs.regs 24#5 = BitVec.ofNat 64 (rem - 16) := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h24]
    have k26 : sf.regs.regs 26#5 = g.op + BitVec.ofNat 64 k := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
    have k28 : sf.regs.regs 28#5 = g.ip + BitVec.ofNat 64 (k + 16 * j) := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h28]
    have hr4 : g.Regs sf.regs.regs := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide)] <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27, hr.x20,
          hr.x21]
    generalize sf.regs.regs = r4 at k19 k22 k23 k24 k26 k28 hr4 ⊢
    have eE : Fips197.encrypt g.key (sl cbx 0 16) = g.E (1 + (g.off + k) / 16 + j) := by
      rw [hC.yi, show 1 + (g.off + k + 16 * j + 15) / 16 = 1 + (g.off + k) / 16 + j by omega]
    rw [eE] at hm4
    have lE : (g.E (1 + (g.off + k) / 16 + j)).length = 16 := E_length h.kl _
    refine Reach.mk hrun4 (f_dE hP hCL4 26 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k28]
    rw [show g.ip + BitVec.ofNat 64 (k + 16 * j) + (0x010#12).zeroExtend 64 =
      g.ip + BitVec.ofNat 64 (k + 16 * j + 16) from add_add_ofNat g.ip (k + 16 * j) 16]
    have rl := Run.Mem.rdL hm4
    refine Reach.mk hrun4 (f_dE hP hCL4 27 _ _ rfl (by rfl)) ?_
    rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t78]; exact canRead_slice rl 16 4 (by omega)),
      t78, read32_val rl 16 (by omega) _ s16, pc4]
    refine Reach.mk hrun4 (f_dE hP hCL4 28 _ _ rfl (by rfl)) ?_
    rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal
      (by rw [t80]; exact canRead_slice rl 24 8 (by omega))
      (by rw [e88]; exact canRead_slice rl 32 8 (by omega)), e88, t80,
      read64_val rl 24 (by omega) _ s24, read64_val rl 32 (by omega) _ s32, pc4]
    refine Reach.mk hrun4 (f_dE hP hCL4 29 _ _ rfl (by rfl)) ?_
    rw [A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    rw [show ctrW g.J (1 + (g.off + k) / 16 + j) + (0x001#12).zeroExtend 32 =
      ctrW g.J (1 + (g.off + k) / 16 + j + 1) from (ctrW_succ _ _).symm]
    refine Reach.mk hrun4 (f_dE hP hCL4 30 _ _ rfl (by rfl)) ?_
    rw [ex_rev_w _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    rw [show ((rev32_64 ((ctrW g.J (1 + (g.off + k) / 16 + j + 1)).zeroExtend 64)).truncate
      32) = brev32 (ctrW g.J (1 + (g.off + k) / 16 + j + 1)) from by unfold brev32; rfl]
    have l16 : (splice cbx 16 (g.E (1 + (g.off + k) / 16 + j))).length = 448 := by
      rw [splice_length _ _ _ (by rw [lE, hC.len]; omega), hC.len]
    have w5 := Run.Mem.c32 hm4 12 (by omega) (brev32 (ctrW g.J (1 + (g.off + k) / 16 + j + 1)))
    have e12 : r4 27#5 + 0xc#64 = g.c + BitVec.ofNat 64 12 := by rw [hr4.x27]
    refine Reach.mkC hrun4 hCL4 (f_dE hP hCL4 31 _ _ rfl (by rfl)) ?_
    rw [ex_strw _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false]
      rw [e12]; exact w5.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e12, trunc32_zext]
    intro hCL5; simp only [mkS_mem] at hCL5
    have hm5 := w5.2
    generalize m4.write32 (g.c + BitVec.ofNat 64 12)
      (brev32 (ctrW g.J (1 + (g.off + k) / 16 + j + 1))) = m5 at hm5 hCL5 ⊢
    have hb := hC.block h (g.off + k + 16 * (j + 1)) (by omega)
    have eb : g.blk cbx (g.off + k + 16 * j) =
        splice (splice cbx 16 (g.E (1 + (g.off + k) / 16 + j))) 12
          (leBytes 4 (brev32 (ctrW g.J (1 + (g.off + k) / 16 + j + 1)))) := by
      unfold Run.blk
      rw [show 1 + (g.off + k + 16 * j + 15) / 16 = 1 + (g.off + k) / 16 + j by omega]
    have hEK : sl (g.blk cbx (g.off + k + 16 * j)) 16 16 = g.E ((g.off + (k + 16 * j)) / 16 + 1) := by
      rw [hb.2, show 1 + (g.off + k + 16 * j + 15) / 16 = (g.off + (k + 16 * j)) / 16 + 1 by omega]
    have hC5 := hb.1
    rw [← eb] at hm5
    generalize g.blk cbx (g.off + k + 16 * j) = cbx5 at hm5 hC5 hEK
    clear eb hb
    -- ldr x1, [x27, #16]
    have rc := Run.Mem.rdC hm5
    have e16 : g.c + 0x10#64 = g.c + BitVec.ofNat 64 (16 + 0) := rfl
    have ve0 := Ek_read rc hC5.len hEK 0 (by omega)
    refine Reach.mk hrun4 (f_dE hP hCL5 32 _ _ rfl (by rfl)) ?_
    rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, hr4.x27]
      rw [e16]; exact canRead_slice rc 16 8 (by rw [hC5.len]; omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr4.x27]
    rw [e16]
    generalize m5.read64 (g.c + BitVec.ofNat 64 (16 + 0)) = ek0 at ve0 ⊢
    -- ldur x0, [x28, #-16]
    have ri := Run.Mem.rdIn hm5 h (by omega) (k + 16 * j) 8 (Nat.le_refl _) (by omega)
    have vi0 : unpack64 (m5.read64 (g.ip + BitVec.ofNat 64 (k + 16 * j) + BitVec.ofNat 64 0)) =
        sl g.x (k + 16 * j + 0) 8 := by
      rw [unpack64_read64 ri 0 (by rw [sl_length _ _ _ (show k + 16 * j + 8 ≤ g.N by omega)] <;> omega)]
      simp [sl, List.take_take]
    have ea0 : g.ip + BitVec.ofNat 64 (k + 16 * j + 16) + 0xfffffffffffffff0#64 =
        g.ip + BitVec.ofNat 64 (k + 16 * j) + BitVec.ofNat 64 0 := by
      rw [back16]; exact (BitVec.add_zero _).symm
    refine Reach.mk hrun4 (f_dE hP hCL5 33 _ _ rfl (by rfl)) ?_
    rw [ex_ldur64 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [ea0]; exact canRead_slice ri 0 8 (by
        rw [sl_length _ _ _ (show k + 16 * j + 8 ≤ g.N by omega)] <;> omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [ea0]
    generalize m5.read64 (g.ip + BitVec.ofNat 64 (k + 16 * j) + BitVec.ofNat 64 0) = in0 at vi0 ⊢
    -- ldr x6, [sp, #112]
    have rl := Run.Mem.rdL hm5
    refine Reach.mk hrun4 (f_dE hP hCL5 34 _ _ rfl (by rfl)) ?_
    rw [ex_ldr64_sp _ (by decide) _ hTal (by rw [t70]; exact canRead_slice rl 8 8 (by omega)),
      t70, read64_val rl 8 (by omega) _ s8, pc4]
    refine Reach.mk hrun4 (f_dE hP hCL5 35 _ _ rfl (by rfl)) ?_
    rw [ex_eor64 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have x0 := h.xor8 (k + 16 * j) 0 alj hkj (Or.inl rfl) in0 ek0 vi0 ve0
    rw [Nat.add_zero] at x0
    have o0 := Run.Mem.out64 hm5 h (show k + 16 * j + 8 ≤ g.N by omega) _ x0
    have eo0 : g.op + BitVec.ofNat 64 (k + 16 * j + 16) + 0xfffffffffffffff0#64 =
        g.op + BitVec.ofNat 64 (k + 16 * j) := back16 _ _
    refine Reach.mkC hrun4 hCL5 (f_dE hP hCL5 36 _ _ rfl (by rfl)) ?_
    rw [ex_stur64 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, k19]
      rw [eo0]; exact o0.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19]
    rw [eo0]
    intro hCL6; simp only [mkS_mem] at hCL6
    have hm6 := o0.2
    generalize m5.write64 (g.op + BitVec.ofNat 64 (k + 16 * j)) (in0 ^^^ ek0) = m6
      at hm6 hCL6 ⊢
    -- ldur x0, [x28, #-8]
    have ri := Run.Mem.rdIn hm6 h (by omega) (k + 16 * j + 8) 8 (Nat.le_refl _) (by omega)
    have vi8 : unpack64 (m6.read64 (g.ip + BitVec.ofNat 64 (k + 16 * j + 8) + BitVec.ofNat 64 0)) =
        sl g.x (k + 16 * j + 8) 8 := by
      rw [unpack64_read64 ri 0
        (by rw [sl_length _ _ _ (show k + 16 * j + 8 + 8 ≤ g.N by omega)] <;> omega)]
      simp [sl, List.take_take]
    have ea8 : g.ip + BitVec.ofNat 64 (k + 16 * j + 16) + 0xfffffffffffffff8#64 =
        g.ip + BitVec.ofNat 64 (k + 16 * j + 8) + BitVec.ofNat 64 0 := by
      rw [back8]; exact (BitVec.add_zero _).symm
    refine Reach.mk hrun4 (f_dE hP hCL6 37 _ _ rfl (by rfl)) ?_
    rw [ex_ldur64 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [ea8]; exact canRead_slice ri 0 8 (by
        rw [sl_length _ _ _ (show k + 16 * j + 8 + 8 ≤ g.N by omega)] <;> omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [ea8]
    generalize m6.read64 (g.ip + BitVec.ofNat 64 (k + 16 * j + 8) + BitVec.ofNat 64 0) = in8
      at vi8 ⊢
    -- ldr x1, [x27, #24]
    have rc := Run.Mem.rdC hm6
    have e24 : g.c + 0x18#64 = g.c + BitVec.ofNat 64 (16 + 8) := rfl
    have ve8 := Ek_read rc hC5.len hEK 8 (by omega)
    refine Reach.mk hrun4 (f_dE hP hCL6 38 _ _ rfl (by rfl)) ?_
    rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, hr4.x27]
      rw [e24]; exact canRead_slice rc 24 8 (by rw [hC5.len]; omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr4.x27]
    rw [e24]
    generalize m6.read64 (g.c + BitVec.ofNat 64 (16 + 8)) = ek8 at ve8 ⊢
    refine Reach.mk hrun4 (f_dE hP hCL6 39 _ _ rfl (by rfl)) ?_
    rw [ex_eor64 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have x8 := h.xor8 (k + 16 * j) 8 alj hkj (Or.inr rfl) in8 ek8 vi8 ve8
    have o8 := Run.Mem.out64 hm6 h (show k + 16 * j + 8 + 8 ≤ g.N by omega) _ x8
    have eo8 : g.op + BitVec.ofNat 64 (k + 16 * j + 16) + 0xfffffffffffffff8#64 =
        g.op + BitVec.ofNat 64 (k + 16 * j + 8) := back8 _ _
    refine Reach.mkC hrun4 hCL6 (f_dE hP hCL6 40 _ _ rfl (by rfl)) ?_
    rw [ex_stur64 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, k19]
      rw [eo8]; exact o8.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19]
    rw [eo8]
    intro hCL7; simp only [mkS_mem] at hCL7
    have hm7 := o8.2
    generalize m6.write64 (g.op + BitVec.ofNat 64 (k + 16 * j + 8)) (in8 ^^^ ek8) = m7
      at hm7 hCL7 ⊢
    rw [show k + 16 * j + 8 + 8 = k + 16 * (j + 1) by omega] at hm7
    refine Reach.mk hrun4 (f_dE hP hCL7 41 _ _ rfl (by rfl)) ?_
    rw [A.ex_cmp_shift _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19]
    refine Reach.mk hrun4 (f_dE hP hCL7 42 _ _ rfl (by rfl)) ?_
    rw [ex_bcond, ne_cmp]
    have ecmp : decide (g.op + BitVec.ofNat 64 (k + 16 * j + 16) ≠
        g.op + BitVec.ofNat 64 (k + 16 * nb)) = decide (j + 1 ≠ nb) := by
      apply decide_eq_decide.mpr
      rw [Ne, Ne, BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ecmp]
    by_cases hlast : j + 1 = nb
    · rw [if_neg (by simp [hlast]), pc4]
      have rl := Run.Mem.rdL hm7
      have s4 : sl ls3 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + k) / 16)) := by
        rw [← h08b, ← s0, sl_sl _ _ _ _ _ (by omega)]
      have s00 : sl ls3 0 4 = leBytes 4 0#32 := by
        rw [← h08a, ← s0, sl_sl _ _ _ _ _ (by omega)]
      refine Reach.mk hrun4 (f_dE hP hCL7 43 _ _ rfl (by rfl)) ?_
      rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t6c]; exact canRead_slice rl 4 4 (by omega)),
        t6c, read32_val rl 4 (by omega) _ s4, pc4]
      refine Reach.mk hrun4 (f_dE hP hCL7 44 _ _ rfl (by rfl)) ?_
      rw [ex_and_imm _ _ (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, k24]
      have eand : BitVec.ofNat 64 (rem - 16) &&& 0xfffffffffffffff0#64 =
          BitVec.ofNat 64 (16 * (nb - 1)) := by
        have : ∀ x : BitVec 64, (x &&& 0xfffffffffffffff0#64).toNat = x.toNat / 16 * 16 := by
          intro x
          have e : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
            interval_cases i <;> simp
          rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.shiftLeft_eq]
          have := x.isLt
          omega
        apply BitVec.eq_of_toNat_eq
        rw [this, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [eand]
      refine Reach.mk hrun4 (f_dE hP hCL7 45 _ _ rfl (by rfl)) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [show g.ip + BitVec.ofNat 64 k + (0x010#12).zeroExtend 64 =
        g.ip + BitVec.ofNat 64 (k + 16) from add_add_ofNat g.ip k 16]
      refine Reach.mk hrun4 (f_dE hP hCL7 46 _ _ rfl (by rfl)) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, k26]
      rw [show g.op + BitVec.ofNat 64 k + (0x010#12).zeroExtend 64 =
        g.op + BitVec.ofNat 64 (k + 16) from add_add_ofNat g.op k 16]
      refine Reach.mk hrun4 (f_dE hP hCL7 47 _ _ rfl (by rfl)) ?_
      rw [A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
      refine Reach.mk hrun4 (f_dE hP hCL7 48 _ _ rfl (by rfl)) ?_
      rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [add_add_ofNat g.ip, show k + 16 + 16 * (nb - 1) = k + 16 * nb by omega]
      refine Reach.mk hrun4 (f_dE hP hCL7 49 _ _ rfl (by rfl)) ?_
      rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [add_add_ofNat g.op, show k + 16 + 16 * (nb - 1) = k + 16 * nb by omega]
      refine Reach.mk hrun4 (f_dE hP hCL7 50 _ _ rfl (by rfl)) ?_
      rw [ex_and_imm _ _ (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, k23]
      have em : BitVec.ofNat 64 rem &&& 0x000000000000000f#64 = BitVec.ofNat 64 (rem % 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, show (0x000000000000000f#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [em]
      refine Reach.mk hrun4 (f_dE hP hCL7 51 _ _ rfl (by rfl)) ?_
      rw [ex_add32_shift _ _ _ (by decide) (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
      have ec : ctrW g.J (1 + (g.off + k) / 16) + (0x001#12).zeroExtend 32 +
          (BitVec.ofNat 64 (nb - 1)).truncate 32 = ctrW g.J (1 + (g.off + k) / 16 + nb) := by
        rw [ctrW_add g.J _ nb, BitVec.add_assoc]
        refine congrArg (fun z => ctrW g.J (1 + (g.off + k) / 16) + z) ?_
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_setWidth]
        omega
      rw [ec]
      have w8 := Run.Mem.l32 hm7 4 (by omega) (ctrW g.J (1 + (g.off + k) / 16 + nb))
      refine Reach.mkC hrun4 hCL7 (f_dE hP hCL7 52 _ _ rfl (by rfl)) ?_
      rw [ex_strw_sp _ (by decide) _ hTal (by rw [t6c]; exact w8.1), t6c, pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
      intro hCL8; simp only [mkS_mem] at hCL8
      have hm8 := w8.2
      generalize m7.write32 (g.T + 104#64 + BitVec.ofNat 64 4)
        (ctrW g.J (1 + (g.off + k) / 16 + nb)) = m8 at hm8 hCL8 ⊢
      refine Reach.mk hrun4 (f_dE hP hCL8 53 _ _ rfl (by rfl)) ?_
      rw [ex_b, A.br_to _ _ _ 61304 (by rfl)]
      have lwc : (leBytes 4 (ctrW g.J (1 + (g.off + k) / 16 + nb))).length = 4 := leBytes_length _ _
      rw [show k + 16 * (j + 1) = k + 16 * nb by omega] at hm8
      rw [show g.off + k + 16 * (j + 1) = g.off + (k + 16 * nb) by omega] at hC5
      refine at_tail h hF sf _ _ m8 v4 hrun4 ?_ hv4 hCL8 cbx5 _ (k + 16 * nb) (rem % 16) 0
        (by omega) (by omega) (by omega) (Or.inl rfl)
        (by rw [splice_length _ _ _ (by omega), hls3]) ?_ ?_ ?_ ?_ ?_ hC5 hm8
      · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr4.x27,
          hr4.x20, hr4.x21]
      · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]
        exact s00
      · rw [sl_splice_same _ _ _ _ (by omega) (by omega),
          show 1 + (g.off + (k + 16 * nb) + 15) / 16 = 1 + (g.off + k) / 16 + nb by omega]
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · rw [if_pos (by simp [hlast]), A.br_to _ _ _ 61512 (by rfl)]
      rw [show g.off + k + 16 * (j + 1) = g.off + k + 16 * (j + 1) from rfl] at hC5
      refine ih (j + 1) (by omega) (by omega) sf _ _ m7 v4 cbx5 ls3 hrun4 ?_ hv4 hCL7 ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ hls3 s0 hC5 hm7
      · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr4.x27,
          hr4.x20, hr4.x21]
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19, k22,
        k23, k24, k26, trunc32_zext]
      all_goals congr 1

/-- From `61456`: at least 16 and fewer than 3072 bytes remain; nothing buffered. -/
theorem at_e10 (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (cbx ls : List (BitVec 8)) (k rem : Nat) (hk : k + rem = g.N) (hrem : rem < 3072)
    (hrem1 : 16 ≤ rem) (hal : (g.off + k) % 16 = 0)
    (hls : ls.length = 40) (hμl : sl ls 0 4 = leBytes 4 0#32)
    (hctr : sl ls 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + k + 15) / 16)))
    (hl8 : sl ls 8 8 = unpack64 (g.c + 96#64)) (hl16 : sl ls 16 8 = unpack64 (g.c + 64#64))
    (h3 : r 3#5 = BitVec.ofNat 64 (16 * (rem / 16)))
    (h7 : r 7#5 = g.ip + BitVec.ofNat 64 k) (h26 : r 26#5 = g.op + BitVec.ofNat 64 k)
    (h23 : r 23#5 = BitVec.ofNat 64 rem)
    (hC : g.Ctx cbx (g.off + k) 0 (g.C ++ g.x.take k)) (hm : Mem g k m cbx ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61456) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  have hN64 : g.N < 2 ^ 63 := by have := h.lim; omega
  obtain ⟨nb, hnb⟩ : ∃ nb, nb = rem / 16 := ⟨_, rfl⟩
  rw [← hnb] at h3
  have rl := Run.Mem.rdL hm
  have e70 : g.T + 0x70#64 + 8#64 = g.T + 104#64 + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  refine Reach.mk hrun (f_dE hP hCL 4 61456 _ rfl (by rfl)) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal
    (by rw [t70]; exact canRead_slice rl 8 8 (by omega))
    (by rw [e70]; exact canRead_slice rl 16 8 (by omega)), e70, t70,
    read64_val rl 8 (by omega) _ hl8, read64_val rl 16 (by omega) _ hl16, pc4]
  refine Reach.mk hrun (f_dE hP hCL 5 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7]
  have rc := Run.Mem.rdC hm
  have e360 : g.c + 0x168#64 = g.c + BitVec.ofNat 64 360 := rfl
  refine Reach.mk hrun (f_dE hP hCL 6 _ _ rfl (by rfl)) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
    rw [e360]; exact canRead_slice rc 360 8 (by rw [hC.len]; omega)), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [e360, read64_val rc 360 (by rw [hC.len]; omega) _ (hC.fnH h)]
  have w1 := Run.Mem.l64 hm 8 (by omega) (g.ip + BitVec.ofNat 64 k)
  refine Reach.mkC hrun hCL (f_dE hP hCL 7 _ _ rfl (by rfl)) ?_
  rw [ex_str64_sp _ (by decide) _ hTal (by rw [t70]; exact w1.1), t70, pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7]
  intro hCL1; simp only [mkS_mem] at hCL1
  have hm1 := w1.2
  generalize m.write64 (g.T + 104#64 + BitVec.ofNat 64 8) (g.ip + BitVec.ofNat 64 k) = m1
    at hm1 hCL1 ⊢
  have u := fun w : BitVec 64 => unpack64_length w
  have L : ∃ ls1 : List (BitVec 8), ls1.length = 40 ∧ sl ls1 0 8 = sl ls 0 8 ∧
      sl ls1 8 8 = unpack64 (g.ip + BitVec.ofNat 64 k) ∧ Mem g k m1 cbx ls1 := by
    refine ⟨_, ?_, ?_, ?_, hm1⟩
    · rw [splice_length _ _ _ (by rw [u] <;> omega), hls]
    · exact sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)
    · rw [sl_splice_same _ _ _ _ (by rw [u] <;> omega) (by rw [u] <;> omega)]
  clear hm1
  obtain ⟨ls1, hls1, s0, s8, hm1⟩ := L
  refine Reach.mk hrun (f_dE hP hCL1 8 _ _ rfl (by rfl)) ?_
  rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
  have es : BitVec.ofNat 64 rem - (0x010#12).zeroExtend 64 = BitVec.ofNat 64 (rem - 16) := by
    rw [show ((0x010#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_sub_ofNat_of_le rem 16 (by omega) (by omega)]
  rw [es]
  refine Reach.mk hrun (f_dE hP hCL1 9 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
  refine Reach.mk hrun (f_dE hP hCL1 10 _ _ rfl (by rfl)) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [show g.c + (0x010#12).zeroExtend 64 = g.c + 16#64 from rfl]
  refine Reach.mk hrun (f_dE hP hCL1 11 _ _ rfl (by rfl)) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Run.Mem.ghashIn hm1 h (16 * nb) (by omega) (by omega) (by omega) rfl ?_ ?_ ?_ ?_ hrun
    hTal hCL1 hC.len (hC.htab h) (fun sf hret hm2 => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h3]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨es, kept, vk⟩ := after_call (g := g) hret
  refine Reach.congr es ?_
  have hCL2 := hret.code
  have hrun2 := hret.running
  have hv2 := vk hv
  generalize sf.mem = m2 at hm2 hCL2 ⊢
  generalize sf.vregs.regs = v2 at hv2 ⊢
  generalize sf.pstate = ps2
  have k19 : sf.regs.regs 19#5 = g.op + BitVec.ofNat 64 k := by
    rw [kept _ (by decide) (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have k22 : sf.regs.regs 22#5 = g.c + 16#64 := by
    rw [kept _ (by decide) (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 rem := by
    rw [kept _ (by decide) (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
  have k24 : sf.regs.regs 24#5 = BitVec.ofNat 64 (rem - 16) := by
    rw [kept _ (by decide) (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have k26 : sf.regs.regs 26#5 = g.op + BitVec.ofNat 64 k := by
    rw [kept _ (by decide) (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
  have hr2 : g.Regs sf.regs.regs := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide)] <;>
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27, hr.x20,
        hr.x21]
  generalize sf.regs.regs = r2 at k19 k22 k23 k24 k26 hr2 ⊢
  have hC2 := hC.xi (ghashFrom g.H (sl cbx 64 16) (sl g.x k (16 * nb))) (ghashFrom_length _ _ _)
    (T' := g.C ++ g.x.take (k + 16 * nb)) (μ' := 0) (by
      rw [← take_ext]
      exact PG_blocks (by rw [sl_length _ _ _ (show k + 16 * nb ≤ g.N by omega)] <;> omega) hC.gh)
  generalize splice cbx 64 (ghashFrom g.H (sl cbx 64 16) (sl g.x k (16 * nb))) = cbx2
    at hm2 hC2
  have rl := Run.Mem.rdL hm2
  refine Reach.mk hrun2 (f_dE hP hCL2 12 _ _ rfl (by rfl)) ?_
  rw [ex_ldr64_sp _ (by decide) _ hTal (by rw [t70]; exact canRead_slice rl 8 8 (by omega)), t70,
    read64_val rl 8 (by omega) _ s8, pc4]
  refine Reach.mk hrun2 (f_dE hP hCL2 13 _ _ rfl (by rfl)) ?_
  rw [ex_bitfield _ _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k23]
  have elsr : ∀ old : BitVec 64, evalBitfield .W64 .UBFM old (BitVec.ofNat 64 rem) 4 63 =
      BitVec.ofNat 64 nb := by
    intro old
    have : evalBitfield .W64 .UBFM old (BitVec.ofNat 64 rem) 4 63 =
        (BitVec.ofNat 64 rem) >>> 4 := by
      simp [evalBitfield]
      generalize BitVec.ofNat 64 rem = z
      intro _
      rw [if_neg (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (1152921504606846975#64 : BitVec 64).toNat = 2 ^ 60 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := z.isLt
      omega
    rw [this]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  rw [elsr]
  have s4 : sl ls1 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + k) / 16)) := by
    have : sl ls1 4 4 = sl ls 4 4 := by
      have e : ∀ bs : List (BitVec 8), sl bs 4 4 = sl (sl bs 0 8) 4 4 := by
        intro bs; rw [sl_sl _ _ _ _ _ (by omega)]
      rw [e ls1, e ls, s0]
    rw [this, hctr, show (g.off + k + 15) / 16 = (g.off + k) / 16 by omega]
  have s00 : sl ls1 0 4 = leBytes 4 0#32 := by
    have e : ∀ bs : List (BitVec 8), sl bs 0 4 = sl (sl bs 0 8) 0 4 := by
      intro bs; rw [sl_sl _ _ _ _ _ (by omega)]
    rw [e ls1, s0, ← e ls]; exact hμl
  refine Reach.mk hrun2 (f_dE hP hCL2 14 _ _ rfl (by rfl)) ?_
  rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t6c]; exact canRead_slice rl 4 4 (by omega)), t6c,
    read32_val rl 4 (by omega) _ s4, pc4]
  refine Reach.mk hrun2 (f_dE hP hCL2 15 _ _ rfl (by rfl)) ?_
  rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have es1 : BitVec.ofNat 64 nb - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 (nb - 1) := by
    rw [show ((0x001#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_sub_ofNat_of_le nb 1 (by omega) (by omega)]
  rw [es1]
  refine Reach.mk hrun2 (f_dE hP hCL2 16 _ _ rfl (by rfl)) ?_
  rw [ex_add_shift _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k26]
  have esh : g.op + BitVec.ofNat 64 k + shift64 (BitVec.ofNat 64 nb) .LSL 4 =
      g.op + BitVec.ofNat 64 (k + 16 * nb) := by
    have : shift64 (BitVec.ofNat 64 nb) .LSL 4 = BitVec.ofNat 64 (16 * nb) := by
      show BitVec.ofNat 64 nb <<< 4 = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [this, add_add_ofNat]
  rw [esh]
  refine Reach.mk hrun2 (f_dE hP hCL2 17 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine blocks_loop h hF k rem nb hk hnb hrem hal (sl ls1 0 8)
    (by rw [sl_sl _ _ _ _ _ (by omega)]; exact s00)
    (by rw [sl_sl _ _ _ _ _ (by omega)]; exact s4)
    nb 0 (by omega) (by omega) sf _ _ m2 v2 cbx2 ls1 hrun2 ?_ hv2 hCL2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ hls1 rfl (hC2.move _ (by omega) (by omega)) (by rw [Nat.mul_zero, Nat.add_zero]; exact hm2)
  · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr2.x27,
          hr2.x20, hr2.x21]
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19, k22,
    k23, k24, k26, trunc32_zext, Nat.mul_zero, Nat.add_zero]

end AesGcm128.D.Dec

end
end

section
section
/-! # `CRYPTO_gcm128_decrypt`: the 3072-byte chunks -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.D.Dec

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

variable {g : Run}

attribute [local irreducible] AesGcm128.D.ctrW AesGcm128.D.brev32 AesGcmDebian.incN

/-- From `61296`: fewer than 3072 bytes remain. -/
theorem at_d70 (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (cbx ls : List (BitVec 8)) (k rem μ : Nat) (hk : k + rem = g.N) (hrem : rem < 3072)
    (hal : (g.off + k) % 16 = 0) (hμ : μ = 0 ∨ (μ = 16 ∧ 1 ≤ rem ∧ rem < 16))
    (hls : ls.length = 40) (hμl : sl ls 0 4 = leBytes 4 (BitVec.ofNat 32 μ))
    (hctr : sl ls 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + k + 15) / 16)))
    (h7 : r 7#5 = g.ip + BitVec.ofNat 64 k) (h26 : r 26#5 = g.op + BitVec.ofNat 64 k)
    (h23 : r 23#5 = BitVec.ofNat 64 rem)
    (hC : g.Ctx cbx (g.off + k) μ (g.C ++ g.x.take k)) (hm : Mem g k m cbx ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61296) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  refine Reach.mk hrun (f_dD hP hCL 0 61296 _ rfl (by rfl)) ?_
  rw [A.ex_ands64 _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [h23]
  have eand : BitVec.ofNat 64 rem &&& 0xfffffffffffffff0#64 =
      BitVec.ofNat 64 (16 * (rem / 16)) := by
    apply BitVec.eq_of_toNat_eq
    rw [and_f0_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [eand]
  refine Reach.mk hrun (f_dD hP hCL 1 _ _ rfl (by rfl)) ?_
  rw [ex_bcond]
  have ez : ∀ q : PState, ConditionHolds .NE q = !q.z := by
    intro q; simp only [ConditionHolds]
  simp only [ez]
  by_cases h16 : rem < 16
  · have z : 16 * (rem / 16) = 0 := by omega
    rw [z, if_neg (by simp), pc4]
    refine at_tail h hF sb _ _ m v hrun ?_ hv hCL cbx ls k rem μ hk h16 hal
      (by omega) hls hμl hctr ?_ ?_ ?_ hC hm
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
          hr.x20, hr.x21]
    all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7, h26, h23]
  · have nz : BitVec.ofNat 64 (16 * (rem / 16)) ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
      omega
    have nz' : (BitVec.ofNat 64 (16 * (rem / 16)) == 0#64) = false := by
      simpa using nz
    rw [nz', if_pos (by rfl), A.br_to _ _ _ 61440 (by rfl)]
    have μ0 : μ = 0 := by omega
    subst μ0
    refine Reach.mk hrun (f_dE hP hCL 0 61440 _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
    rw [show g.c + (0x060#12).zeroExtend 64 = g.c + 96#64 from rfl]
    have w1 := Run.Mem.l64 hm 8 (by omega) (g.c + 96#64)
    refine Reach.mkC hrun hCL (f_dE hP hCL 1 _ _ rfl (by rfl)) ?_
    rw [ex_str64_sp _ (by decide) _ hTal (by rw [t70]; exact w1.1), t70, pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    intro hCL1; simp only [mkS_mem] at hCL1
    have hm1 := w1.2
    generalize m.write64 (g.T + 104#64 + BitVec.ofNat 64 8) (g.c + 96#64) = m1 at hm1 hCL1 ⊢
    refine Reach.mk hrun (f_dE hP hCL1 2 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
    rw [show g.c + (0x040#12).zeroExtend 64 = g.c + 64#64 from rfl]
    have u := fun w : BitVec 64 => unpack64_length w
    have hls1 : (splice ls 8 (unpack64 (g.c + 96#64))).length = 40 := by
      rw [splice_length _ _ _ (by rw [u] <;> omega), hls]
    have w2 := Run.Mem.l64 hm1 16 (by omega) (g.c + 64#64)
    refine Reach.mkC hrun hCL1 (f_dE hP hCL1 3 _ _ rfl (by rfl)) ?_
    rw [ex_str64_sp _ (by decide) _ hTal (by rw [t78]; exact w2.1), t78, pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    intro hCL2; simp only [mkS_mem] at hCL2
    have hm2 := w2.2
    generalize m1.write64 (g.T + 104#64 + BitVec.ofNat 64 16) (g.c + 64#64) = m2 at hm2 hCL2 ⊢
    have L : ∃ ls2 : List (BitVec 8), ls2.length = 40 ∧ sl ls2 0 4 = sl ls 0 4 ∧
        sl ls2 4 4 = sl ls 4 4 ∧ sl ls2 8 8 = unpack64 (g.c + 96#64) ∧
        sl ls2 16 8 = unpack64 (g.c + 64#64) ∧ Mem g k m2 cbx ls2 := by
      refine ⟨_, ?_, ?_, ?_, ?_, ?_, hm2⟩
      · rw [splice_length _ _ _ (by rw [u, hls1]; omega), hls1]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u, hls1]; omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u, hls1]; omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u, hls1]; omega) (by omega),
          sl_splice_same _ _ _ _ (by rw [u] <;> omega) (by rw [u] <;> omega)]
      · rw [sl_splice_same _ _ _ _ (by rw [u, hls1]; omega) (by rw [u] <;> omega)]
    clear hm2
    obtain ⟨ls2, hls2, s0, s4, s8, s16, hm2⟩ := L
    refine at_e10 h hF sb _ _ m2 v hrun ?_ hv hCL2 cbx ls2 k rem hk hrem (by omega) hal hls2
      (by rw [s0]; exact hμl) (by rw [s4]; exact hctr) s8 s16 ?_ ?_ ?_ ?_ hC hm2
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
          hr.x20, hr.x21]
    all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7, h26, h23]

/-- The 192 blocks of one chunk (from `61184`), `j` done. -/
theorem chunk_inner (h : Hyp cpu g) (k rem : Nat) (hk : k + rem = g.N) (hrem : 3072 ≤ rem)
    (hal : (g.off + k) % 16 = 0) (ls : List (BitVec 8)) (hls : ls.length = 40)
    (K : ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (cbx : List (BitVec 8)),
      sb.status = .Running → g.Regs r → g.VK v → (P g.pl g.ex).CodeLoaded m →
      r 7#5 = g.ip + BitVec.ofNat 64 (k + 3072) → r 28#5 = g.ip + BitVec.ofNat 64 (k + 3072) →
      r 22#5 = g.c + 16#64 → r 23#5 = BitVec.ofNat 64 rem →
      r 26#5 = g.op + BitVec.ofNat 64 k →
      g.Ctx cbx (g.off + k + 3072) 0 (g.C ++ g.x.take (k + 3072)) →
      Mem g (k + 3072) m cbx ls →
      Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61264) r g.T ps m v) (Fin cpu g)) :
    ∀ (n j : Nat), j + n = 192 → 1 ≤ n → ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (cbx : List (BitVec 8)),
      sb.status = .Running → g.Regs r → g.VK v → (P g.pl g.ex).CodeLoaded m →
      r 19#5 = g.ip + BitVec.ofNat 64 (k + 16 * j) →
      r 25#5 = g.op + BitVec.ofNat 64 (k + 16 * j) →
      (r 24#5).truncate 32 = ctrW g.J (1 + (g.off + k) / 16 + j) →
      r 28#5 = g.ip + BitVec.ofNat 64 (k + 3072) → r 22#5 = g.c + 16#64 →
      r 23#5 = BitVec.ofNat 64 rem → r 26#5 = g.op + BitVec.ofNat 64 k →
      g.Ctx cbx (g.off + k + 16 * j) 0 (g.C ++ g.x.take (k + 3072)) →
      Mem g (k + 16 * j) m cbx ls →
      Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61184) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  intro n
  induction n with
  | zero => intro j _ h1; omega
  | succ n ih =>
    intro j hjn _ sb r ps m v cbx hrun hr hv hCL h19 h25 h24 h28 h22 h23 h26 hC hm
    have hP := placeable h.env
    have hTal := h.Tal
    have hN64 : g.N < 2 ^ 63 := by have := h.lim; omega
    have hj : j < 192 := by omega
    have hkj : k + 16 * j + 16 ≤ g.N := by omega
    have alj : (g.off + (k + 16 * j)) % 16 = 0 := by omega
    refine Reach.mk hrun (f_dC hP hCL 50 61184 _ rfl (by rfl)) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]
    refine Reach.mk hrun (f_dC hP hCL 51 _ _ rfl (by rfl)) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
    refine Reach.mk hrun (f_dC hP hCL 52 _ _ rfl (by rfl)) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x21]
    refine Reach.mk hrun (f_dC hP hCL 53 _ _ rfl (by rfl)) ?_
    rw [A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h24]
    rw [show ctrW g.J (1 + (g.off + k) / 16 + j) + (0x001#12).zeroExtend 32 =
      ctrW g.J (1 + (g.off + k) / 16 + j + 1) from (ctrW_succ _ _).symm]
    refine Reach.mk hrun (f_dC hP hCL 54 _ _ rfl (by rfl)) ?_
    rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x20]
    refine Run.Mem.block hm h rfl ?_ ?_ ?_ hrun hTal hCL hC.len (fun sf hret hm4 => ?_)
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    obtain ⟨es, kept, vk⟩ := after_call (g := g) hret
    refine Reach.congr es ?_
    have hCL4 := hret.code
    have hrun4 := hret.running
    have hv4 := vk hv
    generalize sf.mem = m4 at hm4 hCL4 ⊢
    generalize sf.vregs.regs = v4 at hv4 ⊢
    generalize sf.pstate = ps4
    have k19 : sf.regs.regs 19#5 = g.ip + BitVec.ofNat 64 (k + 16 * j) := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
    have k22 : sf.regs.regs 22#5 = g.c + 16#64 := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]
    have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 rem := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    have k24 : (sf.regs.regs 24#5).truncate 32 = ctrW g.J (1 + (g.off + k) / 16 + j + 1) := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    have k25 : sf.regs.regs 25#5 = g.op + BitVec.ofNat 64 (k + 16 * j) := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h25]
    have k26 : sf.regs.regs 26#5 = g.op + BitVec.ofNat 64 k := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
    have k28 : sf.regs.regs 28#5 = g.ip + BitVec.ofNat 64 (k + 3072) := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h28]
    have hr4 : g.Regs sf.regs.regs := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide)] <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27, hr.x20,
          hr.x21]
    generalize sf.regs.regs = r4 at k19 k22 k23 k24 k25 k26 k28 hr4 ⊢
    have eE : Fips197.encrypt g.key (sl cbx 0 16) = g.E (1 + (g.off + k) / 16 + j) := by
      rw [hC.yi, show 1 + (g.off + k + 16 * j + 15) / 16 = 1 + (g.off + k) / 16 + j by omega]
    rw [eE] at hm4
    have lE : (g.E (1 + (g.off + k) / 16 + j)).length = 16 := E_length h.kl _
    refine Reach.mk hrun4 (f_dC hP hCL4 55 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19]
    rw [show g.ip + BitVec.ofNat 64 (k + 16 * j) + (0x010#12).zeroExtend 64 =
      g.ip + BitVec.ofNat 64 (k + 16 * j + 16) from add_add_ofNat g.ip (k + 16 * j) 16]
    refine Reach.mk hrun4 (f_dC hP hCL4 56 _ _ rfl (by rfl)) ?_
    rw [ex_rev_w _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k24]
    rw [show ((rev32_64 ((ctrW g.J (1 + (g.off + k) / 16 + j + 1)).zeroExtend 64)).truncate
      32) = brev32 (ctrW g.J (1 + (g.off + k) / 16 + j + 1)) from by unfold brev32; rfl]
    have l16 : (splice cbx 16 (g.E (1 + (g.off + k) / 16 + j))).length = 448 := by
      rw [splice_length _ _ _ (by rw [lE, hC.len]; omega), hC.len]
    have w5 := Run.Mem.c32 hm4 12 (by omega) (brev32 (ctrW g.J (1 + (g.off + k) / 16 + j + 1)))
    have e12 : r4 27#5 + 0xc#64 = g.c + BitVec.ofNat 64 12 := by rw [hr4.x27]
    refine Reach.mkC hrun4 hCL4 (f_dC hP hCL4 57 _ _ rfl (by rfl)) ?_
    rw [ex_strw _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false]
      rw [e12]; exact w5.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e12, trunc32_zext]
    intro hCL5; simp only [mkS_mem] at hCL5
    have hm5 := w5.2
    generalize m4.write32 (g.c + BitVec.ofNat 64 12)
      (brev32 (ctrW g.J (1 + (g.off + k) / 16 + j + 1))) = m5 at hm5 hCL5 ⊢
    have hb := hC.block h (g.off + k + 16 * (j + 1)) (by omega)
    have eb : g.blk cbx (g.off + k + 16 * j) =
        splice (splice cbx 16 (g.E (1 + (g.off + k) / 16 + j))) 12
          (leBytes 4 (brev32 (ctrW g.J (1 + (g.off + k) / 16 + j + 1)))) := by
      unfold Run.blk
      rw [show 1 + (g.off + k + 16 * j + 15) / 16 = 1 + (g.off + k) / 16 + j by omega]
    have hEK : sl (g.blk cbx (g.off + k + 16 * j)) 16 16 =
        g.E ((g.off + (k + 16 * j)) / 16 + 1) := by
      rw [hb.2, show 1 + (g.off + k + 16 * j + 15) / 16 = (g.off + (k + 16 * j)) / 16 + 1 by omega]
    have hC5 := hb.1
    rw [← eb] at hm5
    generalize g.blk cbx (g.off + k + 16 * j) = cbx5 at hm5 hC5 hEK
    clear eb hb
    -- mov x7, x28
    refine Reach.mk hrun4 (f_dC hP hCL5 58 _ _ rfl (by rfl)) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k28]
    -- ldr x1, [x27, #16]
    have rc := Run.Mem.rdC hm5
    have e16 : g.c + 0x10#64 = g.c + BitVec.ofNat 64 (16 + 0) := rfl
    have ve0 := Ek_read rc hC5.len hEK 0 (by omega)
    refine Reach.mk hrun4 (f_dC hP hCL5 59 _ _ rfl (by rfl)) ?_
    rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, hr4.x27]
      rw [e16]; exact canRead_slice rc 16 8 (by rw [hC5.len]; omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr4.x27]
    rw [e16]
    generalize m5.read64 (g.c + BitVec.ofNat 64 (16 + 0)) = ek0 at ve0 ⊢
    refine Reach.mk hrun4 (f_dC hP hCL5 60 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k25]
    rw [show g.op + BitVec.ofNat 64 (k + 16 * j) + (0x010#12).zeroExtend 64 =
      g.op + BitVec.ofNat 64 (k + 16 * j + 16) from add_add_ofNat g.op (k + 16 * j) 16]
    -- ldur x0, [x19, #-16]
    have ri := Run.Mem.rdIn hm5 h (by omega) (k + 16 * j) 8 (Nat.le_refl _) (by omega)
    have vi0 : unpack64 (m5.read64 (g.ip + BitVec.ofNat 64 (k + 16 * j) + BitVec.ofNat 64 0)) =
        sl g.x (k + 16 * j + 0) 8 := by
      rw [unpack64_read64 ri 0
        (by rw [sl_length _ _ _ (show k + 16 * j + 8 ≤ g.N by omega)] <;> omega)]
      simp [sl, List.take_take]
    have ea0 : g.ip + BitVec.ofNat 64 (k + 16 * j + 16) + 0xfffffffffffffff0#64 =
        g.ip + BitVec.ofNat 64 (k + 16 * j) + BitVec.ofNat 64 0 := by
      rw [back16]; exact (BitVec.add_zero _).symm
    refine Reach.mk hrun4 (f_dC hP hCL5 61 _ _ rfl (by rfl)) ?_
    rw [ex_ldur64 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [ea0]; exact canRead_slice ri 0 8 (by
        rw [sl_length _ _ _ (show k + 16 * j + 8 ≤ g.N by omega)] <;> omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [ea0]
    generalize m5.read64 (g.ip + BitVec.ofNat 64 (k + 16 * j) + BitVec.ofNat 64 0) = in0 at vi0 ⊢
    refine Reach.mk hrun4 (f_dC hP hCL5 62 _ _ rfl (by rfl)) ?_
    rw [ex_eor64 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have x0 := h.xor8 (k + 16 * j) 0 alj hkj (Or.inl rfl) in0 ek0 vi0 ve0
    rw [Nat.add_zero] at x0
    have o0 := Run.Mem.out64 hm5 h (show k + 16 * j + 8 ≤ g.N by omega) _ x0
    have eo0 : g.op + BitVec.ofNat 64 (k + 16 * j + 16) + 0xfffffffffffffff0#64 =
        g.op + BitVec.ofNat 64 (k + 16 * j) := back16 _ _
    refine Reach.mkC hrun4 hCL5 (f_dC hP hCL5 63 _ _ rfl (by rfl)) ?_
    rw [ex_stur64 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [eo0]; exact o0.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [eo0]
    intro hCL6; simp only [mkS_mem] at hCL6
    have hm6 := o0.2
    generalize m5.write64 (g.op + BitVec.ofNat 64 (k + 16 * j)) (in0 ^^^ ek0) = m6
      at hm6 hCL6 ⊢
    -- ldur x0, [x19, #-8]
    have ri := Run.Mem.rdIn hm6 h (by omega) (k + 16 * j + 8) 8 (Nat.le_refl _) (by omega)
    have vi8 : unpack64 (m6.read64 (g.ip + BitVec.ofNat 64 (k + 16 * j + 8) + BitVec.ofNat 64 0)) =
        sl g.x (k + 16 * j + 8) 8 := by
      rw [unpack64_read64 ri 0
        (by rw [sl_length _ _ _ (show k + 16 * j + 8 + 8 ≤ g.N by omega)] <;> omega)]
      simp [sl, List.take_take]
    have ea8 : g.ip + BitVec.ofNat 64 (k + 16 * j + 16) + 0xfffffffffffffff8#64 =
        g.ip + BitVec.ofNat 64 (k + 16 * j + 8) + BitVec.ofNat 64 0 := by
      rw [back8]; exact (BitVec.add_zero _).symm
    refine Reach.mk hrun4 (f_dC hP hCL6 64 _ _ rfl (by rfl)) ?_
    rw [ex_ldur64 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [ea8]; exact canRead_slice ri 0 8 (by
        rw [sl_length _ _ _ (show k + 16 * j + 8 + 8 ≤ g.N by omega)] <;> omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [ea8]
    generalize m6.read64 (g.ip + BitVec.ofNat 64 (k + 16 * j + 8) + BitVec.ofNat 64 0) = in8
      at vi8 ⊢
    have rc := Run.Mem.rdC hm6
    have e24 : g.c + 0x18#64 = g.c + BitVec.ofNat 64 (16 + 8) := rfl
    have ve8 := Ek_read rc hC5.len hEK 8 (by omega)
    refine Reach.mk hrun4 (f_dC hP hCL6 65 _ _ rfl (by rfl)) ?_
    rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, hr4.x27]
      rw [e24]; exact canRead_slice rc 24 8 (by rw [hC5.len]; omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr4.x27]
    rw [e24]
    generalize m6.read64 (g.c + BitVec.ofNat 64 (16 + 8)) = ek8 at ve8 ⊢
    refine Reach.mk hrun4 (f_dC hP hCL6 66 _ _ rfl (by rfl)) ?_
    rw [ex_eor64 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have x8 := h.xor8 (k + 16 * j) 8 alj hkj (Or.inr rfl) in8 ek8 vi8 ve8
    have o8 := Run.Mem.out64 hm6 h (show k + 16 * j + 8 + 8 ≤ g.N by omega) _ x8
    have eo8 : g.op + BitVec.ofNat 64 (k + 16 * j + 16) + 0xfffffffffffffff8#64 =
        g.op + BitVec.ofNat 64 (k + 16 * j + 8) := back8 _ _
    refine Reach.mkC hrun4 hCL6 (f_dC hP hCL6 67 _ _ rfl (by rfl)) ?_
    rw [ex_stur64 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [eo8]; exact o8.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [eo8]
    intro hCL7; simp only [mkS_mem] at hCL7
    have hm7 := o8.2
    generalize m6.write64 (g.op + BitVec.ofNat 64 (k + 16 * j + 8)) (in8 ^^^ ek8) = m7
      at hm7 hCL7 ⊢
    rw [show k + 16 * j + 8 + 8 = k + 16 * (j + 1) by omega] at hm7
    refine Reach.mk hrun4 (f_dC hP hCL7 68 _ _ rfl (by rfl)) ?_
    rw [A.ex_cmp_shift _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k28]
    refine Reach.mk hrun4 (f_dC hP hCL7 69 _ _ rfl (by rfl)) ?_
    rw [ex_bcond, ne_cmp]
    have ecmp : decide (g.ip + BitVec.ofNat 64 (k + 16 * j + 16) ≠
        g.ip + BitVec.ofNat 64 (k + 3072)) = decide (j + 1 ≠ 192) := by
      apply decide_eq_decide.mpr
      rw [Ne, Ne, BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ecmp]
    by_cases hlast : j + 1 = 192
    · rw [if_neg (by simp [hlast]), pc4]
      rw [show k + 16 * (j + 1) = k + 3072 by omega] at hm7
      rw [show g.off + k + 16 * (j + 1) = g.off + k + 3072 by omega] at hC5
      refine K sf _ _ m7 v4 cbx5 hrun4 ?_ hv4 hCL7 ?_ ?_ ?_ ?_ ?_ hC5 hm7
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr4.x27,
            hr4.x20, hr4.x21]
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, k22,
        k23, k26, k28]
    · rw [if_pos (by simp [hlast]), A.br_to _ _ _ 61184 (by rfl)]
      refine ih (j + 1) (by omega) (by omega) sf _ _ m7 v4 cbx5 hrun4 ?_ hv4 hCL7 ?_ ?_ ?_ ?_
        ?_ ?_ ?_ hC5 hm7
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr4.x27,
            hr4.x20, hr4.x21]
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, k22,
        k23, k24, k26, k28, trunc32_zext]
      all_goals first
        | rfl
        | (rw [show k + 16 * (j + 1) = k + 16 * j + 16 by omega])
        | (rw [show 1 + (g.off + k) / 16 + (j + 1) = 1 + (g.off + k) / 16 + j + 1 by omega])

/-- The loop over the chunks (from `61144`). -/
theorem chunks (h : Hyp cpu g) (hF : g.F = 144) :
    ∀ (rem k : Nat) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (cbx ls : List (BitVec 8)),
      k + rem = g.N → 3072 ≤ rem → (g.off + k) % 16 = 0 →
      sb.status = .Running → g.Regs r → g.VK v → (P g.pl g.ex).CodeLoaded m →
      r 28#5 = g.ip + BitVec.ofNat 64 (k + 3072) → r 22#5 = g.c + 16#64 →
      r 23#5 = BitVec.ofNat 64 rem → r 26#5 = g.op + BitVec.ofNat 64 k →
      ls.length = 40 → sl ls 0 4 = leBytes 4 0#32 →
      sl ls 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + k) / 16)) →
      sl ls 8 8 = unpack64 (g.c + 96#64) → sl ls 16 8 = unpack64 (g.c + 64#64) →
      g.Ctx cbx (g.off + k) 0 (g.C ++ g.x.take k) → Mem g k m cbx ls →
      Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61144) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro k sb r ps m v cbx ls hk hrem hal hrun hr hv hCL h28 h22 h23 h26 hls s0 s4 s8 s16 hC hm
    have hP := placeable h.env
    have hTal := h.Tal
    have hN64 : g.N < 2 ^ 63 := by have := h.lim; omega
    have rl := Run.Mem.rdL hm
    have e70 : g.T + 0x70#64 + 8#64 = g.T + 104#64 + BitVec.ofNat 64 16 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    refine Reach.mk hrun (f_dC hP hCL 40 61144 _ rfl (by rfl)) ?_
    rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal
      (by rw [t70]; exact canRead_slice rl 8 8 (by omega))
      (by rw [e70]; exact canRead_slice rl 16 8 (by omega)), e70, t70,
      read64_val rl 8 (by omega) _ s8, read64_val rl 16 (by omega) _ s16, pc4]
    refine Reach.mk hrun (f_dC hP hCL 41 _ _ rfl (by rfl)) ?_
    rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h28]
    have es : g.ip + BitVec.ofNat 64 (k + 3072) - (0xc00#12).zeroExtend 64 =
        g.ip + BitVec.ofNat 64 k := by
      rw [show ((0xc00#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 3072 from rfl,
        ← add_add_ofNat, BitVec.add_sub_cancel]
    rw [es]
    have rc := Run.Mem.rdC hm
    have e360 : g.c + 0x168#64 = g.c + BitVec.ofNat 64 360 := rfl
    refine Reach.mk hrun (f_dC hP hCL 42 _ _ rfl (by rfl)) ?_
    rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
      rw [e360]; exact canRead_slice rc 360 8 (by rw [hC.len]; omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
    rw [e360, read64_val rc 360 (by rw [hC.len]; omega) _ (hC.fnH h)]
    refine Reach.mk hrun (f_dC hP hCL 43 _ _ rfl (by rfl)) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    refine Reach.mk hrun (f_dC hP hCL 44 _ _ rfl (by rfl)) ?_
    rw [ex_movz64 _ (by decide), pc4]
    refine Reach.mk hrun (f_dC hP hCL 45 _ _ rfl (by rfl)) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
    refine Reach.mk hrun (f_dC hP hCL 46 _ _ rfl (by rfl)) ?_
    rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    refine Run.Mem.ghashIn hm h 3072 (by omega) (by omega) (by omega) rfl ?_ ?_ ?_ ?_ hrun
      hTal hCL hC.len (hC.htab h) (fun sf hret hm2 => ?_)
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    obtain ⟨es, kept, vk⟩ := after_call (g := g) hret
    refine Reach.congr es ?_
    have hCL2 := hret.code
    have hrun2 := hret.running
    have hv2 := vk hv
    generalize sf.mem = m2 at hm2 hCL2 ⊢
    generalize sf.vregs.regs = v2 at hv2 ⊢
    generalize sf.pstate = ps2
    have k19 : sf.regs.regs 19#5 = g.ip + BitVec.ofNat 64 k := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have k22 : sf.regs.regs 22#5 = g.c + 16#64 := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]
    have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 rem := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    have k25 : sf.regs.regs 25#5 = g.op + BitVec.ofNat 64 k := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have k26 : sf.regs.regs 26#5 = g.op + BitVec.ofNat 64 k := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
    have k28 : sf.regs.regs 28#5 = g.ip + BitVec.ofNat 64 (k + 3072) := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h28]
    have hr2 : g.Regs sf.regs.regs := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide)] <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27, hr.x20,
          hr.x21]
    generalize sf.regs.regs = r2 at k19 k22 k23 k25 k26 k28 hr2 ⊢
    have hC2 := hC.xi (ghashFrom g.H (sl cbx 64 16) (sl g.x k 3072)) (ghashFrom_length _ _ _)
      (T' := g.C ++ g.x.take (k + 3072)) (μ' := 0) (by
        rw [← take_ext]
        exact PG_blocks (by rw [sl_length _ _ _ (show k + 3072 ≤ g.N by omega)]) hC.gh)
    generalize splice cbx 64 (ghashFrom g.H (sl cbx 64 16) (sl g.x k 3072)) = cbx2
      at hm2 hC2
    have rl := Run.Mem.rdL hm2
    refine Reach.mk hrun2 (f_dC hP hCL2 47 _ _ rfl (by rfl)) ?_
    rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t6c]; exact canRead_slice rl 4 4 (by omega)),
      t6c, read32_val rl 4 (by omega) _ s4, pc4]
    refine Reach.mk hrun2 (f_dC hP hCL2 48 _ _ rfl (by rfl)) ?_
    rw [ex_nop, pc4]
    refine Reach.mk hrun2 (f_dC hP hCL2 49 _ _ rfl (by rfl)) ?_
    rw [ex_nop, pc4]
    refine chunk_inner h k rem hk hrem hal ls hls ?_ 192 0 (by omega) (by omega) sf _ _ m2 v2
      cbx2 hrun2 ?_ hv2 hCL2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hC2.move _ (by omega) (by omega))
      (by rw [Nat.mul_zero, Nat.add_zero]; exact hm2)
    rotate_left
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr2.x27,
          hr2.x20, hr2.x21]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19, Nat.mul_zero,
        Nat.add_zero]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k25, Nat.mul_zero,
        Nat.add_zero]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext,
        Nat.add_zero]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k28]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k22]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k23]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k26]
    -- the end of the chunk
    clear hm2 hC2 rl
    intro sb r ps m v cbx hrun hr hv hCL h7 h28 h22 h23 h26 hC hm
    have rl := Run.Mem.rdL hm
    refine Reach.mk hrun (f_dC hP hCL 70 61264 _ rfl (by rfl)) ?_
    rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t6c]; exact canRead_slice rl 4 4 (by omega)),
      t6c, read32_val rl 4 (by omega) _ s4, pc4]
    refine Reach.mk hrun (f_dC hP hCL 71 _ _ rfl (by rfl)) ?_
    rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    have es1 : BitVec.ofNat 64 rem - (0xc00#12).zeroExtend 64 = BitVec.ofNat 64 (rem - 3072) := by
      rw [show ((0xc00#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 3072 from rfl,
        ← BitVec.ofNat_sub_ofNat_of_le rem 3072 (by omega) hrem]
    rw [es1]
    refine Reach.mk hrun (f_dC hP hCL 72 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
    rw [show g.op + BitVec.ofNat 64 k + (0xc00#12).zeroExtend 64 =
      g.op + BitVec.ofNat 64 (k + 3072) from add_add_ofNat g.op k 3072]
    refine Reach.mk hrun (f_dC hP hCL 73 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h28]
    rw [show g.ip + BitVec.ofNat 64 (k + 3072) + (0xc00#12).zeroExtend 64 =
      g.ip + BitVec.ofNat 64 (k + 3072 + 3072) from add_add_ofNat g.ip (k + 3072) 3072]
    refine Reach.mk hrun (f_dC hP hCL 74 _ _ rfl (by rfl)) ?_
    rw [A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    have ec : ctrW g.J (1 + (g.off + k) / 16) + (0x0c0#12).zeroExtend 32 =
        ctrW g.J (1 + (g.off + (k + 3072)) / 16) := by
      rw [show 1 + (g.off + (k + 3072)) / 16 = 1 + (g.off + k) / 16 + 192 by omega,
        ctrW_add g.J (1 + (g.off + k) / 16) 192]
      rfl
    rw [ec]
    have w8 := Run.Mem.l32 hm 4 (by omega) (ctrW g.J (1 + (g.off + (k + 3072)) / 16))
    refine Reach.mkC hrun hCL (f_dC hP hCL 75 _ _ rfl (by rfl)) ?_
    rw [ex_strw_sp _ (by decide) _ hTal (by rw [t6c]; exact w8.1), t6c, pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    intro hCL8; simp only [mkS_mem] at hCL8
    have hm8 := w8.2
    generalize m.write32 (g.T + 104#64 + BitVec.ofNat 64 4)
      (ctrW g.J (1 + (g.off + (k + 3072)) / 16)) = m8 at hm8 hCL8 ⊢
    have lw : (leBytes 4 (ctrW g.J (1 + (g.off + (k + 3072)) / 16))).length = 4 := leBytes_length _ _
    have L : ∃ ls8 : List (BitVec 8), ls8.length = 40 ∧ sl ls8 0 4 = leBytes 4 0#32 ∧
        sl ls8 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + (k + 3072)) / 16)) ∧
        sl ls8 8 8 = unpack64 (g.c + 96#64) ∧ sl ls8 16 8 = unpack64 (g.c + 64#64) ∧
        Mem g (k + 3072) m8 cbx ls8 := by
      refine ⟨_, ?_, ?_, ?_, ?_, ?_, hm8⟩
      · rw [splice_length _ _ _ (by omega), hls]
      · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact s0
      · rw [sl_splice_same _ _ _ _ (by omega) (by omega)]
      · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact s8
      · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact s16
    clear hm8
    obtain ⟨ls8, hls8, t0, t4, t8, t16, hm8⟩ := L
    refine Reach.mk hrun (f_dC hP hCL8 76 _ _ rfl (by rfl)) ?_
    rw [ex_cmp_imm _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    refine Reach.mk hrun (f_dC hP hCL8 77 _ _ rfl (by rfl)) ?_
    rw [ex_bcond, hi_cmp]
    have ecmp : decide (((0xbff#12).zeroExtend 64 : BitVec 64).toNat <
        (BitVec.ofNat 64 (rem - 3072)).toNat) = decide (3072 ≤ rem - 3072) := by
      apply decide_eq_decide.mpr
      rw [show (((0xbff#12).zeroExtend 64 : BitVec 64)).toNat = 3071 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ecmp, show g.off + k + 3072 = g.off + (k + 3072) by omega] at *
    by_cases hmore : 3072 ≤ rem - 3072
    · rw [if_pos (by simpa using hmore), A.br_to _ _ _ 61144 (by rfl)]
      refine ih (rem - 3072) (by omega) (k + 3072) sb _ _ m8 v cbx ls8 (by omega) hmore
        (by omega) hrun ?_ hv hCL8 ?_ ?_ ?_ ?_ hls8 t0 t4 t8 t16 hC hm8
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
            hr.x20, hr.x21]
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]
    · rw [if_neg (by simpa using hmore), pc4]
      refine at_d70 h hF sb _ _ m8 v hrun ?_ hv hCL8 cbx ls8 (k + 3072) (rem - 3072) 0 (by omega)
        (by omega) (by omega) (Or.inl rfl) hls8 t0
        (by rw [t4, show 1 + (g.off + (k + 3072) + 15) / 16 = 1 + (g.off + (k + 3072)) / 16 by
          omega]) ?_ ?_ ?_ hC hm8
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
            hr.x20, hr.x21]
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7]

/-- From `61136`: enter the chunk loop. -/
theorem at_cd0 (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (cbx ls : List (BitVec 8)) (k rem : Nat) (hk : k + rem = g.N) (hrem : 3072 ≤ rem)
    (hal : (g.off + k) % 16 = 0)
    (hls : ls.length = 40) (s0 : sl ls 0 4 = leBytes 4 0#32)
    (s4 : sl ls 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + k) / 16)))
    (s8 : sl ls 8 8 = unpack64 (g.c + 96#64)) (s16 : sl ls 16 8 = unpack64 (g.c + 64#64))
    (h7 : r 7#5 = g.ip + BitVec.ofNat 64 k) (h26 : r 26#5 = g.op + BitVec.ofNat 64 k)
    (h23 : r 23#5 = BitVec.ofNat 64 rem)
    (hC : g.Ctx cbx (g.off + k) 0 (g.C ++ g.x.take k)) (hm : Mem g k m cbx ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61136) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  refine Reach.mk hrun (f_dC hP hCL 38 61136 _ rfl (by rfl)) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [h7]
  rw [show g.ip + BitVec.ofNat 64 k + (0xc00#12).zeroExtend 64 =
    g.ip + BitVec.ofNat 64 (k + 3072) from add_add_ofNat g.ip k 3072]
  refine Reach.mk hrun (f_dC hP hCL 39 _ _ rfl (by rfl)) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [show g.c + (0x010#12).zeroExtend 64 = g.c + 16#64 from rfl]
  refine chunks h hF rem k sb _ _ m v cbx ls hk hrem hal hrun ?_ hv hCL ?_ ?_ ?_ ?_ hls s0 s4 s8
    s16 hC hm
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
        hr.x20, hr.x21]
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23, h26]

/-- From `61112`: the position is block aligned; either nothing is buffered, or the remaining
bytes are fewer than 16 after 16 buffered ones. -/
theorem at_cb8 (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (cbx ls : List (BitVec 8)) (k rem μ : Nat) (hk : k + rem = g.N)
    (hal : (g.off + k) % 16 = 0) (hμ : μ = 0 ∨ (μ = 16 ∧ 1 ≤ rem ∧ rem < 16))
    (hls : ls.length = 40) (hμl : sl ls 0 4 = leBytes 4 (BitVec.ofNat 32 μ))
    (hctr : sl ls 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + k + 15) / 16)))
    (h7 : r 7#5 = g.ip + BitVec.ofNat 64 k) (h26 : r 26#5 = g.op + BitVec.ofNat 64 k)
    (h23 : r 23#5 = BitVec.ofNat 64 rem)
    (hC : g.Ctx cbx (g.off + k) μ (g.C ++ g.x.take k)) (hm : Mem g k m cbx ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61112) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  have hN64 : g.N < 2 ^ 63 := by have := h.lim; omega
  refine Reach.mk hrun (f_dC hP hCL 32 61112 _ rfl (by rfl)) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [hr.x27]
  rw [show g.c + (0x060#12).zeroExtend 64 = g.c + 96#64 from rfl]
  have w1 := Run.Mem.l64 hm 8 (by omega) (g.c + 96#64)
  refine Reach.mkC hrun hCL (f_dC hP hCL 33 _ _ rfl (by rfl)) ?_
  rw [ex_str64_sp _ (by decide) _ hTal (by rw [t70]; exact w1.1), t70, pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  intro hCL1; simp only [mkS_mem] at hCL1
  have hm1 := w1.2
  generalize m.write64 (g.T + 104#64 + BitVec.ofNat 64 8) (g.c + 96#64) = m1 at hm1 hCL1 ⊢
  refine Reach.mk hrun (f_dC hP hCL1 34 _ _ rfl (by rfl)) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [show g.c + (0x040#12).zeroExtend 64 = g.c + 64#64 from rfl]
  have u := fun w : BitVec 64 => unpack64_length w
  have hls1 : (splice ls 8 (unpack64 (g.c + 96#64))).length = 40 := by
    rw [splice_length _ _ _ (by rw [u] <;> omega), hls]
  have w2 := Run.Mem.l64 hm1 16 (by omega) (g.c + 64#64)
  refine Reach.mkC hrun hCL1 (f_dC hP hCL1 35 _ _ rfl (by rfl)) ?_
  rw [ex_str64_sp _ (by decide) _ hTal (by rw [t78]; exact w2.1), t78, pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  intro hCL2; simp only [mkS_mem] at hCL2
  have hm2 := w2.2
  generalize m1.write64 (g.T + 104#64 + BitVec.ofNat 64 16) (g.c + 64#64) = m2 at hm2 hCL2 ⊢
  have L : ∃ ls2 : List (BitVec 8), ls2.length = 40 ∧ sl ls2 0 4 = sl ls 0 4 ∧
      sl ls2 4 4 = sl ls 4 4 ∧ sl ls2 8 8 = unpack64 (g.c + 96#64) ∧
      sl ls2 16 8 = unpack64 (g.c + 64#64) ∧ Mem g k m2 cbx ls2 := by
    refine ⟨_, ?_, ?_, ?_, ?_, ?_, hm2⟩
    · rw [splice_length _ _ _ (by rw [u, hls1]; omega), hls1]
    · rw [sl_splice_ne _ _ _ _ _ (by rw [u, hls1]; omega) (by omega),
        sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)]
    · rw [sl_splice_ne _ _ _ _ _ (by rw [u, hls1]; omega) (by omega),
        sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)]
    · rw [sl_splice_ne _ _ _ _ _ (by rw [u, hls1]; omega) (by omega),
        sl_splice_same _ _ _ _ (by rw [u] <;> omega) (by rw [u] <;> omega)]
    · rw [sl_splice_same _ _ _ _ (by rw [u, hls1]; omega) (by rw [u] <;> omega)]
  clear hm2
  obtain ⟨ls2, hls2, s0, s4, s8, s16, hm2⟩ := L
  refine Reach.mk hrun (f_dC hP hCL2 36 _ _ rfl (by rfl)) ?_
  rw [ex_cmp_imm _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
  refine Reach.mk hrun (f_dC hP hCL2 37 _ _ rfl (by rfl)) ?_
  rw [ex_bcond, ls_cmp]
  have ecmp : decide ((BitVec.ofNat 64 rem).toNat ≤
      ((0xbff#12).zeroExtend 64 : BitVec 64).toNat) = decide (rem < 3072) := by
    apply decide_eq_decide.mpr
    rw [show (((0xbff#12).zeroExtend 64 : BitVec 64)).toNat = 3071 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [ecmp]
  by_cases hs : rem < 3072
  · rw [if_pos (by simpa using hs), A.br_to _ _ _ 61296 (by rfl)]
    refine at_d70 h hF sb _ _ m2 v hrun ?_ hv hCL2 cbx ls2 k rem μ hk hs hal hμ hls2
      (by rw [s0]; exact hμl) (by rw [s4]; exact hctr) ?_ ?_ ?_ hC hm2
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
          hr.x20, hr.x21]
    all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7, h26, h23]
  · rw [if_neg (by simpa using hs), pc4]
    have μ0 : μ = 0 := by omega
    subst μ0
    refine at_cd0 h hF sb _ _ m2 v hrun ?_ hv hCL2 cbx ls2 k rem hk (by omega) hal hls2
      (by rw [s0]; exact hμl)
      (by rw [s4, hctr, show 1 + (g.off + k + 15) / 16 = 1 + (g.off + k) / 16 by omega])
      s8 s16 ?_ ?_ ?_ hC hm2
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
          hr.x20, hr.x21]
    all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7, h26, h23]

end AesGcm128.D.Dec

end
end

section
section
/-! # `gcmCtx`: the context bytes in and out, and their `Range` from `within` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197

/-- The `Range` of the context from `within`. -/
theorem rng_gcmCtx {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {m : Memory} {F : SepProp} (h : m ⊨ UserSpace.within (gcmCtx Rep cfg pl c kp st) ∗ F) :
    UserSpace.Range c 448 := by
  unfold gcmCtx at h
  obtain ⟨cb, h⟩ := within_exists h
  have h2 := within_split' h
  obtain ⟨hp, _⟩ := within_pure (Satisfies.of_eq h2 rfl)
  have h3 := rng_bytes (F := UserSpace.within ⌜cb.length = 448 ∧ Rep cfg pl c kp cb st⌝ ∗ F) (Satisfies.of_eq h2 (by ac_rfl))
    (by rw [hp.1]; omega)
  rwa [hp.1] at h3


/-- At an entry whose precondition is `⌜p⌝ ∗ gcmCtx ∗ Y` (and `roData`): the `Range` of the context, the bound of the
read-only data, and `within Y`. -/
theorem split_ctx_pre {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {p : Prop} {Y R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within ((⌜p⌝ ∗ gcmCtx Rep cfg pl c kp st ∗ Y) ∗ roData pl) ∗ R) :
    UserSpace.Range c 448 ∧ Bnd (roData pl) ∧ ∃ R' : SepProp, m ⊨ UserSpace.within Y ∗ R' := by
  have s1 := within_split' h
  have s2 := within_split' (Satisfies.of_eq s1 (by ac_rfl) :
    m ⊨ UserSpace.within (⌜p⌝ ∗ gcmCtx Rep cfg pl c kp st ∗ Y) ∗
      (UserSpace.within (roData pl) ∗ R))
  have s3 := within_split' (Satisfies.of_eq s2 (by ac_rfl) :
    m ⊨ UserSpace.within (gcmCtx Rep cfg pl c kp st ∗ Y) ∗
      (UserSpace.within ⌜p⌝ ∗ UserSpace.within (roData pl) ∗ R))
  exact ⟨rng_gcmCtx (F := R ∗ UserSpace.within Y ∗ UserSpace.within (roData pl) ∗ UserSpace.within ⌜p⌝)
    (Satisfies.of_eq s3 (by ac_rfl)),
    bnd_roData (F := UserSpace.within (⌜p⌝ ∗ gcmCtx Rep cfg pl c kp st ∗ Y) ∗ R)
      (Satisfies.of_eq s1 (by ac_rfl)),
    UserSpace.within ⌜p⌝ ∗ UserSpace.within (roData pl) ∗ R ∗ UserSpace.within (gcmCtx Rep cfg pl c kp st),
    Satisfies.of_eq s3 (by ac_rfl)⟩

end AesGcmAll128.B

end
end

section
section
/-! # Facts used at the entry and in the first partial block -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000

namespace AesGcm128.D

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem uAt4_inj (l : List (BitVec 8)) (hl : l.length = 4) (v : BitVec 32)
    (h : uAt 4 l 0 = v.toNat) : l = leBytes 4 v := by
  match l, hl with
  | [a, b, c, d], _ =>
    have e : leBytes 4 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
        v.extractLsb' 24 8] := by simp [leBytes, List.range_succ]
    simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
      List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at h
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hd := d.isLt
    rw [e]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      omega

theorem sl4_of_uAt (bs : List (BitVec 8)) (off n : Nat) (hl : off + 4 ≤ bs.length)
    (h : uAt 4 bs off = n) (hn : n < 2 ^ 32) : sl bs off 4 = leBytes 4 (BitVec.ofNat 32 n) := by
  refine uAt4_inj _ (sl_length _ _ _ hl) _ ?_
  rw [uAt_sl 4 bs off 4 (Nat.le_refl _), h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- The counter word of the counter block. -/
theorem ctr_word (J : BitVec 128) (cbx : List (BitVec 8)) (n : Nat)
    (h : sl cbx 0 16 = bytesOfBlock (incN n J)) :
    sl cbx 12 4 = leBytes 4 (brev32 (ctrW J n)) := by
  have e : sl cbx 12 4 = sl (sl cbx 0 16) 12 4 := by
    rw [sl_sl _ _ _ _ _ (by omega)]
  rw [e, h]
  exact bytesOfBlock_tail _

variable {g : Run}

/-- A context after the pending AAD has been taken care of. -/
theorem Hyp.ctx_aad (h : Hyp cpu g) (hoff : g.off = 0) (hC : g.C = []) (cbx : List (BitVec 8))
    (μ : Nat) (hl : cbx.length = 448)
    (keep : ∀ a n, a + n ≤ 64 ∨ (80 ≤ a ∧ a + n ≤ 380) ∨ (384 ≤ a ∧ a + n ≤ 400) →
      sl cbx a n = sl (cb1 g) a n)
    (hares : uAt 4 cbx 380 = 0)
    (hgh : PG g.H g.A [] (sl cbx 64 16) (sl cbx 400 48) μ) : g.Ctx cbx 0 μ [] := by
  have := h.ctx0 cbx μ g.C hl
    (by rw [keep 0 56 (by omega)]; exact h.cb1_ne 0 56 (by omega))
    (keep 56 8 (by omega))
    (by rw [keep 80 296 (by omega)]; exact h.cb1_ne 80 296 (by omega))
    hares
    (by rw [keep 384 16 (by omega)]; exact h.cb1_ne 384 16 (by omega))
    (by rw [hC]; exact hgh)
  rw [hoff, hC] at this
  exact this

/-! ## The entry of the functions: ranges and the frame -/

theorem keyOk_len' (impl : AesImpl) {key ks : List (BitVec 8)} (h : KeyOk impl key ks) :
    ks.length = 244 := by
  cases impl
  · exact h.2.1
  · exact h.2.1

/-- The ranges of the buffers, from `within` at the entry. -/
theorem io_ranges {io : Option Bool} {ip op : BitVec 64} {x o : List (BitVec 8)} {F : SepProp}
    {m : Memory} (holen : o.length = x.length)
    (h : m ⊨ UserSpace.within (ioPre io ip op x o) ∗ F) :
    0 < x.length → UserSpace.Range ip x.length ∧ UserSpace.Range op x.length := by
  intro hx
  cases io with
  | none =>
    simp only [ioPre] at h
    have h2 := within_split' h
    have hp := within_pure (Satisfies.of_eq h2 (by rfl) :
      m ⊨ UserSpace.within ⌜ip = op⌝ ∗ (UserSpace.within (ip ↦ₛ x) ∗ F))
    have r := rng_bytes (F := F) (Satisfies.of_eq hp.2 (by rfl)) hx
    rw [← hp.1]
    exact ⟨r, r⟩
  | some ro =>
    simp only [ioPre] at h
    have h2 := within_split' h
    exact ⟨rng_bytesIn (F := UserSpace.within (op ↦ₛ o) ∗ F) h2 hx,
      by
        have := rng_bytes (F := UserSpace.within (bytesIn ro ip x) ∗ F)
          (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ UserSpace.within (op ↦ₛ o) ∗
            (UserSpace.within (bytesIn ro ip x) ∗ F)) (by omega)
        rwa [holen] at this⟩

/-- The frame of the function and 80 spare bytes below it. -/
theorem frame_split (s : State) (F : Nat) (hF : F < 2 ^ 32) :
    stackFrame s (F + 80) ⊢ memRegion (s.sp - BitVec.ofNat 64 F - BitVec.ofNat 64 80) 80 ∗
      memRegion (s.sp - BitVec.ofNat 64 F) F := by
  have e1 : s.sp - BitVec.ofNat 64 F - BitVec.ofNat 64 80 = s.sp - BitVec.ofNat 64 (F + 80) := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add]
  have e2 : s.sp - BitVec.ofNat 64 F = s.sp - BitVec.ofNat 64 (F + 80) + BitVec.ofNat 64 80 := by
    rw [← e1, BitVec.sub_add_cancel]
  have := memRegion_split (s.sp - BitVec.ofNat 64 (F + 80)) 80 F (by omega)
  unfold stackFrame
  rw [e1, e2]
  rw [Nat.add_comm 80 F] at this
  exact this

end AesGcm128.D

end
end

section
section
/-! # `CRYPTO_gcm128_decrypt`: the first partial block and the pending bytes -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.D.Dec

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

variable {g : Run}

attribute [local irreducible] AesGcm128.D.ctrW AesGcm128.D.brev32 AesGcmDebian.incN

/-- The loop that completes the block begun by an earlier call (from `61016`), `i` bytes done. -/
theorem head_loop (h : Hyp cpu g) (hF : g.F = 144) (m0 : Nat) (hm0 : m0 < 32)
    (hm1 : m0 % 16 = g.off % 16) (hoff : g.off % 16 ≠ 0) :
    ∀ (n i : Nat), i + n = g.N → 1 ≤ n → (g.off + i) % 16 ≠ 0 → m0 + i < m0 - m0 % 16 + 16 →
      ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (cbx ls : List (BitVec 8)),
      sb.status = .Running → g.Regs r → g.VK v → (P g.pl g.ex).CodeLoaded m →
      (r 3#5).truncate 32 = BitVec.ofNat 32 (m0 + i) →
      r 7#5 = g.ip + BitVec.ofNat 64 i → r 26#5 = g.op + BitVec.ofNat 64 i →
      r 23#5 = BitVec.ofNat 64 n → ls.length = 40 →
      sl ls 0 4 = leBytes 4 (BitVec.ofNat 32 ((m0 + i) % 16)) →
      sl ls 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + 15) / 16)) →
      g.Ctx cbx (g.off + i) (m0 + i) (g.C ++ g.x.take i) → Mem g i m cbx ls →
      Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61016) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  intro n
  induction n with
  | zero => intro i _ h1; omega
  | succ n ih =>
    intro i hin _ hnz hlt sb r ps m v cbx ls hrun hr hv hCL h3 h7 h26 h23 hls s0 s4 hC hm
    have hP := placeable h.env
    have hTal := h.Tal
    have hN64 : g.N < 2 ^ 63 := by have := h.lim; omega
    have hi : i < g.N := by omega
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = m0 + i := ⟨_, rfl⟩
    rw [← hμ] at h3 s0 hC hlt
    have hμ32 : μ < 32 := by omega
    obtain ⟨j, hj⟩ : ∃ j, j = μ % 16 := ⟨_, rfl⟩
    rw [← hj] at s0
    have hjo : j = (g.off + i) % 16 := by omega
    have rl := Run.Mem.rdL hm
    refine Reach.mk hrun (f_dC hP hCL 8 61016 _ rfl (by rfl)) ?_
    rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t68]; exact canRead_slice rl 0 4 (by omega)),
      t68, read32_val rl 0 (by omega) _ s0, pc4]
    refine Reach.mk hrun (f_dC hP hCL 9 _ _ rfl (by rfl)) ?_
    rw [A.ex_add_uxtw _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27, h3]
    have eμ : (BitVec.ofNat 32 μ).zeroExtend 64 = BitVec.ofNat 64 μ := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
      omega
    have ej : (BitVec.ofNat 32 j).zeroExtend 64 = BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
      omega
    rw [eμ]
    -- ldrb w0, [x7], #1
    have rin := Run.Mem.rdIn hm h (by omega) i 1 (Nat.le_refl _) (by omega)
    have lin : (sl g.x i 1).length = 1 := sl_length _ _ _ (show i + 1 ≤ g.N by omega)
    have ea : g.ip + BitVec.ofNat 64 i = g.ip + BitVec.ofNat 64 i + BitVec.ofNat 64 0 :=
      (BitVec.add_zero _).symm
    have vin : m.read8 (g.ip + BitVec.ofNat 64 i + BitVec.ofNat 64 0) =
        g.x[i]'(show i < g.N from hi) := by
      rw [read8_of rin 0 (by omega)]
      simp [sl]
    refine Reach.mk hrun (f_dC hP hCL 10 _ _ rfl (by rfl)) ?_
    rw [A.ex_ldrb_post1 _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7]
      rw [ea]; exact canRead_slice rin 0 1 (by omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7]
    rw [show m.read8 (g.ip + BitVec.ofNat 64 i) = g.x[i]'(show i < g.N from hi) by rw [ea]; exact vin,
      show g.ip + BitVec.ofNat 64 i + 0x0000000000000001#64 = g.ip + BitVec.ofNat 64 (i + 1) from
        add_add_ofNat g.ip i 1]
    refine Reach.mk hrun (f_dC hP hCL 11 _ _ rfl (by rfl)) ?_
    rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    have es : BitVec.ofNat 64 (n + 1) - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
    rw [es]
    refine Reach.mk hrun (f_dC hP hCL 12 _ _ rfl (by rfl)) ?_
    rw [A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    rw [show BitVec.ofNat 32 j + (0x001#12).zeroExtend 32 = BitVec.ofNat 32 (j + 1) by
      rw [BitVec.ofNat_add]; rfl]
    refine Reach.mk hrun (f_dC hP hCL 13 _ _ rfl (by rfl)) ?_
    rw [A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h3]
    rw [show BitVec.ofNat 32 μ + (0x001#12).zeroExtend 32 = BitVec.ofNat 32 (μ + 1) by
      rw [BitVec.ofNat_add]; rfl]
    refine Reach.mk hrun (f_dC hP hCL 14 _ _ rfl (by rfl)) ?_
    rw [A.ex_add_uxtw _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
      trunc32_zext]
    rw [ej]
    -- strb w0, [x1, #400]
    have w1 := Run.Mem.c8 hm (400 + μ) (by rw [hC.len]; omega) (g.x[i]'(show i < g.N from hi))
    have e1 : g.c + BitVec.ofNat 64 μ + 0x190#64 = g.c + BitVec.ofNat 64 (400 + μ) := by
      rw [show (0x190#64 : BitVec 64) = BitVec.ofNat 64 400 from rfl, add_add_ofNat, Nat.add_comm]
    refine Reach.mkC hrun hCL (f_dC hP hCL 15 _ _ rfl (by rfl)) ?_
    rw [ex_strb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [e1]; exact w1.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc_zext8]
    rw [e1]
    intro hCL1; simp only [mkS_mem] at hCL1
    have hm1 := w1.2
    generalize m.write8 (g.c + BitVec.ofNat 64 (400 + μ)) (g.x[i]'(show i < g.N from hi)) = m1
      at hm1 hCL1 ⊢
    have hC1 := hC.xn (by omega) (g.x[i]'(show i < g.N from hi))
    have hEK1 : sl (cbx.set (400 + μ) (g.x[i]'(show i < g.N from hi))) 16 16 =
        g.E ((g.off + i) / 16 + 1) := by
      have : sl (cbx.set (400 + μ) (g.x[i]'(show i < g.N from hi))) 16 16 = sl cbx 16 16 := by
        unfold sl
        rw [List.drop_set, if_neg (by omega), List.take_set_of_le (by omega)]
      rw [this, hC.ek hnz, show (g.off + i + 15) / 16 = (g.off + i) / 16 + 1 by omega]
    generalize cbx.set (400 + μ) (g.x[i]'(show i < g.N from hi)) = cbx1 at hm1 hC1 hEK1
    -- ands w4, w24, #15
    obtain ⟨j', hj'⟩ : ∃ j', j' = (j + 1) % 16 := ⟨_, rfl⟩
    have eand : BitVec.ofNat 32 (j + 1) &&& (0x0000000f0000000f#64).truncate 32 =
        BitVec.ofNat 32 j' := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show ((0x0000000f0000000f#64).truncate 32 : BitVec 32).toNat =
        2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat]
      omega
    refine Reach.mk hrun (f_dC hP hCL1 16 _ _ rfl (by rfl)) ?_
    rw [A.ex_ands32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    rw [eand]
    have w2 := Run.Mem.l32 hm1 0 (by omega) (BitVec.ofNat 32 j')
    refine Reach.mkC hrun hCL1 (f_dC hP hCL1 17 _ _ rfl (by rfl)) ?_
    rw [ex_strw_sp _ (by decide) _ hTal (by rw [t68]; exact w2.1), t68, pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    intro hCL2; simp only [mkS_mem] at hCL2
    have hm2 := w2.2
    generalize m1.write32 (g.T + 104#64 + BitVec.ofNat 64 0) (BitVec.ofNat 32 j') = m2
      at hm2 hCL2 ⊢
    refine Reach.mk hrun (f_dC hP hCL2 18 _ _ rfl (by rfl)) ?_
    rw [B.ex_ccmp_imm _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    -- ldrb w1, [x2, #16]
    have rc := Run.Mem.rdC hm2
    have ek : g.c + BitVec.ofNat 64 j + 0x10#64 = g.c + BitVec.ofNat 64 (16 + j) := by
      rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat, Nat.add_comm]
    have lE : (g.E ((g.off + i) / 16 + 1)).length = 16 := E_length h.kl _
    have hj16 : j < 16 := by omega
    have vek : m2.read8 (g.c + BitVec.ofNat 64 (16 + j)) =
        (g.E ((g.off + i) / 16 + 1))[j]'(by omega) := by
      rw [read8_of rc (16 + j) (by rw [hC1.len]; omega)]
      have := congrArg (fun l : List (BitVec 8) => l[j]?) hEK1
      simp only [sl, List.getElem?_take, if_pos hj16, List.getElem?_drop] at this
      rw [List.getElem?_eq_getElem (by rw [hC1.len]; omega),
        List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    refine Reach.mk hrun (f_dC hP hCL2 19 _ _ rfl (by rfl)) ?_
    rw [A.ex_ldrb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [ek]; exact canRead_slice rc (16 + j) 1 (by rw [hC1.len]; omega)), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [ek, vek]
    refine Reach.mk hrun (f_dC hP hCL2 20 _ _ rfl (by rfl)) ?_
    rw [A.ex_eor32 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have eb : ((((g.x[i]'(show i < g.N from hi)).zeroExtend 64).truncate 32 ^^^
        (((g.E ((g.off + i) / 16 + 1))[j]'(by omega)).zeroExtend 64).truncate 32).zeroExtend
          64).truncate 8 =
        g.x[i]'(show i < g.N from hi) ^^^ (g.E ((g.off + i) / 16 + 1))[j]'(by omega) := by
      apply BitVec.eq_of_getLsbD_eq; intro t ht
      simp [ht, show t < 32 by omega, show t < 64 by omega]
    have ey : [g.x[i]'(show i < g.N from hi) ^^^ (g.E ((g.off + i) / 16 + 1))[j]'(by omega)] =
        sl g.y i 1 := by
      have lty : i < g.y.length := by rw [h.ylen]; exact hi
      have e2 : sl g.y i 1 = [g.y[i]] := by
        unfold sl
        rw [List.drop_eq_getElem_cons lty]; rfl
      rw [e2, ctr_getElem h.kl _ _ _ _ hi]
      unfold ksb
      rw [← hjo, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by
        show j < (g.E ((g.off + i) / 16 + 1)).length; omega)]
      rfl
    have w3 := Run.Mem.out8 hm2 h hi _ ey
    refine Reach.mkC hrun hCL2 (f_dC hP hCL2 21 _ _ rfl (by rfl)) ?_
    rw [ex_strb_post1 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
      exact w3.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
    rw [eb, show g.op + BitVec.ofNat 64 i + 0x0000000000000001#64 = g.op + BitVec.ofNat 64 (i + 1)
      from add_add_ofNat g.op i 1]
    intro hCL3; simp only [mkS_mem] at hCL3
    have hm3 := w3.2
    generalize m2.write8 (g.op + BitVec.ofNat 64 i)
      (g.x[i]'(show i < g.N from hi) ^^^ (g.E ((g.off + i) / 16 + 1))[j]'(by omega)) = m3
      at hm3 hCL3 ⊢
    refine Reach.mk hrun (f_dC hP hCL3 22 _ _ rfl (by rfl)) ?_
    rw [ex_bcond]
    -- the condition: `j' ≠ 0` and bytes remain
    have hj'16 : j' < 16 := by omega
    have z0 : (BitVec.ofNat 32 j' == 0#32) = decide (j' = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      rfl
    have hcond : ∀ q : PState, q.z = decide (j' = 0) →
        ConditionHolds .NE (if ConditionHolds .NE q = true then
          (AddWithCarry64 (BitVec.ofNat 64 n) (~~~((0x00#5).zeroExtend 64)) true).2
          else PState.ofBits4 0x4#4) = decide (j' ≠ 0 ∧ n ≠ 0) := by
      intro q hq
      have ez : ∀ q : PState, ConditionHolds .NE q = !q.z := by
        intro q; simp only [ConditionHolds]
      simp only [ez, hq]
      by_cases h0 : j' = 0
      · simp [h0, PState.ofBits4]
      · rw [decide_eq_false h0]
        simp only [Bool.not_false, if_true, res_eq]
        have : decide (BitVec.ofNat 64 n = (0x00#5).zeroExtend 64) = decide (n = 0) := by
          apply decide_eq_decide.mpr
          rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rfl
        rw [this]
        simp [h0]
    rw [hcond _ z0]
    have hT : g.C ++ g.x.take i ++ [g.x[i]'(show i < g.N from hi)] = g.C ++ g.x.take (i + 1) := by
      rw [List.append_assoc, List.take_append_getElem]
    rw [hT] at hC1
    have hC2 := hC1.move (g.off + (i + 1)) (by omega) (fun _ => hnz)
    have hlsl : (splice ls 0 (leBytes 4 (BitVec.ofNat 32 j'))).length = 40 := by
      rw [splice_length _ _ _ (by rw [leBytes_length]; omega), hls]
    have t0 : sl (splice ls 0 (leBytes 4 (BitVec.ofNat 32 j'))) 0 4 =
        leBytes 4 (BitVec.ofNat 32 j') := by
      rw [sl_splice_same _ _ _ _ (by rw [leBytes_length]; omega) (by rw [leBytes_length])]
    have t4 : sl (splice ls 0 (leBytes 4 (BitVec.ofNat 32 j'))) 4 4 =
        leBytes 4 (ctrW g.J (1 + (g.off + 15) / 16)) := by
      rw [sl_splice_ne _ _ _ _ _ (by rw [leBytes_length]; omega) (by rw [leBytes_length]; omega)]
      exact s4
    generalize splice ls 0 (leBytes 4 (BitVec.ofNat 32 j')) = ls1 at hm3 hlsl t0 t4
    by_cases hmore : j' ≠ 0 ∧ n ≠ 0
    · rw [if_pos (by simpa using hmore), A.br_to _ _ _ 61016 (by rfl)]
      have e1 : (m0 + (i + 1)) % 16 = j' := by omega
      refine ih (i + 1) (by omega) (by omega) (by omega) (by omega) sb _ _ m3 v cbx1 ls1 hrun
        ?_ hv hCL3 ?_ ?_ ?_ ?_ hlsl (by rw [e1]; exact t0) t4
        (by rw [show m0 + (i + 1) = μ + 1 by omega]; exact hC2) hm3
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
            hr.x20, hr.x21]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
        rw [show m0 + (i + 1) = μ + 1 by omega]
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · rw [if_neg (by simpa using hmore), pc4]
      have w4 := Run.Mem.l64 hm3 8 (by omega) (g.ip + BitVec.ofNat 64 (i + 1))
      refine Reach.mkC hrun hCL3 (f_dC hP hCL3 23 _ _ rfl (by rfl)) ?_
      rw [ex_str64_sp _ (by decide) _ hTal (by rw [t70]; exact w4.1), t70, pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      intro hCL4; simp only [mkS_mem] at hCL4
      have hm4 := w4.2
      generalize m3.write64 (g.T + 104#64 + BitVec.ofNat 64 8) (g.ip + BitVec.ofNat 64 (i + 1)) = m4
        at hm4 hCL4 ⊢
      have u := fun w : BitVec 64 => unpack64_length w
      have L : ∃ ls4 : List (BitVec 8), ls4.length = 40 ∧ sl ls4 0 4 = sl ls1 0 4 ∧
          sl ls4 4 4 = sl ls1 4 4 ∧ sl ls4 8 8 = unpack64 (g.ip + BitVec.ofNat 64 (i + 1)) ∧
          Mem g (i + 1) m4 cbx1 ls4 := by
        refine ⟨_, ?_, ?_, ?_, ?_, hm4⟩
        · rw [splice_length _ _ _ (by rw [u] <;> omega), hlsl]
        · exact sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)
        · exact sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)
        · rw [sl_splice_same _ _ _ _ (by rw [u] <;> omega) (by rw [u] <;> omega)]
      clear hm4
      obtain ⟨ls4, hls4, v0, v4, v8, hm4⟩ := L
      refine Reach.mk hrun (f_dC hP hCL4 24 _ _ rfl (by rfl)) ?_
      rw [A.ex_mov32 _ _ (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
      refine Reach.mk hrun (f_dC hP hCL4 25 _ _ rfl (by rfl)) ?_
      rw [B.ex_cbnz32' _ (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
      by_cases hz : j' = 0
      swap
      · have nz : BitVec.ofNat 32 j' ≠ 0#32 := by
          intro e
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          exact hz this
        rw [if_neg nz, A.br_to _ _ _ 61432 (by rfl)]
        have n0 : n = 0 := by
          by_cases e : n = 0
          · exact e
          · exact absurd ⟨hz, e⟩ hmore
        have iN : i + 1 = g.N := by omega
        rw [iN] at hm4
        rw [show g.off + (i + 1) = g.off + g.N by omega,
          show g.x.take (i + 1) = g.x from
            List.take_of_length_le (show g.N ≤ i + 1 by omega)] at hC2
        refine at_df8 h hF sb _ _ m4 v hrun ?_ hv hCL4 cbx1 ls4 (μ + 1) hls4 hC2 ?_
          (by omega) (by omega) (by omega) hm4
        · refine ⟨?_, ?_, ?_⟩ <;>
            simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
              hr.x20, hr.x21]
        · simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
      · subst hz
        rw [if_pos rfl, pc4]
        have μ16 : (μ + 1) % 16 = 0 := by omega
        have rc := Run.Mem.rdC hm4
        have e360 : g.c + 0x168#64 = g.c + BitVec.ofNat 64 360 := rfl
        refine Reach.mk hrun (f_dC hP hCL4 26 _ _ rfl (by rfl)) ?_
        rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
          simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
          rw [e360]; exact canRead_slice rc 360 8 (by rw [hC2.len]; omega)), pc4]
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
        rw [e360, read64_val rc 360 (by rw [hC2.len]; omega) _ (hC2.fnH h)]
        refine Reach.mk hrun (f_dC hP hCL4 27 _ _ rfl (by rfl)) ?_
        rw [ex_add_imm _ _ (by decide) (by decide), pc4]
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
        refine Reach.mk hrun (f_dC hP hCL4 28 _ _ rfl (by rfl)) ?_
        rw [ex_add_imm _ _ (by decide) (by decide), pc4]
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
        refine Reach.mk hrun (f_dC hP hCL4 29 _ _ rfl (by rfl)) ?_
        rw [ex_add_imm _ _ (by decide) (by decide), pc4]
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
        refine Reach.mk hrun (f_dC hP hCL4 30 _ _ rfl (by rfl)) ?_
        rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
        simp (config := { decide := true }) only [upd_apply, if_false, if_true]
        refine Run.Mem.ghashXn hm4 h (μ + 1) (by omega) (by omega) μ16 rfl ?_ ?_ ?_ ?_ hrun
          hTal hCL4 hC2.len (hC2.htab h) (fun sf hret hm5 => ?_)
        · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
          rfl
        · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
          rfl
        · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
          rfl
        · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h3]
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        obtain ⟨es, kept, vk⟩ := after_call (g := g) hret
        refine Reach.congr es ?_
        have hCL5 := hret.code
        have hrun5 := hret.running
        have hv5 := vk hv
        generalize sf.mem = m5 at hm5 hCL5 ⊢
        generalize sf.vregs.regs = v5 at hv5 ⊢
        generalize sf.pstate = ps5
        have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 n := by
          rw [kept _ (by decide) (by decide)]
          simp (config := { decide := true }) only [upd_apply, if_false, if_true]
        have k26 : sf.regs.regs 26#5 = g.op + BitVec.ofNat 64 (i + 1) := by
          rw [kept _ (by decide) (by decide)]
          simp (config := { decide := true }) only [upd_apply, if_false, if_true]
        have hr5 : g.Regs sf.regs.regs := by
          refine ⟨?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide)] <;>
            simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
              hr.x20, hr.x21]
        generalize sf.regs.regs = r5 at k23 k26 hr5 ⊢
        have lb : (sl cbx1 400 48).length = 48 := sl_length _ _ _ (by rw [hC2.len])
        have etake : sl cbx1 400 (μ + 1) = (sl cbx1 400 48).take (μ + 1) := by
          show _ = ((cbx1.drop 400).take 48).take (μ + 1)
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hC5 := hC2.xi (ghashFrom g.H (sl cbx1 64 16) (sl cbx1 400 (μ + 1)))
          (ghashFrom_length _ _ _) (T' := g.C ++ g.x.take (i + 1)) (μ' := 0) (by
            rw [etake]
            exact PG_flush μ16 (by omega) hC2.gh)
        generalize splice cbx1 64 (ghashFrom g.H (sl cbx1 64 16) (sl cbx1 400 (μ + 1))) = cbx5
          at hm5 hC5
        have rl := Run.Mem.rdL hm5
        refine Reach.mk hrun5 (f_dC hP hCL5 31 _ _ rfl (by rfl)) ?_
        rw [ex_ldr64_sp _ (by decide) _ hTal (by rw [t70]; exact canRead_slice rl 8 8 (by omega)),
          t70, read64_val rl 8 (by omega) _ v8, pc4]
        have bnd : i + g.off % 16 < 16 := by omega
        have bnd2 : (g.off + (i + 1)) % 16 = 0 := by omega
        refine at_cb8 h hF sf _ _ m5 v5 hrun5 ?_ hv5 hCL5 cbx5 ls4 (i + 1) n 0 (by omega)
          (by omega) (Or.inl rfl) hls4 (by rw [v0]; exact t0)
          (by rw [v4, t4, show (g.off + (i + 1) + 15) / 16 = (g.off + 15) / 16 by omega])
          ?_ ?_ ?_ hC5 hm5
        · refine ⟨?_, ?_, ?_⟩ <;>
            simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr5.x27,
              hr5.x20, hr5.x21]
        all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, k23, k26]

end AesGcm128.D.Dec

end
end

section
section
/-! # `CRYPTO_gcm128_decrypt` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.defProp false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.D.Dec

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197 AesGcmAll128.B
open AesGcmAll128
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

variable {g : Run}

attribute [local irreducible] AesGcm128.D.ctrW AesGcm128.D.brev32 AesGcmDebian.incN

/-- From `61696`: nothing processed yet; `w0 = 1` iff 16 bytes are pending in `Xn`. -/
theorem at_f00 (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (cbx ls : List (BitVec 8)) (flag : Bool) (μ : Nat)
    (hμ : μ = if flag = true then 16 else 0) (hflag : flag = true → 1 ≤ g.N)
    (hal : g.off % 16 = 0)
    (h0 : (r 0#5).truncate 32 = if flag = true then 1#32 else 0#32)
    (hls : ls.length = 40) (hμl : sl ls 0 4 = leBytes 4 (BitVec.ofNat 32 μ))
    (hctr : sl ls 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + 15) / 16)))
    (h7 : r 7#5 = g.ip) (h26 : r 26#5 = g.op) (h23 : r 23#5 = BitVec.ofNat 64 g.N)
    (hC : g.Ctx cbx g.off μ g.C) (hm : Mem g 0 m cbx ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61696) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  have hN64 : g.N < 2 ^ 63 := by have := h.lim; omega
  have e7 : g.ip = g.ip + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have e26 : g.op = g.op + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have t0 : g.x.take 0 = [] := List.take_zero
  have hC0 : g.Ctx cbx (g.off + 0) μ (g.C ++ g.x.take 0) := by
    rw [Nat.add_zero, t0, List.append_nil]; exact hC
  refine Reach.mk hrun (f_dF hP hCL 10 61696 _ rfl (by rfl)) ?_
  rw [B.ex_cmp32_imm _ (by decide), pc4, h0]
  refine Reach.mk hrun (f_dF hP hCL 11 _ _ rfl (by rfl)) ?_
  rw [B.ex_ccmp_imm _ (by decide), pc4, h23]
  refine Reach.mk hrun (f_dF hP hCL 12 _ _ rfl (by rfl)) ?_
  rw [ex_bcond]
  have cond : ConditionHolds .LS
      (if ConditionHolds .NE
          (AddWithCarry32 (if flag = true then 1#32 else 0#32)
            (~~~(((0x000#12).zeroExtend 64).truncate 32)) true).2 = true then
        (AddWithCarry64 (BitVec.ofNat 64 g.N) (~~~((0x0f#5).zeroExtend 64)) true).2
        else PState.ofBits4 0x0#4) = decide (flag = false ∨ g.N ≤ 15) := by
    cases flag with
    | false =>
      have a : ConditionHolds .NE (AddWithCarry32 (if false = true then 1#32 else 0#32)
          (~~~(((0x000#12).zeroExtend 64).truncate 32)) true).2 = false := by decide
      rw [a]
      simp only [Bool.false_eq_true, if_false, true_or, decide_true]
      decide
    | true =>
      have a : ConditionHolds .NE (AddWithCarry32 (if true = true then 1#32 else 0#32)
          (~~~(((0x000#12).zeroExtend 64).truncate 32)) true).2 = true := by decide
      rw [a, if_pos rfl, ls_cmp]
      apply decide_eq_decide.mpr
      rw [show (((0x0f#5).zeroExtend 64 : BitVec 64)).toNat = 15 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      simp
  rw [cond]
  by_cases hs : flag = false ∨ g.N ≤ 15
  · rw [if_pos (by simpa using hs), A.br_to _ _ _ 61112 (by rfl)]
    refine at_cb8 h hF sb _ _ m v hrun hr hv hCL cbx ls 0 g.N μ (by omega) (by omega) ?_ hls
      hμl (by rw [Nat.add_zero]; exact hctr) (by rw [h7]; exact e7) (by rw [h26]; exact e26) h23
      hC0 hm
    cases flag with
    | false => exact Or.inl (by simpa using hμ)
    | true =>
      have := hflag rfl
      refine Or.inr ⟨by simpa using hμ, this, ?_⟩
      rcases hs with e | e
      · exact absurd e (by decide)
      · omega
  · rw [if_neg (by simpa using hs), pc4]
    have fl : flag = true := by
      cases flag with
      | false => exact absurd (Or.inl rfl) hs
      | true => rfl
    have N16 : 16 ≤ g.N := by
      have : ¬ g.N ≤ 15 := fun e => hs (Or.inr e)
      omega
    have μ16 : μ = 16 := by rw [hμ, fl]; rfl
    subst μ16
    have rc := Run.Mem.rdC hm
    have e360 : g.c + 0x168#64 = g.c + BitVec.ofNat 64 360 := rfl
    refine Reach.mk hrun (f_dF hP hCL 13 _ _ rfl (by rfl)) ?_
    rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
      rw [hr.x27, e360]; exact canRead_slice rc 360 8 (by rw [hC.len]; omega)), pc4]
    simp (config := { decide := true }) only [hr.x27]
    rw [e360, read64_val rc 360 (by rw [hC.len]; omega) _ (hC.fnH h)]
    refine Reach.mk hrun (f_dF hP hCL 14 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
    rw [show g.c + (0x060#12).zeroExtend 64 = g.c + 96#64 from rfl]
    have rl := Run.Mem.rdL hm
    refine Reach.mk hrun (f_dF hP hCL 15 _ _ rfl (by rfl)) ?_
    rw [ex_ldrw_sp _ (by decide) _ hTal (by rw [t68]; exact canRead_slice rl 0 4 (by omega)),
      t68, read32_val rl 0 (by omega) _ hμl, pc4]
    refine Reach.mk hrun (f_dF hP hCL 16 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
    rw [show g.c + (0x040#12).zeroExtend 64 = g.c + 64#64 from rfl]
    have u := fun w : BitVec 64 => unpack64_length w
    have e70 : g.T + 0x70#64 + 8#64 = g.T + 104#64 + BitVec.ofNat 64 16 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have w1 := Run.Mem.l64 hm 8 (by omega) (g.c + 96#64)
    have l1 : (splice ls 8 (unpack64 (g.c + 96#64))).length = 40 := by
      rw [splice_length _ _ _ (by rw [u] <;> omega), hls]
    have w2 := Run.Mem.l64 w1.2 16 (by omega) (g.c + 64#64)
    refine Reach.mkC hrun hCL (f_dF hP hCL 17 _ _ rfl (by rfl)) ?_
    rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by rw [t70]; exact w1.1)
      (by rw [e70]; exact (Run.Mem.l64 hm 16 (by omega) 0#64).1), e70, t70, pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    intro hCL1; simp only [mkS_mem] at hCL1
    have hm1 := w2.2
    generalize (m.write64 (g.T + 104#64 + BitVec.ofNat 64 8) (g.c + 96#64)).write64
      (g.T + 104#64 + BitVec.ofNat 64 16) (g.c + 64#64) = m1 at hm1 hCL1 ⊢
    refine Reach.mk hrun (f_dF hP hCL1 18 _ _ rfl (by rfl)) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
    rw [show g.c + (0x190#12).zeroExtend 64 = g.c + 400#64 from rfl]
    have l2 : (splice (splice ls 8 (unpack64 (g.c + 96#64))) 16
        (unpack64 (g.c + 64#64))).length = 40 := by
      rw [splice_length _ _ _ (by rw [u, l1]; omega), l1]
    have w3 := Run.Mem.l64 hm1 24 (by omega) g.ip
    refine Reach.mkC hrun hCL1 (f_dF hP hCL1 19 _ _ rfl (by rfl)) ?_
    rw [ex_str64_sp _ (by decide) _ hTal (by rw [t80]; exact w3.1), t80, pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7]
    intro hCL2; simp only [mkS_mem] at hCL2
    have hm2 := w3.2
    generalize m1.write64 (g.T + 104#64 + BitVec.ofNat 64 24) g.ip = m2 at hm2 hCL2 ⊢
    have L : ∃ ls2 : List (BitVec 8), ls2.length = 40 ∧ sl ls2 0 4 = sl ls 0 4 ∧
        sl ls2 4 4 = sl ls 4 4 ∧ sl ls2 8 8 = unpack64 (g.c + 96#64) ∧
        sl ls2 16 8 = unpack64 (g.c + 64#64) ∧ sl ls2 24 8 = unpack64 g.ip ∧
        Mem g 0 m2 cbx ls2 := by
      refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, hm2⟩
      · rw [splice_length _ _ _ (by rw [u, l2]; omega), l2]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u, l2]; omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u, l1]; omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u, l2]; omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u, l1]; omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u] <;> omega) (by omega)]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u, l2]; omega) (by omega),
          sl_splice_ne _ _ _ _ _ (by rw [u, l1]; omega) (by omega),
          sl_splice_same _ _ _ _ (by rw [u] <;> omega) (by rw [u] <;> omega)]
      · rw [sl_splice_ne _ _ _ _ _ (by rw [u, l2]; omega) (by omega),
          sl_splice_same _ _ _ _ (by rw [u, l1]; omega) (by rw [u] <;> omega)]
      · rw [sl_splice_same _ _ _ _ (by rw [u, l2]; omega) (by rw [u] <;> omega)]
    clear hm1 hm2
    obtain ⟨ls2, hls2, s0, s4, s8, s16, s24, hm2⟩ := L
    refine Reach.mk hrun (f_dF hP hCL2 20 _ _ rfl (by rfl)) ?_
    rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    refine Run.Mem.ghashXn hm2 h 16 (by omega) (by omega) (by omega) rfl ?_ ?_ ?_ ?_ hrun
      hTal hCL2 hC.len (hC.htab h) (fun sf hret hm3 => ?_)
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    obtain ⟨es, kept, vk⟩ := after_call (g := g) hret
    refine Reach.congr es ?_
    have hCL3 := hret.code
    have hrun3 := hret.running
    have hv3 := vk hv
    generalize sf.mem = m3 at hm3 hCL3 ⊢
    generalize sf.vregs.regs = v3 at hv3 ⊢
    generalize sf.pstate = ps3
    have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 g.N := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    have k26 : sf.regs.regs 26#5 = g.op := by
      rw [kept _ (by decide) (by decide)]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
    have hr3 : g.Regs sf.regs.regs := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide)] <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27, hr.x20,
          hr.x21]
    generalize sf.regs.regs = r3 at k23 k26 hr3 ⊢
    have lb : (sl cbx 400 48).length = 48 := sl_length _ _ _ (by rw [hC.len])
    have etake : sl cbx 400 16 = (sl cbx 400 48).take 16 := by
      show _ = ((cbx.drop 400).take 48).take 16
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hC3 := hC0.xi (ghashFrom g.H (sl cbx 64 16) (sl cbx 400 16))
      (ghashFrom_length _ _ _) (T' := g.C ++ g.x.take 0) (μ' := 0) (by
        rw [etake]
        exact PG_flush (by omega) (by omega) hC0.gh)
    generalize splice cbx 64 (ghashFrom g.H (sl cbx 64 16) (sl cbx 400 16)) = cbx3 at hm3 hC3
    have rl := Run.Mem.rdL hm3
    refine Reach.mk hrun3 (f_dF hP hCL3 21 _ _ rfl (by rfl)) ?_
    rw [ex_ldr64_sp _ (by decide) _ hTal (by rw [t80]; exact canRead_slice rl 24 8 (by omega)),
      t80, read64_val rl 24 (by omega) _ s24, pc4]
    refine Reach.mk hrun3 (f_dF hP hCL3 22 _ _ rfl (by rfl)) ?_
    rw [ex_cmp_imm _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k23]
    refine Reach.mk hrun3 (f_dF hP hCL3 23 _ _ rfl (by rfl)) ?_
    rw [ex_bcond, ls_cmp]
    have ecmp : decide ((BitVec.ofNat 64 g.N).toNat ≤
        ((0xbff#12).zeroExtend 64 : BitVec 64).toNat) = decide (g.N < 3072) := by
      apply decide_eq_decide.mpr
      rw [show (((0xbff#12).zeroExtend 64 : BitVec 64)).toNat = 3071 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ecmp]
    by_cases hsm : g.N < 3072
    · rw [if_pos (by simpa using hsm), A.br_to _ _ _ 61776 (by rfl)]
      refine Reach.mk hrun3 (f_dF hP hCL3 30 61776 _ rfl (by rfl)) ?_
      rw [ex_and_imm _ _ (by decide) (by decide), pc4]
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, k23]
      have eand : BitVec.ofNat 64 g.N &&& 0xfffffffffffffff0#64 =
          BitVec.ofNat 64 (16 * (g.N / 16)) := by
        apply BitVec.eq_of_toNat_eq
        rw [and_f0_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      rw [eand]
      have w4 := Run.Mem.l32 hm3 0 (by omega) 0#32
      refine Reach.mkC hrun3 hCL3 (f_dF hP hCL3 31 _ _ rfl (by rfl)) ?_
      rw [ex_strw_sp_xzr _ hTal (by rw [t68]; exact w4.1), t68, pc4]
      intro hCL4; simp only [mkS_mem] at hCL4
      have hm4 := w4.2
      generalize m3.write32 (g.T + 104#64 + BitVec.ofNat 64 0) 0#32 = m4 at hm4 hCL4 ⊢
      have lz : (leBytes 4 (0#32 : BitVec 32)).length = 4 := leBytes_length _ _
      have L : ∃ ls4 : List (BitVec 8), ls4.length = 40 ∧ sl ls4 0 4 = leBytes 4 0#32 ∧
          sl ls4 4 4 = sl ls2 4 4 ∧ sl ls4 8 8 = unpack64 (g.c + 96#64) ∧
          sl ls4 16 8 = unpack64 (g.c + 64#64) ∧ Mem g 0 m4 cbx3 ls4 := by
        refine ⟨_, ?_, ?_, ?_, ?_, ?_, hm4⟩
        · rw [splice_length _ _ _ (by omega), hls2]
        · rw [sl_splice_same _ _ _ _ (by omega) (by omega)]
        · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]
        · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact s8
        · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact s16
      clear hm4
      obtain ⟨ls4, hls4, v0, v4, v8, v16, hm4⟩ := L
      refine Reach.mk hrun3 (f_dF hP hCL4 32 _ _ rfl (by rfl)) ?_
      rw [ex_b, A.br_to _ _ _ 61456 (by rfl)]
      refine at_e10 h hF sf _ _ m4 v3 hrun3 ?_ hv3 hCL4 cbx3 ls4 0 g.N (by omega) hsm N16
        (by omega) hls4 v0
        (by rw [v4, s4, Nat.add_zero]; exact hctr) v8 v16 ?_ ?_ ?_ ?_ hC3 hm4
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr3.x27,
            hr3.x20, hr3.x21]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
        exact e7
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k26]
        exact e26
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k23]
    · rw [if_neg (by simpa using hsm), pc4]
      have w4 := Run.Mem.l32 hm3 0 (by omega) 0#32
      refine Reach.mkC hrun3 hCL3 (f_dF hP hCL3 24 _ _ rfl (by rfl)) ?_
      rw [ex_strw_sp_xzr _ hTal (by rw [t68]; exact w4.1), t68, pc4]
      intro hCL4; simp only [mkS_mem] at hCL4
      have hm4 := w4.2
      generalize m3.write32 (g.T + 104#64 + BitVec.ofNat 64 0) 0#32 = m4 at hm4 hCL4 ⊢
      have L : ∃ ls4 : List (BitVec 8), ls4.length = 40 ∧ sl ls4 0 4 = leBytes 4 0#32 ∧
          sl ls4 4 4 = sl ls2 4 4 ∧ sl ls4 8 8 = unpack64 (g.c + 96#64) ∧
          sl ls4 16 8 = unpack64 (g.c + 64#64) ∧ Mem g 0 m4 cbx3 ls4 := by
        have lz : (leBytes 4 (0#32 : BitVec 32)).length = 4 := leBytes_length _ _
        refine ⟨_, ?_, ?_, ?_, ?_, ?_, hm4⟩
        · rw [splice_length _ _ _ (by omega), hls2]
        · rw [sl_splice_same _ _ _ _ (by omega) (by omega)]
        · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]
        · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact s8
        · rw [sl_splice_ne _ _ _ _ _ (by omega) (by omega)]; exact s16
      clear hm4
      obtain ⟨ls4, hls4, v0, v4, v8, v16, hm4⟩ := L
      refine Reach.mk hrun3 (f_dF hP hCL4 25 _ _ rfl (by rfl)) ?_
      rw [ex_b, A.br_to _ _ _ 61136 (by rfl)]
      refine at_cd0 h hF sf _ _ m4 v3 hrun3 ?_ hv3 hCL4 cbx3 ls4 0 g.N (by omega) (by omega)
        (by omega) hls4 v0
        (by rw [v4, s4, Nat.add_zero, hctr, show (g.off + 15) / 16 = g.off / 16 by omega])
        v8 v16 ?_ ?_ ?_ hC3 hm4
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr3.x27,
            hr3.x20, hr3.x21]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
        exact e7
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k26]
        exact e26
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k23]

/-- From `60984`: no pending AAD. -/
theorem at_c38 (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (ls : List (BitVec 8)) (hls : ls.length = 40) (hares : uAt 4 g.cb 380 = 0)
    (h7 : r 7#5 = g.ip) (h26 : r 26#5 = g.op) (h23 : r 23#5 = BitVec.ofNat 64 g.N)
    (hm : Mem g 0 m (cb1 g) ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 60984) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  have hN64 : g.N < 2 ^ 63 := by have := h.lim; omega
  obtain ⟨μ, hμ, hμ32, hμm, hμ0, hC⟩ := h.entry0 hares
  have e7 : g.ip = g.ip + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have e26 : g.op = g.op + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have t0 : g.x.take 0 = [] := List.take_zero
  have rc := Run.Mem.rdC hm
  have s376 : sl (cb1 g) 376 4 = leBytes 4 (BitVec.ofNat 32 μ) :=
    sl4_of_uAt _ _ _ (by rw [hC.len]; omega) (by rw [h.cb1_uAt 4 376 (by omega)]; exact hμ)
      (by omega)
  have e376 : g.c + 0x178#64 = g.c + BitVec.ofNat 64 376 := rfl
  refine Reach.mk hrun (f_dC hP hCL 0 60984 _ rfl (by rfl)) ?_
  rw [A.ex_ldrw _ _ (by decide) (by decide) _ (by
    rw [hr.x27, e376]; exact canRead_slice rc 376 4 (by rw [hC.len]; omega)), pc4]
  simp (config := { decide := true }) only [hr.x27]
  rw [e376, read32_val rc 376 (by rw [hC.len]; omega) _ s376]
  have sy : sl (cb1 g) 12 4 = leBytes 4 (brev32 (ctrW g.J (1 + (g.off + 15) / 16))) :=
    ctr_word _ _ _ hC.yi
  have e12 : g.c + 0xc#64 = g.c + BitVec.ofNat 64 12 := rfl
  refine Reach.mk hrun (f_dC hP hCL 1 _ _ rfl (by rfl)) ?_
  rw [A.ex_ldrw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
    rw [e12]; exact canRead_slice rc 12 4 (by rw [hC.len]; omega)), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [e12, read32_val rc 12 (by rw [hC.len]; omega) _ sy]
  have eand : BitVec.ofNat 32 μ &&& (0x0000000f0000000f#64).truncate 32 =
      BitVec.ofNat 32 (μ % 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show ((0x0000000f0000000f#64).truncate 32 : BitVec 32).toNat =
      2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  refine Reach.mk hrun (f_dC hP hCL 2 _ _ rfl (by rfl)) ?_
  rw [A.ex_ands32 _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
  rw [eand]
  have w1 := Run.Mem.l32 hm 0 (by omega) (BitVec.ofNat 32 (μ % 16))
  refine Reach.mkC hrun hCL (f_dC hP hCL 3 _ _ rfl (by rfl)) ?_
  rw [ex_strw_sp _ (by decide) _ hTal (by rw [t68]; exact w1.1), t68, pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
  intro hCL1; simp only [mkS_mem] at hCL1
  have hm1 := w1.2
  generalize m.write32 (g.T + 104#64 + BitVec.ofNat 64 0) (BitVec.ofNat 32 (μ % 16)) = m1
    at hm1 hCL1 ⊢
  refine Reach.mk hrun (f_dC hP hCL1 4 _ _ rfl (by rfl)) ?_
  rw [ex_rev_w _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
  rw [show ((rev32_64 ((brev32 (ctrW g.J (1 + (g.off + 15) / 16))).zeroExtend 64)).truncate 32) =
    ctrW g.J (1 + (g.off + 15) / 16) from by
      have := brev32_brev32 (ctrW g.J (1 + (g.off + 15) / 16))
      unfold brev32 at this ⊢
      exact this]
  have l1 : (splice ls 0 (leBytes 4 (BitVec.ofNat 32 (μ % 16)))).length = 40 := by
    rw [splice_length _ _ _ (by rw [leBytes_length]; omega), hls]
  have w2 := Run.Mem.l32 hm1 4 (by omega) (ctrW g.J (1 + (g.off + 15) / 16))
  refine Reach.mkC hrun hCL1 (f_dC hP hCL1 5 _ _ rfl (by rfl)) ?_
  rw [ex_strw_sp _ (by decide) _ hTal (by rw [t6c]; exact w2.1), t6c, pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
  intro hCL2; simp only [mkS_mem] at hCL2
  have hm2 := w2.2
  generalize m1.write32 (g.T + 104#64 + BitVec.ofNat 64 4)
    (ctrW g.J (1 + (g.off + 15) / 16)) = m2 at hm2 hCL2 ⊢
  have L : ∃ ls2 : List (BitVec 8), ls2.length = 40 ∧
      sl ls2 0 4 = leBytes 4 (BitVec.ofNat 32 (μ % 16)) ∧
      sl ls2 4 4 = leBytes 4 (ctrW g.J (1 + (g.off + 15) / 16)) ∧ Mem g 0 m2 (cb1 g) ls2 := by
    have lz := fun w : BitVec 32 => leBytes_length 4 w
    refine ⟨_, ?_, ?_, ?_, hm2⟩
    · rw [splice_length _ _ _ (by rw [lz, l1]; omega), l1]
    · rw [sl_splice_ne _ _ _ _ _ (by rw [lz, l1]; omega) (by omega),
        sl_splice_same _ _ _ _ (by rw [lz] <;> omega) (by rw [lz] <;> omega)]
    · rw [sl_splice_same _ _ _ _ (by rw [lz, l1]; omega) (by rw [lz] <;> omega)]
  clear hm1 hm2
  obtain ⟨ls2, hls2, s0, s4, hm2⟩ := L
  refine Reach.mk hrun (f_dC hP hCL2 6 _ _ rfl (by rfl)) ?_
  rw [ex_bcond]
  have ez : ∀ q : PState, ConditionHolds .EQ q = q.z := by
    intro q; simp only [ConditionHolds]
  have zz : (BitVec.ofNat 32 (μ % 16) == 0#32) = decide (μ % 16 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    rfl
  simp only [ez, zz]
  by_cases hz : μ % 16 = 0
  · rw [if_pos (by simpa using hz), A.br_to _ _ _ 61760 (by rfl)]
    have off0 : g.off % 16 = 0 := by omega
    have μ0 : μ = 0 := hμ0 off0
    subst μ0
    refine Reach.mk hrun (f_dF hP hCL2 26 61760 _ rfl (by rfl)) ?_
    rw [B.ex_cmp32_imm _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    have w3 := Run.Mem.l32 hm2 0 (by omega) (BitVec.ofNat 32 0)
    refine Reach.mkC hrun hCL2 (f_dF hP hCL2 27 _ _ rfl (by rfl)) ?_
    rw [ex_strw_sp _ (by decide) _ hTal (by rw [t68]; exact w3.1), t68, pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    intro hCL3; simp only [mkS_mem] at hCL3
    have hm3 := w3.2
    generalize m2.write32 (g.T + 104#64 + BitVec.ofNat 64 0) (BitVec.ofNat 32 0) = m3
      at hm3 hCL3 ⊢
    have L : ∃ ls3 : List (BitVec 8), ls3.length = 40 ∧
        sl ls3 0 4 = leBytes 4 (BitVec.ofNat 32 0) ∧ sl ls3 4 4 = sl ls2 4 4 ∧
        Mem g 0 m3 (cb1 g) ls3 := by
      have lz := fun w : BitVec 32 => leBytes_length 4 w
      refine ⟨_, ?_, ?_, ?_, hm3⟩
      · rw [splice_length _ _ _ (by rw [lz] <;> omega), hls2]
      · rw [sl_splice_same _ _ _ _ (by rw [lz] <;> omega) (by rw [lz] <;> omega)]
      · exact sl_splice_ne _ _ _ _ _ (by rw [lz] <;> omega) (by rw [lz] <;> omega)
    clear hm3
    obtain ⟨ls3, hls3, t00, t04, hm3⟩ := L
    refine Reach.mk hrun (f_dF hP hCL3 28 _ _ rfl (by rfl)) ?_
    rw [ex_cset_ne _ (by decide), pc4]
    refine Reach.mk hrun (f_dF hP hCL3 29 _ _ rfl (by rfl)) ?_
    rw [ex_b, A.br_to _ _ _ 61696 (by rfl)]
    refine at_f00 h hF sb _ _ m3 v hrun ?_ hv hCL3 (cb1 g) ls3 false 0 rfl
      (fun e => absurd e (by decide)) off0 ?_ hls3 t00 (by rw [t04]; exact s4) ?_ ?_ ?_ hC hm3
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
          hr.x20, hr.x21]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7, h26, h23]
  · rw [if_neg (by simpa using hz), pc4]
    have off0 : g.off % 16 ≠ 0 := by omega
    have hC0 : g.Ctx (cb1 g) (g.off + 0) μ (g.C ++ g.x.take 0) := by
      rw [Nat.add_zero, t0, List.append_nil]; exact hC
    refine Reach.mk hrun (f_dC hP hCL2 7 _ _ rfl (by rfl)) ?_
    rw [ex_cbz _ (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    by_cases hN : g.N = 0
    · rw [if_pos (by rw [hN]), A.br_to _ _ _ 61432 (by rfl)]
      have tx : g.x.take 0 = g.x := by
        rw [t0]; exact (List.length_eq_zero_iff.mp hN).symm
      rw [tx] at hC0
      rw [show g.off + 0 = g.off + g.N by omega] at hC0
      have hm2' : Mem g g.N m2 (cb1 g) ls2 := by rw [hN]; exact hm2
      refine at_df8 h hF sb _ _ m2 v hrun ?_ hv hCL2 (cb1 g) ls2 μ hls2 hC0 ?_ hμ32
        (by omega) (by omega) hm2'
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
            hr.x20, hr.x21]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
    · have nz : BitVec.ofNat 64 g.N ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact hN this
      rw [if_neg nz, pc4]
      refine head_loop h hF μ hμ32 hμm off0 g.N 0 (by omega) (by omega) (by omega) (by omega)
        sb _ _ m2 v (cb1 g) ls2 hrun ?_ hv hCL2 ?_ ?_ ?_ ?_ hls2 (by rw [Nat.add_zero]; exact s0)
        s4 (by rw [Nat.add_zero μ]; exact hC0) hm2
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
            hr.x20, hr.x21]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext,
          Nat.add_zero]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7]
        exact e7
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h26]
        exact e26
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]

/-- From `60892`: pending AAD and no input. -/
theorem at_gmult (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (ls : List (BitVec 8)) (hls : ls.length = 40) (hares : uAt 4 g.cb 380 ≠ 0) (hN : g.N = 0)
    (hm : Mem g 0 m (cb1 g) ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 60892) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  obtain ⟨_, off0, C0, μ0, hA, hxi⟩ := h.entry_aad hares
  have l1 := h.cb1_len
  have rc := Run.Mem.rdC hm
  have s368 : sl (cb1 g) 368 8 = unpack64 g.fnM := by
    rw [h.cb1_ne 368 8 (by omega)]; exact h.fnM_read
  have e368 : g.c + 0x170#64 = g.c + BitVec.ofNat 64 368 := rfl
  have htab : sl (cb1 g) 96 (htLen g.cfg.pmull) = AesGcmAll128.B.htab g.cfg.pmull g.H := by
    rw [h.cb1_ne 96 (htLen g.cfg.pmull) (by cases g.cfg.pmull <;> decide)]; exact h.htab
  refine Reach.mk hrun (f_dB hP hCL 8 60892 _ rfl (by rfl)) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    rw [hr.x27, e368]; exact canRead_slice rc 368 8 (by omega)), pc4]
  simp (config := { decide := true }) only [hr.x27]
  rw [e368, read64_val rc 368 (by omega) _ s368]
  refine Reach.mk hrun (f_dB hP hCL 9 _ _ rfl (by rfl)) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [show g.c + (0x060#12).zeroExtend 64 = g.c + 96#64 from rfl]
  refine Reach.mk hrun (f_dB hP hCL 10 _ _ rfl (by rfl)) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [show g.c + (0x040#12).zeroExtend 64 = g.c + 64#64 from rfl]
  refine Reach.mk hrun (f_dB hP hCL 11 _ _ rfl (by rfl)) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Run.Mem.gmult hm h rfl ?_ ?_ hrun hTal hCL l1 htab (fun sf hret hm1 => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  obtain ⟨es, kept, vk⟩ := after_call (g := g) hret
  refine Reach.congr es ?_
  have hCL1 := hret.code
  have hrun1 := hret.running
  have hv1 := vk hv
  generalize sf.mem = m1 at hm1 hCL1 ⊢
  generalize sf.vregs.regs = v1 at hv1 ⊢
  generalize sf.pstate = ps1
  have hr1 : g.Regs sf.regs.regs := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide)] <;>
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27, hr.x20,
        hr.x21]
  generalize sf.regs.regs = r1 at hr1 ⊢
  have exi : sl (cb1 g) 64 16 = aadXi g.H g.A := by rw [h.cb1_ne 64 16 (by omega)]; exact hxi
  rw [exi] at hm1
  obtain ⟨xi, hxi'⟩ : ∃ xi, xi = bytesOfBlock (Sp80038D.mul (blockOfBytes (aadXi g.H g.A)) g.H) :=
    ⟨_, rfl⟩
  rw [← hxi'] at hm1
  have lxi : xi.length = 16 := by rw [hxi']; exact bytesOfBlock_length _
  have l2 : (splice (cb1 g) 64 xi).length = 448 := by
    rw [splice_length _ _ _ (by omega), l1]
  have w := Run.Mem.c32 hm1 380 (by omega) 0#32
  have e380 : g.c + 0x17c#64 = g.c + BitVec.ofNat 64 380 := rfl
  refine Reach.mkC hrun1 hCL1 (f_dB hP hCL1 12 _ _ rfl (by rfl)) ?_
  rw [ex_strw_xzr _ (by decide) _ (by rw [hr1.x27, e380]; exact w.1), hr1.x27, e380, pc4]
  intro hCL2; simp only [mkS_mem] at hCL2
  have hm2 := w.2
  generalize m1.write32 (g.c + BitVec.ofNat 64 380) 0#32 = m2 at hm2 hCL2 ⊢
  have lz : (leBytes 4 (0#32 : BitVec 32)).length = 4 := leBytes_length _ _
  obtain ⟨cbf, hcbf⟩ : ∃ cbf, cbf = splice (splice (cb1 g) 64 xi) 380 (leBytes 4 (0#32 : BitVec 32)) :=
    ⟨_, rfl⟩
  rw [← hcbf] at hm2
  have lf : cbf.length = 448 := by rw [hcbf, splice_length _ _ _ (by omega), l2]
  have keep : ∀ a n, a + n ≤ 64 ∨ (80 ≤ a ∧ a + n ≤ 380) ∨ (384 ≤ a) →
      sl cbf a n = sl (cb1 g) a n := by
    intro a n ha
    rw [hcbf, sl_splice_ne _ _ _ _ _ (by omega) (by omega),
      sl_splice_ne _ _ _ _ _ (by omega) (by omega)]
  have e64 : sl cbf 64 16 = xi := by
    rw [hcbf, sl_splice_ne _ _ _ _ _ (by omega) (by omega),
      sl_splice_same _ _ _ _ (by omega) (by omega)]
  have e380' : uAt 4 cbf 380 = 0 := by
    refine uAt4_leBytes cbf 380 0#32 ?_
    rw [hcbf, sl_splice_same _ _ _ _ (by omega) (by omega)]
  have hC := h.ctx_aad off0 C0 cbf 0 lf (fun a n ha => keep a n (by omega)) e380'
    (by rw [e64, hxi']; exact PG_aadMul _ _ _ hA)
  have xe : g.x = [] := List.length_eq_zero_iff.mp hN
  have s376 : sl cbf 376 4 = leBytes 4 (BitVec.ofNat 32 0) := by
    rw [keep 376 4 (by omega)]
    refine sl4_of_uAt _ _ _ (by omega) ?_ (by omega)
    rw [h.cb1_uAt 4 376 (by omega)]; exact μ0
  have hC' : g.Ctx cbf (g.off + g.N) 0 (g.C ++ g.x) := by
    rw [off0, hN, C0, xe]; exact hC
  have hm2' : Mem g g.N m2 cbf ls := by rw [hN]; exact hm2
  exact exit_ok h hF sf _ _ m2 v1 hrun1 hv1 hCL2 cbf ls 0 hls hC' s376 (by omega) (by omega)
    (fun _ => rfl) hm2'

/-- From `61656`: pending AAD and some input: move `Xi` into the buffer. -/
theorem at_ed8 (h : Hyp cpu g) (hF : g.F = 144) (sb : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hrun : sb.status = .Running)
    (hr : g.Regs r) (hv : g.VK v) (hCL : (P g.pl g.ex).CodeLoaded m)
    (ls : List (BitVec 8)) (hls : ls.length = 40) (hares : uAt 4 g.cb 380 ≠ 0) (hN : g.N ≠ 0)
    (h7 : r 7#5 = g.ip) (h26 : r 26#5 = g.op) (h23 : r 23#5 = BitVec.ofNat 64 g.N)
    (hm : Mem g 0 m (cb1 g) ls) :
    Reach cpu (P g.pl g.ex) (mkS sb (g.pl.base + BitVec.ofNat 64 61656) r g.T ps m v) (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  obtain ⟨_, off0, C0, μ0, hA, hxi⟩ := h.entry_aad hares
  have l1 := h.cb1_len
  have rc := Run.Mem.rdC hm
  have exi : sl (cb1 g) 64 16 = aadXi g.H g.A := by rw [h.cb1_ne 64 16 (by omega)]; exact hxi
  have c64 : g.c + 0x40#64 = g.c + BitVec.ofNat 64 64 := rfl
  have c72 : g.c + 0x40#64 + 8#64 = g.c + BitVec.ofNat 64 72 := by rw [BitVec.add_assoc]; rfl
  have va := unpack64_read64 rc 64 (by omega)
  have vb := unpack64_read64 rc 72 (by omega)
  refine Reach.mk hrun (f_dF hP hCL 0 61656 _ rfl (by rfl)) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _
    (by rw [hr.x27, c64]; exact canRead_slice rc 64 8 (by omega))
    (by rw [hr.x27, c72]; exact canRead_slice rc 72 8 (by omega)), pc4]
  simp (config := { decide := true }) only [hr.x27]
  rw [c72, c64]
  generalize m.read64 (g.c + BitVec.ofNat 64 64) = a at va ⊢
  generalize m.read64 (g.c + BitVec.ofNat 64 72) = b at vb ⊢
  refine Reach.mk hrun (f_dF hP hCL 1 _ _ rfl (by rfl)) ?_
  rw [ex_movz32 _ (by decide), pc4]
  have sy : sl (cb1 g) 12 4 = leBytes 4 (brev32 (ctrW g.J 1)) := by
    refine ctr_word _ _ _ ?_
    rw [h.cb1_ne 0 16 (by omega)]
    have := h.oldMsg.2.2.2.1
    have e : (g.ct.getD []) = [] := C0
    rw [e] at this
    exact this
  have e12 : g.c + 0xc#64 = g.c + BitVec.ofNat 64 12 := rfl
  refine Reach.mk hrun (f_dF hP hCL 2 _ _ rfl (by rfl)) ?_
  rw [A.ex_ldrw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
    rw [e12]; exact canRead_slice rc 12 4 (by omega)), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [e12, read32_val rc 12 (by omega) _ sy]
  refine Reach.mk hrun (f_dF hP hCL 3 _ _ rfl (by rfl)) ?_
  rw [ex_movz32 _ (by decide), pc4]
  -- stp xzr, xzr, [x27, #64]
  have w1 := Run.Mem.c64 hm 64 (by omega) 0#64
  have l2 : (splice (cb1 g) 64 (unpack64 0#64)).length = 448 := by
    rw [splice_length _ _ _ (by rw [unpack64_length]; omega), l1]
  have w2 := Run.Mem.c64 w1.2 72 (by omega) 0#64
  refine Reach.mkC hrun hCL (f_dF hP hCL 4 _ _ rfl (by rfl)) ?_
  rw [B.ex_stp_xzr _ (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
    rw [c64]; exact w1.1) (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
    rw [c72]; exact (Run.Mem.c64 hm 72 (by omega) 0#64).1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [c72, c64]
  intro hCL1; simp only [mkS_mem] at hCL1
  have hm1 := w2.2
  generalize (m.write64 (g.c + BitVec.ofNat 64 64) 0#64).write64 (g.c + BitVec.ofNat 64 72) 0#64
    = m1 at hm1 hCL1 ⊢
  -- str w1, [sp, #104]
  have w3 := Run.Mem.l32 hm1 0 (by omega) 16#32
  refine Reach.mkC hrun hCL1 (f_dF hP hCL1 5 _ _ rfl (by rfl)) ?_
  rw [ex_strw_sp _ (by decide) _ hTal (by rw [t68]; exact w3.1), t68, pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [show ((((0x0010#16).zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = 16#32 from rfl]
  intro hCL2; simp only [mkS_mem] at hCL2
  have hm2 := w3.2
  generalize m1.write32 (g.T + 104#64 + BitVec.ofNat 64 0) 16#32 = m2 at hm2 hCL2 ⊢
  refine Reach.mk hrun (f_dF hP hCL2 6 _ _ rfl (by rfl)) ?_
  rw [ex_rev_w _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
  rw [show ((rev32_64 ((brev32 (ctrW g.J 1)).zeroExtend 64)).truncate 32) = ctrW g.J 1 from by
    have := brev32_brev32 (ctrW g.J 1)
    unfold brev32 at this ⊢
    exact this]
  have lz := fun w : BitVec 32 => leBytes_length 4 w
  have ls3 : (splice ls 0 (leBytes 4 (16#32 : BitVec 32))).length = 40 := by
    rw [splice_length _ _ _ (by rw [lz] <;> omega), hls]
  have w4 := Run.Mem.l32 hm2 4 (by omega) (ctrW g.J 1)
  refine Reach.mkC hrun hCL2 (f_dF hP hCL2 7 _ _ rfl (by rfl)) ?_
  rw [ex_strw_sp _ (by decide) _ hTal (by rw [t6c]; exact w4.1), t6c, pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
  intro hCL3; simp only [mkS_mem] at hCL3
  have hm3 := w4.2
  generalize m2.write32 (g.T + 104#64 + BitVec.ofNat 64 4) (ctrW g.J 1) = m3 at hm3 hCL3 ⊢
  have L : ∃ ls4 : List (BitVec 8), ls4.length = 40 ∧
      sl ls4 0 4 = leBytes 4 (BitVec.ofNat 32 16) ∧ sl ls4 4 4 = leBytes 4 (ctrW g.J 1) ∧
      Mem g 0 m3 (splice (splice (cb1 g) 64 (unpack64 0#64)) 72 (unpack64 0#64)) ls4 := by
    refine ⟨_, ?_, ?_, ?_, hm3⟩
    · rw [splice_length _ _ _ (by rw [lz, ls3]; omega), ls3]
    · rw [sl_splice_ne _ _ _ _ _ (by rw [lz, ls3]; omega) (by omega),
        sl_splice_same _ _ _ _ (by rw [lz] <;> omega) (by rw [lz] <;> omega)]
    · rw [sl_splice_same _ _ _ _ (by rw [lz, ls3]; omega) (by rw [lz] <;> omega)]
  clear hm1 hm2 hm3 w1 w2
  obtain ⟨ls4, hls4, s0, s4, hm3⟩ := L
  have u := fun w : BitVec 64 => unpack64_length w
  have l3 : (splice (splice (cb1 g) 64 (unpack64 0#64)) 72 (unpack64 0#64)).length = 448 := by
    rw [splice_length _ _ _ (by rw [u, l2]; omega), l2]
  -- str wzr, [x27, #0x17c]
  have w5 := Run.Mem.c32 hm3 380 (by omega) 0#32
  have e380 : g.c + 0x17c#64 = g.c + BitVec.ofNat 64 380 := rfl
  refine Reach.mkC hrun hCL3 (f_dF hP hCL3 8 _ _ rfl (by rfl)) ?_
  rw [ex_strw_xzr _ (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
    rw [e380]; exact w5.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
  rw [e380]
  intro hCL4; simp only [mkS_mem] at hCL4
  have hm4 := w5.2
  generalize m3.write32 (g.c + BitVec.ofNat 64 380) 0#32 = m4 at hm4 hCL4 ⊢
  have l4 : (splice (splice (splice (cb1 g) 64 (unpack64 0#64)) 72 (unpack64 0#64)) 380
      (leBytes 4 (0#32 : BitVec 32))).length = 448 := by
    rw [splice_length _ _ _ (by rw [lz, l3]; omega), l3]
  -- stp x2, x3, [x27, #0x190]
  have c400 : g.c + 0x190#64 = g.c + BitVec.ofNat 64 400 := rfl
  have c408 : g.c + 0x190#64 + 8#64 = g.c + BitVec.ofNat 64 408 := by rw [BitVec.add_assoc]; rfl
  have w6 := Run.Mem.c64 hm4 400 (by omega) a
  have l5 : (splice (splice (splice (splice (cb1 g) 64 (unpack64 0#64)) 72 (unpack64 0#64)) 380
      (leBytes 4 (0#32 : BitVec 32))) 400 (unpack64 a)).length = 448 := by
    rw [splice_length _ _ _ (by rw [u, l4]; omega), l4]
  have w7 := Run.Mem.c64 w6.2 408 (by omega) b
  refine Reach.mkC hrun hCL4 (f_dF hP hCL4 9 _ _ rfl (by rfl)) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
    rw [c400]; exact w6.1) (by
    simp (config := { decide := true }) only [upd_apply, if_false, hr.x27]
    rw [c408]; exact (Run.Mem.c64 hm4 408 (by omega) 0#64).1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27]
  rw [c408, c400]
  intro hCL5; simp only [mkS_mem] at hCL5
  have hm5 := w7.2
  generalize (m4.write64 (g.c + BitVec.ofNat 64 400) a).write64 (g.c + BitVec.ofNat 64 408) b = m5
    at hm5 hCL5 ⊢
  obtain ⟨cbf, hcbf⟩ : ∃ cbf, cbf = splice (splice (splice (splice (splice (cb1 g) 64
      (unpack64 0#64)) 72 (unpack64 0#64)) 380 (leBytes 4 (0#32 : BitVec 32))) 400
      (unpack64 a)) 408 (unpack64 b) := ⟨_, rfl⟩
  rw [← hcbf] at hm5
  have lf : cbf.length = 448 := by rw [hcbf, splice_length _ _ _ (by rw [u, l5]; omega), l5]
  have keep : ∀ a n, a + n ≤ 64 ∨ (80 ≤ a ∧ a + n ≤ 380) ∨ (384 ≤ a ∧ a + n ≤ 400) →
      sl cbf a n = sl (cb1 g) a n := by
    intro a n ha
    rw [hcbf, sl_splice_ne _ _ _ _ _ (by rw [u, l5]; omega) (by rw [u]; omega),
      sl_splice_ne _ _ _ _ _ (by rw [u, l4]; omega) (by rw [u]; omega),
      sl_splice_ne _ _ _ _ _ (by rw [lz, l3]; omega) (by rw [lz]; omega),
      sl_splice_ne _ _ _ _ _ (by rw [u, l2]; omega) (by rw [u]; omega),
      sl_splice_ne _ _ _ _ _ (by rw [u, l1]; omega) (by rw [u]; omega)]
  have e380' : uAt 4 cbf 380 = 0 := by
    refine uAt4_leBytes cbf 380 0#32 ?_
    rw [hcbf, sl_splice_ne _ _ _ _ _ (by rw [u, l5]; omega) (by rw [u]; omega),
      sl_splice_ne _ _ _ _ _ (by rw [u, l4]; omega) (by rw [u]; omega),
      sl_splice_same _ _ _ _ (by rw [lz, l3]; omega) (by rw [lz] <;> omega)]
  have e64 : sl cbf 64 16 = bytesOfBlock 0#128 := by
    rw [hcbf, sl_splice_ne _ _ _ _ _ (by rw [u, l5]; omega) (by rw [u]; omega),
      sl_splice_ne _ _ _ _ _ (by rw [u, l4]; omega) (by rw [u]; omega),
      sl_splice_ne _ _ _ _ _ (by rw [lz, l3]; omega) (by rw [lz]; omega),
      show (16 : Nat) = 8 + 8 from rfl, sl_append_sl,
      sl_splice_ne _ _ _ 64 8 (by rw [u, l2]; omega) (by rw [u]; omega),
      sl_splice_same _ _ 64 8 (by rw [u, l1]; omega) (by rw [u] <;> omega),
      show 64 + 8 = 72 from rfl,
      sl_splice_same _ _ 72 8 (by rw [u, l2]; omega) (by rw [u] <;> omega)]
    rfl
  have e400 : sl cbf 400 48 = aadXi g.H g.A ++ sl cbf 416 32 := by
    have s1 : sl cbf 400 16 = aadXi g.H g.A := by
      have p1 : sl cbf 400 8 = unpack64 a := by
        rw [hcbf, sl_splice_ne _ _ _ _ _ (by rw [u, l5]; omega) (by rw [u]; omega),
          sl_splice_same _ _ _ _ (by rw [u, l4]; omega) (by rw [u] <;> omega)]
      have p2 : sl cbf 408 8 = unpack64 b := by
        rw [hcbf, sl_splice_same _ _ _ _ (by rw [u, l5]; omega) (by rw [u] <;> omega)]
      rw [show (16 : Nat) = 8 + 8 from rfl, sl_append_sl, p1, show 400 + 8 = 408 from rfl, p2,
        va, vb, show 72 = 64 + 8 from rfl, ← sl_append_sl]
      exact exi
    rw [← s1, show (48 : Nat) = 16 + 32 from rfl, sl_append_sl]
  have hC := h.ctx_aad off0 C0 cbf 16 lf keep e380'
    (by rw [e64, e400]; exact PG_aadMove _ _ _ hA)
  have hC' : g.Ctx cbf g.off 16 g.C := by rw [off0, C0]; exact hC
  refine at_f00 h hF sb _ _ m5 v hrun ?_ hv hCL5 cbf ls4 true 16 rfl (fun _ => by omega)
    (by omega) ?_ hls4 s0 (by rw [s4, show 1 + (g.off + 15) / 16 = 1 by omega]) ?_ ?_ ?_ hC' hm5
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.x27,
        hr.x20, hr.x21]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, h7, h26, h23]

/-- The prologue and the choice of the path. -/
theorem entry (h : Hyp cpu g) (hF : g.F = 144) (hpc : g.s0.pc = g.pl.base + BitVec.ofNat 64 60804)
    (hCL : (P g.pl g.ex).CodeLoaded g.s0.mem)
    (hpre : g.s0.mem ⊨ memRegion g.T 144 ∗ (g.c ↦ₛ g.cb) ∗ bytesIn g.roK g.kp g.ks ∗
      ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R) :
    Reach cpu (P g.pl g.ex) g.s0 (Fin cpu g) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable h.env
  have hTal := h.Tal
  have hN64 : g.N < 2 ^ 63 := by have := h.lim; omega
  refine A.reach_entry hpc ?_
  have hrun := h.run
  have hal := h.al
  have e3 : g.r0 3#5 = BitVec.ofNat 64 g.N := by
    apply BitVec.eq_of_toNat_eq
    rw [h.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eT : g.T = g.s0.sp - BitVec.ofNat 64 144 := by
    show g.s0.sp - BitVec.ofNat 64 g.F = _
    rw [hF]
  have hv : g.VK g.s0.vregs.regs := fun _ _ _ => rfl
  obtain ⟨a, b, c, d, e, f, gg, hh, h0⟩ := A.frame4 (o := 80) hpre (by omega) (by omega) (by omega)
  unfold A.Cells4 A.Rest4 at h0
  simp only [sepConj_assoc, BitVec.reduceOfNat, Nat.reduceSub, Nat.reduceAdd] at h0
  -- the cells at 48 … 80 and the locals
  obtain ⟨c1, c2, h1⟩ := A.carve_pair (a := g.T + 48#64) (n := 32)
    (F := (g.T ↦₆₄ a) ∗ ((g.T + 8#64) ↦₆₄ b) ∗ ((g.T + 16#64) ↦₆₄ c) ∗ ((g.T + 24#64) ↦₆₄ d) ∗
      ((g.T + 32#64) ↦₆₄ e) ∗ ((g.T + 40#64) ↦₆₄ f) ∗ ((g.T + 80#64) ↦₆₄ gg) ∗
      ((g.T + 80#64 + 8#64) ↦₆₄ hh) ∗ memRegion (g.T + 96#64) 48 ∗ (g.c ↦ₛ g.cb) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R)
    (Satisfies.of_eq h0 (by ac_rfl)) 0 16 rfl (by omega)
  rw [A.memRegion_zero, emp_sepConj] at h1
  obtain ⟨c3, c4, h2⟩ := A.carve_pair (a := g.T + 48#64 + BitVec.ofNat 64 (0 + 16)) (n := 16)
    (F := ((g.T + 48#64 + BitVec.ofNat 64 0) ↦₆₄ c1) ∗
      ((g.T + 48#64 + BitVec.ofNat 64 (0 + 8)) ↦₆₄ c2) ∗
      (g.T ↦₆₄ a) ∗ ((g.T + 8#64) ↦₆₄ b) ∗ ((g.T + 16#64) ↦₆₄ c) ∗ ((g.T + 24#64) ↦₆₄ d) ∗
      ((g.T + 32#64) ↦₆₄ e) ∗ ((g.T + 40#64) ↦₆₄ f) ∗ ((g.T + 80#64) ↦₆₄ gg) ∗
      ((g.T + 80#64 + 8#64) ↦₆₄ hh) ∗ memRegion (g.T + 96#64) 48 ∗ (g.c ↦ₛ g.cb) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R)
    (Satisfies.of_eq h1 (by ac_rfl)) 0 0 rfl (by omega)
  simp only [A.memRegion_zero, emp_sepConj, BitVec.add_assoc, Nat.reduceAdd, BitVec.reduceOfNat,
    BitVec.reduceAdd] at h2
  have sp2 : memRegion (g.T + 96#64) 48 ⊢
      memRegion (g.T + 96#64) 8 ∗ memRegion (g.T + 104#64) 40 := by
    have := memRegion_split (g.T + 96#64) 8 40 (by omega)
    rwa [show g.T + 96#64 + BitVec.ofNat 64 8 = g.T + 104#64 by
      rw [BitVec.add_assoc]; rfl] at this
  have h3 := sat_sep_mono (Satisfies.of_eq h2 (Q := memRegion (g.T + 96#64) 48 ∗
    (((g.T + 48#64) ↦₆₄ c1) ∗ ((g.T + 56#64) ↦₆₄ c2) ∗ ((g.T + 64#64) ↦₆₄ c3) ∗
      ((g.T + 72#64) ↦₆₄ c4) ∗
      (g.T ↦₆₄ a) ∗ ((g.T + 8#64) ↦₆₄ b) ∗ ((g.T + 16#64) ↦₆₄ c) ∗ ((g.T + 24#64) ↦₆₄ d) ∗
      ((g.T + 32#64) ↦₆₄ e) ∗ ((g.T + 40#64) ↦₆₄ f) ∗ ((g.T + 80#64) ↦₆₄ gg) ∗
      ((g.T + 88#64) ↦₆₄ hh) ∗ (g.c ↦ₛ g.cb) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R))
    (by ac_rfl)) sp2
  rw [sepConj_assoc] at h3
  have h4 := sat_sep_mono (Satisfies.of_eq h3 (Q := memRegion (g.T + 104#64) 40 ∗
    (memRegion (g.T + 96#64) 8 ∗
    ((g.T + 48#64) ↦₆₄ c1) ∗ ((g.T + 56#64) ↦₆₄ c2) ∗ ((g.T + 64#64) ↦₆₄ c3) ∗
      ((g.T + 72#64) ↦₆₄ c4) ∗
      (g.T ↦₆₄ a) ∗ ((g.T + 8#64) ↦₆₄ b) ∗ ((g.T + 16#64) ↦₆₄ c) ∗ ((g.T + 24#64) ↦₆₄ d) ∗
      ((g.T + 32#64) ↦₆₄ e) ∗ ((g.T + 40#64) ↦₆₄ f) ∗ ((g.T + 80#64) ↦₆₄ gg) ∗
      ((g.T + 88#64) ↦₆₄ hh) ∗ (g.c ↦ₛ g.cb) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R))
    (by ac_rfl)) (memRegion_entails_bytes (g.T + 104#64) 40 (by omega))
  rw [sepExists_sepConj, sat_sepExists] at h4
  obtain ⟨ls, h5⟩ := h4
  rw [sepConj_assoc, sat_pure_sep] at h5
  obtain ⟨hls, h6⟩ := h5
  clear h0 h1 h2 h3
  -- paciasp
  refine Reach.mk hrun (f_dA hP hCL 0 60804 _ rfl (by rfl)) ?_
  rw [ex_hint, pc4]
  -- stp x29, x30, [sp, #-144]!
  have eP : g.s0.sp + 0xffffffffffffff70#64 = g.T := by rw [eT]; bv_omega
  have s1 := A.stp_pair (a := g.T) (b := g.T + 8#64) (u := a) (w := b)
    (F := memRegion (g.T + 96#64) 8 ∗
      ((g.T + 48#64) ↦₆₄ c1) ∗ ((g.T + 56#64) ↦₆₄ c2) ∗ ((g.T + 64#64) ↦₆₄ c3) ∗
      ((g.T + 72#64) ↦₆₄ c4) ∗ ((g.T + 16#64) ↦₆₄ c) ∗ ((g.T + 24#64) ↦₆₄ d) ∗
      ((g.T + 32#64) ↦₆₄ e) ∗ ((g.T + 40#64) ↦₆₄ f) ∗ ((g.T + 80#64) ↦₆₄ gg) ∗
      ((g.T + 88#64) ↦₆₄ hh) ∗ (g.c ↦ₛ g.cb) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R)
    (Satisfies.of_eq h6 (by ac_rfl)) rfl (g.r0 29#5) (g.r0 30#5)
  refine Reach.mkC hrun hCL (f_dA hP hCL 1 _ _ rfl (by rfl)) ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eP]; exact s1.1)
    (by rw [eP]; exact s1.2.1), eP, pc4]
  intro hCL1; simp only [mkS_mem] at hCL1
  have h101 := s1.2.2
  generalize (Memory.write64 (Memory.write64 _ g.T _) (g.T + 8#64) _) = m1 at h101 hCL1 ⊢
  refine Reach.mk hrun (f_dA hP hCL1 2 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (f_dA hP hCL1 3 _ _ rfl (by rfl)) ?_
  rw [ex_orr_imm_xzr _ (by decide), pc4]
  refine Reach.mk hrun (f_dA hP hCL1 4 _ _ rfl (by rfl)) ?_
  rw [ex_add_gpr_sp _ (by decide), show g.T + (0x000#12).zeroExtend 64 = g.T from
    BitVec.add_zero _, pc4]
  -- stp x19, x20, [sp, #16]
  have s5 := A.stp_pair (a := g.T + 16#64) (b := g.T + 24#64) (u := c) (w := d)
    (F := memRegion (g.T + 96#64) 8 ∗
      ((g.T + 48#64) ↦₆₄ c1) ∗ ((g.T + 56#64) ↦₆₄ c2) ∗ ((g.T + 64#64) ↦₆₄ c3) ∗
      ((g.T + 72#64) ↦₆₄ c4) ∗ (g.T ↦₆₄ g.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.r0 30#5) ∗
      ((g.T + 32#64) ↦₆₄ e) ∗ ((g.T + 40#64) ↦₆₄ f) ∗ ((g.T + 80#64) ↦₆₄ gg) ∗
      ((g.T + 88#64) ↦₆₄ hh) ∗ (g.c ↦ₛ g.cb) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R)
    (Satisfies.of_eq h101 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (g.r0 19#5) (g.r0 20#5)
  refine Reach.mkC hrun hCL1 (f_dA hP hCL1 5 _ _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s5.1 s5.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL5; simp only [mkS_mem] at hCL5
  have h105 := s5.2.2
  generalize (Memory.write64 (Memory.write64 _ (g.T + 16#64) _) (g.T + 16#64 + 8#64) _) = m5
    at h105 hCL5 ⊢
  have s6 := A.stp_pair (a := g.T + 32#64) (b := g.T + 40#64) (u := e) (w := f)
    (F := memRegion (g.T + 96#64) 8 ∗
      ((g.T + 48#64) ↦₆₄ c1) ∗ ((g.T + 56#64) ↦₆₄ c2) ∗ ((g.T + 64#64) ↦₆₄ c3) ∗
      ((g.T + 72#64) ↦₆₄ c4) ∗ (g.T ↦₆₄ g.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ g.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.r0 20#5) ∗ ((g.T + 80#64) ↦₆₄ gg) ∗
      ((g.T + 88#64) ↦₆₄ hh) ∗ (g.c ↦ₛ g.cb) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R)
    (Satisfies.of_eq h105 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (g.r0 21#5) (g.r0 22#5)
  refine Reach.mkC hrun hCL5 (f_dA hP hCL5 6 _ _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s6.1 s6.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL6; simp only [mkS_mem] at hCL6
  have h106 := s6.2.2
  generalize (Memory.write64 (Memory.write64 _ (g.T + 32#64) _) (g.T + 32#64 + 8#64) _) = m6
    at h106 hCL6 ⊢
  have s7 := A.stp_pair (a := g.T + 80#64) (b := g.T + 88#64) (u := gg) (w := hh)
    (F := memRegion (g.T + 96#64) 8 ∗
      ((g.T + 48#64) ↦₆₄ c1) ∗ ((g.T + 56#64) ↦₆₄ c2) ∗ ((g.T + 64#64) ↦₆₄ c3) ∗
      ((g.T + 72#64) ↦₆₄ c4) ∗ (g.T ↦₆₄ g.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ g.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ g.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.r0 22#5) ∗
      (g.c ↦ₛ g.cb) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R)
    (Satisfies.of_eq h106 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (g.r0 27#5) (g.r0 28#5)
  have e88 : g.T + 80#64 + 8#64 = g.T + 88#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mkC hrun hCL6 (f_dA hP hCL6 7 _ _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s7.1 s7.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  rw [e88]
  intro hCL7; simp only [mkS_mem] at hCL7
  have h107 := s7.2.2
  rw [e88] at h107
  generalize (Memory.write64 (Memory.write64 _ (g.T + 80#64) _) (g.T + 88#64) _) = m7
    at h107 hCL7 ⊢
  refine Reach.mk hrun (f_dA hP hCL7 8 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have rd9 : Readable m7 g.c g.cb := readable_of_rw (Satisfies.of_eq h107 (Q := (g.c ↦ₛ g.cb) ∗
    (memRegion (g.T + 96#64) 8 ∗
      ((g.T + 48#64) ↦₆₄ c1) ∗ ((g.T + 56#64) ↦₆₄ c2) ∗ ((g.T + 64#64) ↦₆₄ c3) ∗
      ((g.T + 72#64) ↦₆₄ c4) ∗ (g.T ↦₆₄ g.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ g.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ g.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.r0 22#5) ∗
      ((g.T + 80#64) ↦₆₄ g.r0 27#5) ∗ ((g.T + 88#64) ↦₆₄ g.r0 28#5) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R)) (by ac_rfl))
  have hcb := h.cb
  have c384 : g.c + 0x180#64 = g.c + BitVec.ofNat 64 384 := rfl
  have c392 : g.c + 0x180#64 + 8#64 = g.c + BitVec.ofNat 64 392 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mk hrun (f_dA hP hCL7 9 _ _ rfl (by rfl)) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false]
        rw [c384]; exact canRead_slice rd9 384 8 (by omega))
    (by simp (config := { decide := true }) only [upd_apply, if_false]
        rw [c392]; exact canRead_slice rd9 392 8 (by omega)), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [c392, c384, read64_val rd9 384 (by omega) _ h.fnE_read,
    read64_val rd9 392 (by omega) _ h.key_read]
  have c56 : g.c + 0x38#64 = g.c + BitVec.ofNat 64 56 := rfl
  have s56 : sl g.cb 56 8 = unpack64 (BitVec.ofNat 64 g.off) := by
    refine A.uAt8_inj _ (sl_length _ _ _ (by omega)) _ ?_
    rw [uAt_sl 8 g.cb 56 8 (Nat.le_refl _), h.lmsg0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := h.lim; omega
  refine Reach.mk hrun (f_dA hP hCL7 10 _ _ rfl (by rfl)) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false]
        rw [c56]; exact canRead_slice rd9 56 8 (by omega)), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [c56, read64_val rd9 56 (by omega) _ s56]
  refine Reach.mk hrun (f_dA hP hCL7 11 _ _ rfl (by rfl)) ?_
  rw [A.ex_adds _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3]
  refine Reach.mk hrun (f_dA hP hCL7 12 _ _ rfl (by rfl)) ?_
  rw [A.ex_ccmpR _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have lim := h.lim
  refine Reach.mk hrun (f_dA hP hCL7 13 _ _ rfl (by rfl)) ?_
  rw [ex_bcond, A.hi_limit, if_neg (by
    rw [decide_eq_true_eq]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega), pc4]
  rw [show BitVec.ofNat 64 g.off + BitVec.ofNat 64 g.N = BitVec.ofNat 64 (g.off + g.N) from
    (BitVec.ofNat_add _ _).symm]
  -- stp x23, x24, [sp, #48]
  have e56 : g.T + 48#64 + 8#64 = g.T + 56#64 := by rw [BitVec.add_assoc]; rfl
  have s8 := A.stp_pair (a := g.T + 48#64) (b := g.T + 56#64) (u := c1) (w := c2)
    (F := memRegion (g.T + 96#64) 8 ∗ ((g.T + 64#64) ↦₆₄ c3) ∗
      ((g.T + 72#64) ↦₆₄ c4) ∗ (g.T ↦₆₄ g.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ g.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ g.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.r0 22#5) ∗
      ((g.T + 80#64) ↦₆₄ g.r0 27#5) ∗ ((g.T + 88#64) ↦₆₄ g.r0 28#5) ∗
      (g.c ↦ₛ g.cb) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R)
    (Satisfies.of_eq h107 (by ac_rfl)) e56.symm (g.r0 23#5) (g.r0 24#5)
  refine Reach.mkC hrun hCL7 (f_dB hP hCL7 0 60860 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s8.1 s8.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  rw [e56]
  intro hCL8; simp only [mkS_mem] at hCL8
  have h108 := s8.2.2
  rw [e56] at h108
  generalize (Memory.write64 (Memory.write64 _ (g.T + 48#64) _) (g.T + 56#64) _) = m8
    at h108 hCL8 ⊢
  refine Reach.mk hrun (f_dB hP hCL8 1 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3]
  have e72 : g.T + 64#64 + 8#64 = g.T + 72#64 := by rw [BitVec.add_assoc]; rfl
  have s9 := A.stp_pair (a := g.T + 64#64) (b := g.T + 72#64) (u := c3) (w := c4)
    (F := memRegion (g.T + 96#64) 8 ∗ ((g.T + 48#64) ↦₆₄ g.r0 23#5) ∗
      ((g.T + 56#64) ↦₆₄ g.r0 24#5) ∗ (g.T ↦₆₄ g.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ g.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ g.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ g.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ g.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ g.r0 22#5) ∗
      ((g.T + 80#64) ↦₆₄ g.r0 27#5) ∗ ((g.T + 88#64) ↦₆₄ g.r0 28#5) ∗
      (g.c ↦ₛ g.cb) ∗ ((g.T + 104#64) ↦ₛ ls) ∗
      bytesIn g.roK g.kp g.ks ∗ ioMid g.io g.ip g.op g.x g.o g.y 0 ∗ g.D ∗ g.R)
    (Satisfies.of_eq h108 (by ac_rfl)) e72.symm (g.r0 25#5) (g.r0 26#5)
  refine Reach.mkC hrun hCL8 (f_dB hP hCL8 2 _ _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s9.1 s9.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  rw [e72]
  intro hCL9; simp only [mkS_mem] at hCL9
  have h109 := s9.2.2
  rw [e72] at h109
  generalize (Memory.write64 (Memory.write64 _ (g.T + 64#64) _) (g.T + 72#64) _) = m9
    at h109 hCL9 ⊢
  refine Reach.mk hrun (f_dB hP hCL9 3 _ _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- the memory is now that of the main part
  have hm : Mem g 0 m9 g.cb ls := by
    refine Satisfies.of_eq h109 ?_
    unfold Sav A.Cells4
    rw [show g.T + BitVec.ofNat 64 80 + 8#64 = g.T + 88#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sepConj_assoc, BitVec.reduceOfNat]
    ac_rfl
  clear h101 h105 h106 h107 h108 h109 h6
  have rc := Run.Mem.rdC hm
  have c380 : g.c + 0x17c#64 = g.c + BitVec.ofNat 64 380 := rfl
  obtain ⟨α, hα⟩ : ∃ α, α = uAt 4 g.cb 380 := ⟨_, rfl⟩
  have hα32 : α < 2 ^ 32 := by
    have := (m9.read32 (g.c + BitVec.ofNat 64 380)).isLt
    rw [A.read32_uAt rc 380 (by omega)] at this
    omega
  have s380 := sl4_of_uAt g.cb 380 α (by omega) hα.symm hα32
  refine Reach.mk hrun (f_dB hP hCL9 4 _ _ rfl (by rfl)) ?_
  rw [A.ex_ldrw _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]
        rw [c380]; exact canRead_slice rc 380 4 (by omega)), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [c380, read32_val rc 380 (by omega) _ s380]
  have w := Run.Mem.c64 hm 56 (by omega) (BitVec.ofNat 64 (g.off + g.N))
  refine Reach.mkC hrun hCL9 (f_dB hP hCL9 5 _ _ rfl (by rfl)) ?_
  rw [ex_str64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]
        rw [c56]; exact w.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [c56]
  intro hCL10; simp only [mkS_mem] at hCL10
  have hm10 : Mem g 0 (m9.write64 (g.c + BitVec.ofNat 64 56) (BitVec.ofNat 64 (g.off + g.N)))
      (cb1 g) ls := w.2
  generalize m9.write64 (g.c + BitVec.ofNat 64 56) (BitVec.ofNat 64 (g.off + g.N)) = m10
    at hm10 hCL10 ⊢
  refine Reach.mk hrun (f_dB hP hCL10 6 _ _ rfl (by rfl)) ?_
  rw [A.ex_cbzW _ _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, trunc32_zext]
  have z : (decide (BitVec.ofNat 32 α = 0#32) != false) = decide (α = 0) := by
    rw [Bool.bne_false]
    apply decide_eq_decide.mpr
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hα32]
    rfl
  rw [z]
  by_cases hz : α = 0
  · rw [if_pos (by simpa using hz), A.br_to _ _ _ 60984 (by rfl)]
    refine at_c38 h hF _ _ _ m10 _ hrun ?_ hv hCL10 ls hls (by rw [← hα]; exact hz) ?_ ?_ ?_ hm10
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · rw [if_neg (by simpa using hz), pc4]
    have hares : uAt 4 g.cb 380 ≠ 0 := by rw [← hα]; exact hz
    refine Reach.mk hrun (f_dB hP hCL10 7 _ _ rfl (by rfl)) ?_
    rw [A.ex_cbnz64 _ (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3]
    by_cases hN : g.N = 0
    · rw [if_pos (by rw [hN]), pc4]
      refine at_gmult h hF _ _ _ m10 _ hrun ?_ hv hCL10 ls hls hares hN hm10
      refine ⟨?_, ?_, ?_⟩ <;>
        simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · have nz : BitVec.ofNat 64 g.N ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact hN this
      rw [if_neg nz, A.br_to _ _ _ 61656 (by rfl)]
      refine at_ed8 h hF _ _ _ m10 _ hrun ?_ hv hCL10 ls hls hares hN ?_ ?_ ?_ hm10
      · refine ⟨?_, ?_, ?_⟩ <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      all_goals simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3]

theorem sym_dec : lookup "CRYPTO_gcm128_decrypt" opensslDebianAesGcmAllText.symbols = some 60804 := by
  decide +kernel

theorem exp_dec : "CRYPTO_gcm128_decrypt" ∈ opensslDebianAesGcmAllLib.exports := by
  unfold opensslDebianAesGcmAllLib; decide +kernel

theorem decrypt_ok : publicOk "CRYPTO_gcm128_decrypt" (gcmCryptSpec false false 224 gcmRepAll) := by
  refine publicOk_ofW 60804 exp_dec sym_dec (A.mem_of_lookup sym_dec) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpreW hal hCL
  obtain ⟨cfg, roK, kp, ks, key, iv, A, ct, io, x, o⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  obtain ⟨hrc0, hbro, R', hY⟩ := split_ctx_pre (Rep := gcmRepAll) hpreW
  have hrc : UserSpace.Range (s0.regs.regs 0#5) 448 := hrc0
  have hpre := unwithin hpreW
  simp only [gcmCryptSpec, gcmCtx, e0, e1, e2, e3, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcfg, hks, hlen, holen, hlim, _⟩, hpre⟩ := hpre
  haveI := hasBits_of hcfg
  have hY2 := within_split' hY
  have hrk : UserSpace.Range kp ks.length :=
    rng_bytesIn (F := UserSpace.within (ioPre io (s0.readReg64 .x1) (s0.readReg64 .x2) x o ∗
      stackFrame s0 224) ∗ R') hY2 (by rw [keyOk_len' _ hks]; omega)
  have hY3 := within_split' (Satisfies.of_eq hY2 (by ac_rfl) :
    s0.mem ⊨ UserSpace.within (ioPre io (s0.readReg64 .x1) (s0.readReg64 .x2) x o ∗
      stackFrame s0 224) ∗ (UserSpace.within (bytesIn roK kp ks) ∗ R'))
  have hio := io_ranges (F := UserSpace.within (stackFrame s0 224) ∗
    (UserSpace.within (bytesIn roK kp ks) ∗ R')) holen hY3
  have hrs256 : UserSpace.Range (s0.sp - BitVec.ofNat 64 224) 224 :=
    rng_stack (F := UserSpace.within (ioPre io (s0.readReg64 .x1) (s0.readReg64 .x2) x o) ∗
      (UserSpace.within (bytesIn roK kp ks) ∗ R')) (Satisfies.of_eq hY3 (by ac_rfl)) (by omega)
  have hrs : UserSpace.Range (s0.sp - BitVec.ofNat 64 144 - BitVec.ofNat 64 80) 80 := by
    have e : s0.sp - BitVec.ofNat 64 144 - BitVec.ofNat 64 80 = s0.sp - BitVec.ofNat 64 224 := by
      rw [BitVec.sub_sub]; rfl
    rw [e]; exact Range_mono hrs256 (by omega)
  rw [sepExists_sepConj, sat_sepExists] at hpre
  obtain ⟨cb, hpre⟩ := hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hrep⟩, hpre⟩ := hpre
  let g : Run :=
    ⟨cfg, pl, ex, s0, R, roK, kp, ks, key, iv, A, ct, io, x, o, cb, 144⟩
  have h : Hyp cpu g :=
    ⟨hE, hcb, hrep, hks, hcfg, hrc, hbro, hrk, fun hx => (hio hx).1, fun hx => (hio hx).2, hrs,
      hlen, holen, hlim, hal, hrun, (by decide : 144 % 16 = 0 ∧ 144 ≤ 144 ∧ 144 < 2 ^ 32)⟩
  refine entry h rfl hpc hCL ?_
  rw [← ioMid_zero]
  have hm := sat_sep_mono (Satisfies.of_eq hpre (Q := stackFrame s0 (144 + 80) ∗ ((s0.regs.regs 0#5 ↦ₛ cb) ∗
    bytesIn roK kp ks ∗ ioPre io (s0.regs.regs 1#5) (s0.regs.regs 2#5) x o ∗ roData pl ∗ R))
    (by ac_rfl)) (frame_split s0 144 (by decide))
  exact Satisfies.of_eq hm (by simp only [Run.D, g]; ac_rfl)

end AesGcm128.D.Dec

end
end

section
section
open AesGcmDebianAll

theorem AesGcmDebianAll.gcm_decrypt_ok_dev :
    publicOk "CRYPTO_gcm128_decrypt" (gcmCryptSpec false false 224 gcmRepAll) :=
  AesGcm128.D.Dec.decrypt_ok

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "CRYPTO_gcm128_decrypt" (gcmCryptSpec false false 224 gcmRepAll) := by
  apply AesGcmDebianAll.gcm_decrypt_ok_dev <;> assumption

end
