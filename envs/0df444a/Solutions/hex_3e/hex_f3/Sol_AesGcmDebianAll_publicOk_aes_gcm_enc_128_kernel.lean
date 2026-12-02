-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:32:25.994077+00:00
-- url     : https://prove2.me/submissions/c800b23c-e911-4fec-b43f-c5d0f47d298f

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_1f.hex_f5.Def_PlnF000
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_ff.hex_ec.Thm_AesGcmPlain_E128_e128_core_pf

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.SepCore
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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
-- module Solutions.AesGcmDebianAllPlainE.Fw.Pieces
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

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

end Arm64
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Region
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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
-- module Solutions.AesGcmDebianAllPlainE.Fw.Mem64
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

/-- Byte `i` of `unpack64 v`. -/
theorem unpack64_getElem (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (unpack64 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
  interval_cases i <;> rfl

end Arm64
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.MkS
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Exec
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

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

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Program
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Int
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Vec
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.Run
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {is : List Instr}
    (h : gateOk is = true) : ∀ i ∈ is, Gate cpu i := by
  intro i hi
  simp only [gateOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i hi
  refine Gate.of_has hcpu (fun b hb => ?_) (fun rt hrt => ?_)
  · simpa using h1 b hb
  · subst hrt; simp [noMidr] at h2

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

theorem good_ldp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.ldpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_stp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.stpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem writeReg64_status (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).status = s.status := by
  have := wbk_status s (some (r, x)); exact this
theorem writeReg64_pc (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).pc = s.pc := by
  have := wbk_pc s (some (r, x)); exact this

theorem good_ldpx (a b : Reg) (addr : AddrMode) : Good (.ldp .W64 false a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.readSized, State.writeReg] <;> rfl
  · simp only [eff, State.advancePC, writeReg64_status, wbk_status]
  · simp only [eff, State.advancePC, writeReg64_pc, wbk_pc]

theorem good_stpx (a b : Reg) (addr : AddrMode) : Good (.stp .W64 a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.writeSized] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 79792 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : opensslDebianAesGcmAllText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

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

/-! ## The plain kernels' extra shapes -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.Run2
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {cpu : V2.Cpu} {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → (∀ i ∈ is, Gate cpu i) →
      s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach cpu p s' Q) is s → Reach cpu p s Q
  | [], s, _, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hgt, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    refine Reach.exec hrun h0 (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach cpu (P pl ex) s' Q) is s)
    (hgk : gateOk is = true := by decide +kernel) : Reach cpu (P pl ex) s Q := by
  refine reach_chain' is s hg (gate_of_ok hcpu hgk) hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-! ## The signed conditions after `cmp a, b` -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.Kdec.Base.Ctr
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

theorem chunks16_length (x : List (BitVec 8)) (n : Nat) (hx : x.length = 16 * n) :
    (chunks16 x).length = n := by
  simp [chunks16, hx]; omega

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

/-! ## Counter mode, block by block -/

theorem incN_zero (c : BitVec 128) : incN 0 c = c := by rw [incN]

theorem incN_succ' (k : Nat) (c : BitVec 128) : incN (k + 1) c = inc32 (incN k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (inc32 c)

theorem gctr_fold (E : BitVec 128 → List (BitVec 8)) (c : BitVec 128) (L : List (List (BitVec 8))) :
    ∀ (k : Nat) (acc : List (BitVec 8)),
    (L.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
      (acc.1 ++ xorBytes Xi (E acc.2), inc32 acc.2)) (acc, incN k c)).1 =
    acc ++ ((L.zipIdx k).flatMap fun p => xorBytes p.1 (E (incN p.2 c))) := by
  induction L with
  | nil => intro k acc; simp
  | cons a L ih =>
    intro k acc
    simp only [List.foldl_cons, ← incN_succ', List.zipIdx_cons, List.flatMap_cons]
    rw [ih (k + 1), List.append_assoc]

/-- `GCTR` block by block. -/
theorem gctr_eq_flatMap (key x : List (BitVec 8)) (icb : BitVec 128) :
    gctr key icb x =
      (chunks16 x).zipIdx.flatMap fun p => xorBytes p.1 (encrypt key (bytesOfBlock (incN p.2 icb))) := by
  have h := gctr_fold (fun b => encrypt key (bytesOfBlock b)) icb (chunks16 x) 0 []
  rw [incN_zero, List.nil_append] at h
  exact h

theorem incN_add (a b : Nat) (c : BitVec 128) : incN (a + b) c = incN b (incN a c) := by
  induction a generalizing c with
  | zero => simp [incN]
  | succ a ih => rw [Nat.succ_add]; exact ih (inc32 c)

theorem ctrFlat_append (E : BitVec 128 → List (BitVec 8)) (icb : BitVec 128)
    (A B : List (List (BitVec 8))) :
    ((A ++ B).zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) =
      (A.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) ++
      (B.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 (incN A.length icb)))) := by
  rw [List.zipIdx_append, List.flatMap_append, Nat.zero_add]
  congr 1
  rw [List.zipIdx_eq_map_add (l := B) (i := A.length), List.flatMap_map]
  congr 1
  funext p
  simp only [Prod.map, id_eq, incN_add]

/-- `GCTR` splits at a block boundary, the second part starting at the advanced counter. -/
theorem gctr_append (key a b : List (BitVec 8)) (icb : BitVec 128) (n : Nat) (ha : a.length = 16 * n) :
    gctr key icb (a ++ b) = gctr key icb a ++ gctr key (incN n icb) b := by
  have h := ctrFlat_append (fun c => encrypt key (bytesOfBlock c)) icb (chunks16 a) (chunks16 b)
  rw [chunks16_length a n ha, ← chunks16_append a b n ha] at h
  exact (gctr_eq_flatMap key (a ++ b) icb).trans (h.trans (by
    exact congrArg₂ (· ++ ·) (gctr_eq_flatMap key a icb).symm
      (gctr_eq_flatMap key b (incN n icb)).symm))

theorem gctr_block (key x : List (BitVec 8)) (icb : BitVec 128) (hx : x.length = 16) :
    gctr key icb x = xorBytes x (encrypt key (bytesOfBlock icb)) := by
  have h : chunks16 x = [x] := by
    unfold chunks16
    rw [show (x.length + 15) / 16 = 1 by omega]
    simp [List.take_of_length_le (Nat.le_of_eq hx)]
  rw [gctr_eq_flatMap, h]
  simp [incN]

/-! ## The code's counter -/

/-! ## GHASH over byte strings -/

theorem bytesOfBlock_blockOfBytes (bs : List (BitVec 8)) (h : bs.length = 16) :
    bytesOfBlock (blockOfBytes bs) = bs := by
  match bs, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    unfold bytesOfBlock
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < 16 := by simpa using hk2
    rw [List.getElem_map, List.getElem_range]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', blockOfBytes, List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    interval_cases k <;> interval_cases j <;> simp

/-! ## Aggregated GHASH -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainE.Kdec.Base.Aes
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Fips197


/-! ## On byte lists -/


/-! ## The cipher -/

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

theorem encrypt_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (p : List (BitVec 8)) :
    (encrypt key p).length = 16 := by
  obtain ⟨hk, hl, ht, _⟩ := h
  have hr : rounds key.length ≤ 14 := by rcases hk with h | h | h <;> simp [rounds, h]
  have he : (expandedKey key).length = 16 * (rounds key.length + 1) := by
    rw [← ht, List.length_take, hl]; omega
  unfold encrypt cipher
  simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, he]
  have : ∀ l : List (BitVec 8), (shiftRows l).length = 16 := fun l => by simp [shiftRows]
  rw [this]; omega

theorem gctr_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (x : List (BitVec 8)) :
    ∀ (n : Nat) (c : BitVec 128), x.length = 16 * n → (Sp80038D.gctr key c x).length = x.length := by
  intro n
  induction n generalizing x with
  | zero =>
    intro c hx
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ n ih =>
    intro c hx
    have h1 : (x.take 16).length = 16 := by rw [List.length_take]; omega
    have h2 : (x.drop 16).length = 16 * n := by rw [List.length_drop]; omega
    conv_lhs => rw [← List.take_append_drop 16 x]
    rw [gctr_append key (x.take 16) (x.drop 16) c 1 (by omega), List.length_append,
      gctr_block key (x.take 16) c h1, ih (x.drop 16) _ h2, xorBytes, List.length_zipWith,
      encrypt_length h, h1, h2]
    omega

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Mem
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

/-! ## Reading -/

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

/-! ## Writing -/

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

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Call
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

/-! ## Judgments -/

theorem internalOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R := by
    have h1 : s0.mem ⊨ (UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl)) ∗ R := hpre
    have h2 := sat_sep_mono h1 (show UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ⊢
      ((spec cpu pl).pre x s0 ∗ roData pl) from
        SepProp.entails_iff.mpr fun _ hh => hh.1)
    exact Satisfies.of_eq h2 (by simp only [sepConj_assoc])
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩

theorem publicOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmAllLib.exports)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    publicOk name spec :=
  ⟨hexp, internalOk_of off hsym hmem h⟩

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

/-! ## Hooks -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.PEnds
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The ends of the plain kernels: entry branch, prologue, epilogue

All six `aes_gcm_{enc,dec}_*_kernel` functions share
* `+0x0 bti c; +0x4 cbz x1, …` (`reach_entry`);
* the prologue `+0x8 … +0x28` (nine words, `prologue_run`): `stp x19, x20, [sp, #-0x70]!`,
  `mov x16, x4`, `mov x8, x5`, `stp x21, x22 / x23, x24` at `sp + 0x10 / 0x20`, and
  `stp d8 … d15` at `sp + 0x30 … 0x60`;
* the epilogue (eight words, `reach_epilogue`): `ldp x21, x22 / x23, x24`, `ldp d8 … d15`,
  `ldp x19, x20, [sp], #0x70`, `ret`.

The frame is the 112 bytes below the entry `sp`; byte `8 j` of it holds saved register `j`
(`savedVal`: `x19 … x24`, then the low halves of `v8 … v15`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-! ## Stores keep the anonymous bit and never set `lazyFree` -/

theorem WOk.trans {a b c : Memory} (h : WOk a b) (k : WOk b c) : WOk a c :=
  ⟨fun x => (k.anon x).trans (h.anon x), fun x y => h.lazy x (k.lazy x y)⟩

theorem wok_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : WOk m (m.write8 x v) := by
  refine ⟨fun a => Memory.isAnon_write8' m x a v, fun a h => ?_⟩
  by_cases e : a = x
  · subst e; rw [Memory.isLazyFree_write8_same'] at h; cases h
  · rwa [Memory.isLazyFree_write8_ne' _ _ e] at h

theorem wok_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : WOk m (m.write64 x v) := by
  unfold Memory.write64
  dsimp only
  exact ((((((((wok_write8 _ _ _).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _))

/-! ## Bytes -/

theorem off_ne (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    a + BitVec.ofNat 64 x ≠ a + BitVec.ofNat 64 y := by
  intro e
  have := congrArg BitVec.toNat (BitVec.add_right_inj a |>.mp e)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]

theorem read64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 8 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read64 a = m.read64 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have e : ∀ n : Memory, (n.read64 a).getLsbD i =
      (n.read8 (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
    intro n
    rw [← read64_byte n a (i / 8) (by omega)]
    simp [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
      -BitVec.getLsbD_eq_getElem]
  rw [e, e, read8_cells (h (i / 8) (by omega))]

theorem fp_w64_cells (m : Memory) (a b : BitVec 64) (v : BitVec 64)
    (h : ∀ j, j < 8 → b ≠ a + BitVec.ofNat 64 j) : (m.write64 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  simp only [Memory.write64, Memory.write8, BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7,
    if_false]

theorem fp_w64_perm (m : Memory) (a b : BitVec 64) (v : BitVec 64) :
    (m.write64 a v).perm b = m.perm b := by
  simp only [Memory.write64, Memory.perm_write8']

theorem fp_w64_in (m : Memory) (a : BitVec 64) (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  interval_cases j <;>
  simp (disch := (rw [Ne, BitVec.add_right_inj]; decide)) only [Memory.write64,
    Memory.read8_write8_ne', Memory.read8_write8_same']

theorem fp_ext_bytes8 (v w : BitVec 64)
    (h : ∀ j, j < 8 → v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
    -BitVec.getLsbD_eq_getElem] using this

theorem fp_read64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v :=
  fp_ext_bytes8 _ _ fun j hj => by rw [read64_byte _ _ _ hj, fp_w64_in _ _ _ _ hj]

theorem fpw_eq (m : Memory) (b : BitVec 64) (o : Nat) (x y : BitVec 64) :
    (m.write64 (b + BitVec.ofNat 64 o) x).write64 (b + BitVec.ofNat 64 o + 8#64) y =
      fpw m b o x y := by
  unfold fpw; rw [add_add_ofNat]

theorem pw_eq0 (m : Memory) (b : BitVec 64) (x y : BitVec 64) :
    (m.write64 b x).write64 (b + 8#64) y = fpw m b 0 x y := by
  unfold fpw
  rw [show b + BitVec.ofNat 64 0 = b from BitVec.add_zero b]

theorem fpw_cells (m : Memory) (b : BitVec 64) (o : Nat) (x y a : BitVec 64)
    (h : ∀ j, j < 16 → a ≠ b + BitVec.ofNat 64 (o + j)) : (fpw m b o x y).cells a = m.cells a := by
  unfold fpw
  rw [fp_w64_cells _ _ _ _ (fun j hj => by
      rw [add_add_ofNat, show o + 8 + j = o + (8 + j) by omega]; exact h (8 + j) (by omega)),
    fp_w64_cells _ _ _ _ (fun j hj => by rw [add_add_ofNat]; exact h j (by omega))]

theorem fpw_perm (m : Memory) (b : BitVec 64) (o : Nat) (x y a : BitVec 64) :
    (fpw m b o x y).perm a = m.perm a := by
  unfold fpw; rw [fp_w64_perm, fp_w64_perm]

theorem fpw_wok (m : Memory) (b : BitVec 64) (o : Nat) (x y : BitVec 64) : WOk m (fpw m b o x y) :=
  (wok_write64 _ _ _).trans (wok_write64 _ _ _)

theorem fpw_mono (m : Memory) (b : BitVec 64) (o : Nat) (x y : BitVec 64) : Mono m (fpw m b o x y) :=
  (mono_write64 _ _ _).trans (mono_write64 _ _ _)

theorem fpw_other (m : Memory) (b : BitVec 64) (o k : Nat) (x y : BitVec 64) (hk : k + 8 ≤ 112)
    (ho : o + 16 ≤ 112) (hd : k + 8 ≤ o ∨ o + 16 ≤ k) :
    (fpw m b o x y).read64 (b + BitVec.ofNat 64 k) = m.read64 (b + BitVec.ofNat 64 k) :=
  read64_congr fun j hj => fpw_cells _ _ _ _ _ _ fun i hi => by
    rw [add_add_ofNat]; exact off_ne b (by omega) (by omega) (by omega)

theorem fpw_lo (m : Memory) (b : BitVec 64) (o k : Nat) (x y : BitVec 64) (ho : o + 16 ≤ 112)
    (hk : k = o) : (fpw m b o x y).read64 (b + BitVec.ofNat 64 k) = x := by
  subst hk
  unfold fpw
  rw [read64_congr (m := m.write64 (b + BitVec.ofNat 64 k) x) fun j hj =>
    fp_w64_cells _ _ _ _ fun i hi => by
      rw [add_add_ofNat, add_add_ofNat]; exact off_ne b (by omega) (by omega) (by omega)]
  exact fp_read64_same _ _ _

theorem fpw_hi (m : Memory) (b : BitVec 64) (o k : Nat) (x y : BitVec 64) (hk : k = o + 8) :
    (fpw m b o x y).read64 (b + BitVec.ofNat 64 k) = y := by
  subst hk; unfold fpw; exact fp_read64_same _ _ _


/-! ## Entry -/

/-- `bti c; cbz x1, …` with a nonzero bit length, for the kernel at text offset `K`. -/
theorem reach_entry {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {K : Nat} {w : BitVec 32} {off : BitVec 64}
    (S1 : Slice K [0xd503245f#32, w]) (hw : decode w = some (.cbz .W64 false (.gpr 1#5) off))
    (R1 : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < K ∨ K + 8 ≤ r.off)) = true)
    (hK : K % 4 = 0 ∧ K + 8 ≤ 79792)
    (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 K) (h1 : s.regs.regs 1#5 ≠ 0#64)
    (k : Reach cpu (P pl ex) { s with pc := pl.base + BitVec.ofNat 64 (K + 8) } Q) :
    Reach cpu (P pl ex) s Q := by
  have f0 : (P pl ex).fetchMem s.mem (pl.base + BitVec.ofNat 64 K) = some (.hint 0x22#7) :=
    fetch_slice hP hCL S1 0 K (by rfl) ⟨by omega, hK.1, by omega⟩
      (relocAt_none_of_range R1 (Nat.le_refl _) (by omega)) (by decide +kernel)
  have f1 : (P pl ex).fetchMem s.mem (pl.base + BitVec.ofNat 64 (K + 4)) =
      some (.cbz .W64 false (.gpr 1#5) off) :=
    fetch_slice hP hCL S1 1 (K + 4) (by rfl) ⟨by omega, by omega, by omega⟩
      (relocAt_none_of_range R1 (by omega) (by omega)) hw
  have hcpu : CpuHas [] cpu := cpuHas_nil cpu
  rw [← mkS_self s, hpc]
  refine Reach.mk hrun f0 ?_
  rw [ex_hint, pc4]
  refine Reach.mk hrun f1 ?_
  rw [ex_cbz 1#5 (by decide), if_neg h1, pc4]
  exact k

/-! ## Prologue -/

theorem dPro : wPro.map decode = iPro.map some := by decide +kernel
theorem gPro : ∀ i ∈ iPro, Good i :=
  good_cons (good_stpx _ _ _) <| good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <|
  good_cons (good_pure fun _ _ => ⟨rfl, rfl, rfl⟩) <| good_cons (good_stpx _ _ _) <|
  good_cons (good_stpx _ _ _) <| good_cons (good_stp _ _ _ _) <| good_cons (good_stp _ _ _ _) <|
  good_cons (good_stp _ _ _ _) <| good_cons (good_stp _ _ _ _) good_nil

theorem fp_al (x : BitVec 64) (h : (x &&& 0b1111#64) = 0#64) :
    ((x - 112#64) &&& 0b1111#64) = 0#64 := by
  have e : ∀ y : BitVec 64, (y &&& 0b1111#64) = 0#64 ↔ y.toNat % 16 = 0 := by
    intro y
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    rw [show (0b1111#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
  rw [e] at h ⊢
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem eff_stpX_pre (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.stp .W64 (.gpr a) (.gpr c) (.PreIndex .sp o)) t
    t'.regs.regs = t.regs.regs ∧ t'.sp = t.sp + o ∧ t'.vregs.regs = t.vregs.regs ∧
      t'.pstate = t.pstate ∧
      t'.mem = (t.mem.write64 (t.sp + o) (t.readReg64 (.gpr a))).write64 (t.sp + o + 8#64)
        (t.readReg64 (.gpr c)) := by
  intro t'
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem eff_stpX_off (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp o)) t
    t'.regs.regs = t.regs.regs ∧ t'.sp = t.sp ∧ t'.vregs.regs = t.vregs.regs ∧
      t'.pstate = t.pstate ∧
      t'.mem = (t.mem.write64 (t.sp + o) (t.readReg64 (.gpr a))).write64 (t.sp + o + 8#64)
        (t.readReg64 (.gpr c)) := by
  intro t'
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem eff_stpD_off (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.stpSimd .D64 a c (.Offset .sp o)) t
    t'.regs.regs = t.regs.regs ∧ t'.sp = t.sp ∧ t'.vregs.regs = t.vregs.regs ∧
      t'.pstate = t.pstate ∧
      t'.mem = (t.mem.write64 (t.sp + o) ((t.vregs.regs a).truncate 64)).write64 (t.sp + o + 8#64)
        ((t.vregs.regs c).truncate 64) := by
  intro t'
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fp_or_zero_shl (x : BitVec 64) : 0#64 ||| (x <<< 0) = x := by
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

theorem eff_mov16 (t : State) :
    let t' := eff (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 4#5) .LSL 0) t
    t'.regs.regs = upd t.regs.regs 16#5 (t.regs.regs 4#5) ∧ t'.sp = t.sp ∧
      t'.vregs.regs = t.vregs.regs ∧ t'.pstate = t.pstate ∧ t'.mem = t.mem := by
  intro t'
  have e : t'.regs.regs = upd t.regs.regs 16#5 (0#64 ||| (t.regs.regs 4#5 <<< 0)) := rfl
  rw [fp_or_zero_shl] at e
  exact ⟨e, rfl, rfl, rfl, rfl⟩

theorem eff_mov8 (t : State) :
    let t' := eff (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 5#5) .LSL 0) t
    t'.regs.regs = upd t.regs.regs 8#5 (t.regs.regs 5#5) ∧ t'.sp = t.sp ∧
      t'.vregs.regs = t.vregs.regs ∧ t'.pstate = t.pstate ∧ t'.mem = t.mem := by
  intro t'
  have e : t'.regs.regs = upd t.regs.regs 8#5 (0#64 ||| (t.regs.regs 5#5 <<< 0)) := rfl
  rw [fp_or_zero_shl] at e
  exact ⟨e, rfl, rfl, rfl, rfl⟩

theorem readGpr (t : State) (r : BitVec 5) (h : r ≠ 31#5) : t.readReg64 (.gpr r) = t.regs.regs r := by
  simp [State.readReg64, RegFile.read, h]

section
variable {pl : Placement} {ex : String → Option (State → State)}

/-- **Prologue** `+0x8 … +0x28` of the plain kernel at text offset `K`. -/
theorem prologue_run {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {K : Nat}
    (S : Slice (K + 8) wPro) (hK : K % 4 = 0 ∧ K + 44 ≤ 79792)
    (R : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < K + 8 ∨ K + 8 + 4 * wPro.length ≤ r.off)) = true)
    (s : State)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 (K + 8)) (hrun : s.status = .Running)
    (hCL : (P pl ex).CodeLoaded s.mem) (hal : (s.sp &&& 0b1111#64) = 0#64)
    (hw : Wr s.mem (s.sp - 112#64) 112) (Q : State → Prop)
    (k : ∀ t, AtPro pl ex K s t → Reach cpu (P pl ex) t Q) :
    Reach cpu (P pl ex) s Q := by
  generalize hbdef : s.sp - 112#64 = b at hw
  have hb : s.sp + 0xffffffffffffff90#64 = b := by rw [← hbdef]; bv_omega
  have hb16 : b &&& 0b1111#64 = 0#64 := by rw [← hbdef]; exact fp_al _ hal
  have hal0 : s.spAligned = true := by simp [State.spAligned, hal]
  have al : ∀ t : State, t.sp = b → t.spAligned = true := fun t ht => by
    simp [State.spAligned, ht, hb16]
  have two : ∀ (m : Memory), Mono s.mem m → ∀ k : Nat, k + 16 ≤ 112 →
      m.canWrite (b + BitVec.ofNat 64 k) 8 = true ∧
      m.canWrite (b + BitVec.ofNat 64 k + 8#64) 8 = true := fun m hm k hk => by
    refine ⟨(hm _ _).2 (hw k 8 (by omega)), ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hm _ _).2 (hw (k + 8) 8 (by omega))
  refine reach_block' hcpu hP S dPro gPro (by omega) (by simp [wPro]; omega) R hrun hCL hpc ?_
  unfold iPro
  have c0 := two s.mem (Mono.refl _) 0 (by omega)
  rw [show b + BitVec.ofNat 64 0 = b by simp] at c0
  -- stp x19, x20, [sp, #-0x70]!
  refine ⟨⟨hal0, ?_⟩, ?_⟩
  · show s.mem.canWrite (s.sp + 0xffffffffffffff90#64) 8 = true ∧
      s.mem.canWrite (s.sp + 0xffffffffffffff90#64 + 8#64) 8 = true
    rw [hb]; exact c0
  obtain ⟨r1, p1, v1, q1, m1⟩ := eff_stpX_pre s 19#5 20#5 0xffffffffffffff90#64
  rw [hb, pw_eq0, readGpr s 19#5 (by decide), readGpr s 20#5 (by decide)] at m1
  rw [hb] at p1
  generalize eff (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.PreIndex .sp 0xffffffffffffff90#64)) s = t1
    at r1 p1 v1 q1 m1 ⊢
  -- mov x16, x4; mov x8, x5
  refine ⟨trivial, ?_⟩
  obtain ⟨r2, p2, v2, q2, m2⟩ := eff_mov16 t1
  generalize eff (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 4#5) .LSL 0) t1 = t2
    at r2 p2 v2 q2 m2 ⊢
  refine ⟨trivial, ?_⟩
  obtain ⟨r3, p3, v3, q3, m3⟩ := eff_mov8 t2
  generalize eff (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 5#5) .LSL 0) t2 = t3
    at r3 p3 v3 q3 m3 ⊢
  have sp3 : t3.sp = b := by rw [p3, p2, p1]
  have em3 : t3.mem = t1.mem := by rw [m3, m2]
  have M3 : Mono s.mem t3.mem := by rw [em3, m1]; exact fpw_mono _ _ _ _ _
  have er3 : t3.regs.regs = upd (upd s.regs.regs 16#5 (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5) := by
    rw [r3, r2, r1, upd_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 16#5)]
  have g3 : ∀ r : BitVec 5, r ≠ 31#5 → r ≠ 16#5 → r ≠ 8#5 → t3.readReg64 (.gpr r) = s.regs.regs r :=
    fun r h31 h16 h8 => by rw [readGpr t3 r h31, er3, upd_ne _ _ h8, upd_ne _ _ h16]
  -- stp x21, x22, [sp, #0x10]
  refine ⟨⟨al _ sp3, by
    show t3.mem.canWrite (t3.sp + 0x10#64) 8 = true ∧
      t3.mem.canWrite (t3.sp + 0x10#64 + 8#64) 8 = true
    rw [sp3]; exact two _ M3 16 (by omega)⟩, ?_⟩
  obtain ⟨r4, p4, v4, q4, m4⟩ := eff_stpX_off t3 21#5 22#5 0x10#64
  rw [sp3, g3 21#5 (by decide) (by decide) (by decide), g3 22#5 (by decide) (by decide) (by decide),
    show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, fpw_eq, em3] at m4
  generalize eff (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x10#64)) t3 = t4
    at r4 p4 v4 q4 m4 ⊢
  have sp4 : t4.sp = b := p4.trans sp3
  have M4 : Mono s.mem t4.mem := by rw [m4]; exact (M3.trans (by rw [em3]; exact Mono.refl _)).trans (fpw_mono _ _ _ _ _)
  have g4 : ∀ r : BitVec 5, r ≠ 31#5 → r ≠ 16#5 → r ≠ 8#5 → t4.readReg64 (.gpr r) = s.regs.regs r :=
    fun r h31 h16 h8 => by rw [readGpr t4 r h31, r4, ← readGpr t3 r h31]; exact g3 r h31 h16 h8
  -- stp x23, x24, [sp, #0x20]
  refine ⟨⟨al _ sp4, by
    show t4.mem.canWrite (t4.sp + 0x20#64) 8 = true ∧
      t4.mem.canWrite (t4.sp + 0x20#64 + 8#64) 8 = true
    rw [sp4]; exact two _ M4 32 (by omega)⟩, ?_⟩
  obtain ⟨r5, p5, v5, q5, m5⟩ := eff_stpX_off t4 23#5 24#5 0x20#64
  rw [sp4, g4 23#5 (by decide) (by decide) (by decide), g4 24#5 (by decide) (by decide) (by decide),
    show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, fpw_eq, m4] at m5
  generalize eff (.stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x20#64)) t4 = t5
    at r5 p5 v5 q5 m5 ⊢
  have sp5 : t5.sp = b := p5.trans sp4
  have M5 : Mono s.mem t5.mem := by rw [m5]; exact (by rw [← m4]; exact M4 : Mono s.mem _).trans (fpw_mono _ _ _ _ _)
  have ev5 : t5.vregs.regs = s.vregs.regs := by rw [v5, v4, v3, v2, v1]
  -- stp d8, d9, [sp, #0x30]
  refine ⟨⟨al _ sp5, by
    show t5.mem.canWrite (t5.sp + 0x30#64) 8 = true ∧
      t5.mem.canWrite (t5.sp + 0x30#64 + 8#64) 8 = true
    rw [sp5]; exact two _ M5 48 (by omega)⟩, ?_⟩
  obtain ⟨r6, p6, v6, q6, m6⟩ := eff_stpD_off t5 8#5 9#5 0x30#64
  rw [sp5, ev5, show (0x30#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, fpw_eq, m5] at m6
  generalize eff (.stpSimd .D64 8#5 9#5 (.Offset .sp 0x30#64)) t5 = t6 at r6 p6 v6 q6 m6 ⊢
  have sp6 : t6.sp = b := p6.trans sp5
  have ev6 : t6.vregs.regs = s.vregs.regs := v6.trans ev5
  have M6 : Mono s.mem t6.mem := by rw [m6]; exact (by rw [← m5]; exact M5 : Mono s.mem _).trans (fpw_mono _ _ _ _ _)
  -- stp d10, d11, [sp, #0x40]
  refine ⟨⟨al _ sp6, by
    show t6.mem.canWrite (t6.sp + 0x40#64) 8 = true ∧
      t6.mem.canWrite (t6.sp + 0x40#64 + 8#64) 8 = true
    rw [sp6]; exact two _ M6 64 (by omega)⟩, ?_⟩
  obtain ⟨r7, p7, v7, q7, m7⟩ := eff_stpD_off t6 10#5 11#5 0x40#64
  rw [sp6, ev6, show (0x40#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, fpw_eq, m6] at m7
  generalize eff (.stpSimd .D64 10#5 11#5 (.Offset .sp 0x40#64)) t6 = t7 at r7 p7 v7 q7 m7 ⊢
  have sp7 : t7.sp = b := p7.trans sp6
  have ev7 : t7.vregs.regs = s.vregs.regs := v7.trans ev6
  have M7 : Mono s.mem t7.mem := by rw [m7]; exact (by rw [← m6]; exact M6 : Mono s.mem _).trans (fpw_mono _ _ _ _ _)
  -- stp d12, d13, [sp, #0x50]
  refine ⟨⟨al _ sp7, by
    show t7.mem.canWrite (t7.sp + 0x50#64) 8 = true ∧
      t7.mem.canWrite (t7.sp + 0x50#64 + 8#64) 8 = true
    rw [sp7]; exact two _ M7 80 (by omega)⟩, ?_⟩
  obtain ⟨r8, p8, v8, q8, m8⟩ := eff_stpD_off t7 12#5 13#5 0x50#64
  rw [sp7, ev7, show (0x50#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, fpw_eq, m7] at m8
  generalize eff (.stpSimd .D64 12#5 13#5 (.Offset .sp 0x50#64)) t7 = t8 at r8 p8 v8 q8 m8 ⊢
  have sp8 : t8.sp = b := p8.trans sp7
  have ev8 : t8.vregs.regs = s.vregs.regs := v8.trans ev7
  have M8 : Mono s.mem t8.mem := by rw [m8]; exact (by rw [← m7]; exact M7 : Mono s.mem _).trans (fpw_mono _ _ _ _ _)
  -- stp d14, d15, [sp, #0x60]
  refine ⟨⟨al _ sp8, by
    show t8.mem.canWrite (t8.sp + 0x60#64) 8 = true ∧
      t8.mem.canWrite (t8.sp + 0x60#64 + 8#64) 8 = true
    rw [sp8]; exact two _ M8 96 (by omega)⟩, ?_⟩
  obtain ⟨r9, p9, v9, q9, m9⟩ := eff_stpD_off t8 14#5 15#5 0x60#64
  rw [sp8, ev8, show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, fpw_eq, m8] at m9
  generalize eff (.stpSimd .D64 14#5 15#5 (.Offset .sp 0x60#64)) t8 = t9 at r9 p9 v9 q9 m9 ⊢
  intro hrun' hpc' hCL'
  refine k t9 ⟨?_, hrun', hCL', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc']; simp
  · rw [p9, sp8, hbdef]
  · exact al _ (p9.trans sp8)
  · rw [r9, r8, r7, r6, r5, r4, er3]
  · exact v9.trans ev8
  · rw [q9, q8, q7, q6, q5, q4, q3, q2, q1]
  · intro a ha
    rw [m9, m1]
    have h' : ∀ o, o + 16 ≤ 112 → ∀ j, j < 16 → a ≠ b + BitVec.ofNat 64 (o + j) := fun o ho j hj =>
      hbdef ▸ ha (o + j) (by omega)
    rw [fpw_cells _ _ _ _ _ _ (h' 96 (by omega)), fpw_cells _ _ _ _ _ _ (h' 80 (by omega)),
      fpw_cells _ _ _ _ _ _ (h' 64 (by omega)), fpw_cells _ _ _ _ _ _ (h' 48 (by omega)),
      fpw_cells _ _ _ _ _ _ (h' 32 (by omega)), fpw_cells _ _ _ _ _ _ (h' 16 (by omega)),
      fpw_cells _ _ _ _ _ _ (h' 0 (by omega))]
  · intro a
    rw [m9, m1]
    simp only [fpw_perm]
  · rw [m9, m1]
    exact (((((((fpw_wok _ _ _ _ _).trans (fpw_wok _ _ _ _ _)).trans (fpw_wok _ _ _ _ _)).trans
      (fpw_wok _ _ _ _ _)).trans (fpw_wok _ _ _ _ _)).trans (fpw_wok _ _ _ _ _)).trans
      (fpw_wok _ _ _ _ _))
  · intro j hj
    rw [m9, m1, ← hbdef]
    interval_cases j <;>
      simp (disch := omega) only [fpw_other, fpw_lo, fpw_hi, savedVal] <;> rfl

end

/-! ## Epilogue -/

theorem dEpi : wEpi.map decode = iEpi.map some := by decide +kernel
theorem gEpi : ∀ i ∈ iEpi, Good i :=
  good_cons (good_ldpx _ _ _) <| good_cons (good_ldpx _ _ _) <| good_cons (good_ldp _ _ _ _) <|
  good_cons (good_ldp _ _ _ _) <| good_cons (good_ldp _ _ _ _) <| good_cons (good_ldp _ _ _ _) <|
  good_cons (good_ldpx _ _ _) good_nil

/-- `ret` from any state. -/
theorem ret_step {cpu : V2.Cpu} {p : Program} {u : State} {Q : State → Prop}
    (hrun : u.status = .Running) (f : p.fetchMem u.mem u.pc = some (.ret (.gpr 30#5)))
    (k : Reach cpu p (mkS u (u.regs.regs 30#5) u.regs.regs u.sp u.pstate u.mem u.vregs.regs) Q) :
    Reach cpu p u Q := by
  rw [← mkS_self u] at hrun f ⊢
  refine Reach.mk hrun f ?_
  rw [ex_ret]
  exact k

theorem eff_ldpD (t : State) (a c : BitVec 5) (o : BitVec 64) :
    let t' := eff (.ldpSimd .D64 a c (.Offset .sp o)) t
    t'.regs.regs = t.regs.regs ∧ t'.sp = t.sp ∧ t'.pstate = t.pstate ∧ t'.mem = t.mem ∧
      t'.vregs.regs = upd (upd t.vregs.regs a ((t.mem.read64 (t.sp + o)).zeroExtend 128)) c
          ((t.mem.read64 (t.sp + o + 8#64)).zeroExtend 128) := by
  intro t'; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem eff_ldpX_off (t : State) (a c : BitVec 5) (o : BitVec 64) (ha : a ≠ 31#5) (hc : c ≠ 31#5) :
    let t' := eff (.ldp .W64 false (.gpr a) (.gpr c) (.Offset .sp o)) t
    t'.regs.regs = upd (upd t.regs.regs a (t.mem.read64 (t.sp + o))) c (t.mem.read64 (t.sp + o + 8#64)) ∧
      t'.sp = t.sp ∧ t'.pstate = t.pstate ∧ t'.mem = t.mem ∧ t'.vregs.regs = t.vregs.regs := by
  intro t'
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  show (eff (.ldp .W64 false (.gpr a) (.gpr c) (.Offset .sp o)) (mkS t t.pc t.regs.regs t.sp t.pstate t.mem t.vregs.regs)).regs.regs = _
  simp only [eff, evalAddrMode, mkS_readSp, wbk, mkS_mem, mkS_writeGpr, ha, hc, if_false]
  rfl

theorem eff_ldpX_post (t : State) (a c : BitVec 5) (o : BitVec 64) (ha : a ≠ 31#5) (hc : c ≠ 31#5) :
    let t' := eff (.ldp .W64 false (.gpr a) (.gpr c) (.PostIndex .sp o)) t
    t'.regs.regs = upd (upd t.regs.regs a (t.mem.read64 t.sp)) c (t.mem.read64 (t.sp + 8#64)) ∧
      t'.sp = t.sp + o ∧ t'.pstate = t.pstate ∧ t'.mem = t.mem ∧ t'.vregs.regs = t.vregs.regs := by
  intro t'
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · show (eff (.ldp .W64 false (.gpr a) (.gpr c) (.PostIndex .sp o)) (mkS t t.pc t.regs.regs t.sp t.pstate t.mem t.vregs.regs)).regs.regs = _
    simp only [eff, evalAddrMode, mkS_readSp, wbk, mkS_mem, mkS_writeSp, mkS_writeGpr, ha, hc, if_false]
    rfl
  · show (eff (.ldp .W64 false (.gpr a) (.gpr c) (.PostIndex .sp o)) (mkS t t.pc t.regs.regs t.sp t.pstate t.mem t.vregs.regs)).sp = _
    simp only [eff, evalAddrMode, mkS_readSp, wbk, mkS_mem, mkS_writeSp, mkS_writeGpr, ha, hc, if_false]
    rfl

/-- **Epilogue** at text offset `E` (`ldp` × 7, then `ret` at `E + 28`). -/
theorem reach_epilogue {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement}
    {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {E : Nat} (S : Slice E wEpi)
    (S2 : Slice (E + 28) [3596551104#32]) (hE : E % 4 = 0 ∧ E + 32 ≤ 79792)
    (R : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < E ∨ E + 4 * wEpi.length ≤ r.off)) = true)
    (R2 : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < E + 28 ∨ E + 28 + 4 ≤ r.off)) = true)
    (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 E) (hal : s.spAligned = true)
    (hr : Rd s.mem s.sp 112)
    (h : ∀ s' : State, s'.status = .Running → s'.pc = s.regs.regs 30#5 →
      s'.sp = s.sp + 0x70#64 → s'.regs.regs = epiRegs s.regs.regs s.mem s.sp →
      s'.mem = s.mem → s'.pstate = s.pstate →
      s'.vregs.regs = epiV s.vregs.regs s.mem s.sp → Reach cpu (P pl ex) s' Q) :
    Reach cpu (P pl ex) s Q := by
  have two : ∀ k : Nat, k + 16 ≤ 112 → s.mem.canRead (s.sp + BitVec.ofNat 64 k) 8 = true ∧
      s.mem.canRead (s.sp + BitVec.ofNat 64 k + 8#64) 8 = true := fun k hk => by
    refine ⟨hr k 8 (by omega), ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hr (k + 8) 8 (by omega)
  have c0 : s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8#64) 8 = true := by
    simpa using two 0 (by omega)
  have al : ∀ t : State, t.sp = s.sp → t.spAligned = true := fun t ht => by
    simpa only [State.spAligned, ht] using hal
  refine reach_block' hcpu hP S dEpi gEpi hE.1 (by simp [wEpi]; omega) R hrun hCL hpc ?_
  unfold iEpi
  -- ldp x21, x22, [sp, #0x10]
  refine ⟨⟨hal, two 16 (by omega)⟩, ?_⟩
  obtain ⟨r1, p1, q1, m1, v1⟩ := eff_ldpX_off s 21#5 22#5 0x10#64 (by decide) (by decide)
  generalize eff (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x10#64)) s = t1
    at r1 p1 q1 m1 v1 ⊢
  -- ldp x23, x24, [sp, #0x20]
  refine ⟨⟨al _ p1, by
    show t1.mem.canRead (t1.sp + 0x20#64) 8 = true ∧ t1.mem.canRead (t1.sp + 0x20#64 + 8#64) 8 = true
    rw [p1, m1]; exact two 32 (by omega)⟩, ?_⟩
  obtain ⟨r2, p2, q2, m2, v2⟩ := eff_ldpX_off t1 23#5 24#5 0x20#64 (by decide) (by decide)
  rw [p1, m1] at r2
  generalize eff (.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x20#64)) t1 = t2
    at r2 p2 q2 m2 v2 ⊢
  have p2' : t2.sp = s.sp := p2.trans p1
  have m2' : t2.mem = s.mem := m2.trans m1
  -- ldp d8 … d15
  refine ⟨⟨al _ p2', by
    show t2.mem.canRead (t2.sp + 0x30#64) 8 = true ∧ t2.mem.canRead (t2.sp + 0x30#64 + 8#64) 8 = true
    rw [p2', m2']; exact two 48 (by omega)⟩, ?_⟩
  obtain ⟨r3, p3, q3, m3, v3⟩ := eff_ldpD t2 8#5 9#5 0x30#64
  rw [p2', m2'] at v3
  generalize eff (.ldpSimd .D64 8#5 9#5 (.Offset .sp 0x30#64)) t2 = t3 at r3 p3 q3 m3 v3 ⊢
  have p3' : t3.sp = s.sp := p3.trans p2'
  have m3' : t3.mem = s.mem := m3.trans m2'
  refine ⟨⟨al _ p3', by
    show t3.mem.canRead (t3.sp + 0x40#64) 8 = true ∧ t3.mem.canRead (t3.sp + 0x40#64 + 8#64) 8 = true
    rw [p3', m3']; exact two 64 (by omega)⟩, ?_⟩
  obtain ⟨r4, p4, q4, m4, v4⟩ := eff_ldpD t3 10#5 11#5 0x40#64
  rw [p3', m3'] at v4
  generalize eff (.ldpSimd .D64 10#5 11#5 (.Offset .sp 0x40#64)) t3 = t4 at r4 p4 q4 m4 v4 ⊢
  have p4' : t4.sp = s.sp := p4.trans p3'
  have m4' : t4.mem = s.mem := m4.trans m3'
  refine ⟨⟨al _ p4', by
    show t4.mem.canRead (t4.sp + 0x50#64) 8 = true ∧ t4.mem.canRead (t4.sp + 0x50#64 + 8#64) 8 = true
    rw [p4', m4']; exact two 80 (by omega)⟩, ?_⟩
  obtain ⟨r5, p5, q5, m5, v5⟩ := eff_ldpD t4 12#5 13#5 0x50#64
  rw [p4', m4'] at v5
  generalize eff (.ldpSimd .D64 12#5 13#5 (.Offset .sp 0x50#64)) t4 = t5 at r5 p5 q5 m5 v5 ⊢
  have p5' : t5.sp = s.sp := p5.trans p4'
  have m5' : t5.mem = s.mem := m5.trans m4'
  refine ⟨⟨al _ p5', by
    show t5.mem.canRead (t5.sp + 0x60#64) 8 = true ∧ t5.mem.canRead (t5.sp + 0x60#64 + 8#64) 8 = true
    rw [p5', m5']; exact two 96 (by omega)⟩, ?_⟩
  obtain ⟨r6, p6, q6, m6, v6⟩ := eff_ldpD t5 14#5 15#5 0x60#64
  rw [p5', m5'] at v6
  generalize eff (.ldpSimd .D64 14#5 15#5 (.Offset .sp 0x60#64)) t5 = t6 at r6 p6 q6 m6 v6 ⊢
  have p6' : t6.sp = s.sp := p6.trans p5'
  have m6' : t6.mem = s.mem := m6.trans m5'
  -- ldp x19, x20, [sp], #0x70
  refine ⟨⟨al _ p6', by
    show t6.mem.canRead t6.sp 8 = true ∧ t6.mem.canRead (t6.sp + 8#64) 8 = true
    rw [p6', m6']; exact c0⟩, ?_⟩
  obtain ⟨r7, p7, q7, m7, v7⟩ := eff_ldpX_post t6 19#5 20#5 0x70#64 (by decide) (by decide)
  rw [p6', m6'] at r7
  rw [p6'] at p7
  generalize eff (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.PostIndex .sp 0x70#64)) t6 = t7
    at r7 p7 q7 m7 v7 ⊢
  intro hrun' hpc' hCL'
  have f := fetch1 (ex := ex) hP S2 (i := .ret (.gpr 30#5)) (by decide +kernel) (by omega)
    (by omega) R2 hCL'
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hpc'
  rw [← hpc'] at f
  have er : t7.regs.regs = epiRegs s.regs.regs s.mem s.sp := by
    rw [r7, r6, r5, r4, r3, r2, r1]; rfl
  refine ret_step hrun' f (h _ hrun' ?_ (by simp [p7]) (er : t7.regs.regs = _) (by simp [m7, m6'])
    (by simp [q7, q6, q5, q4, q3, q2, q1]) ?_)
  · simp only [mkS_pc, er, epiRegs, upd_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 20#5),
      upd_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 19#5),
      upd_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 24#5),
      upd_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 23#5),
      upd_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 22#5),
      upd_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 21#5)]
  · show t7.vregs.regs = _
    rw [v7, v6, v5, v4, v3, v2, v1]; rfl

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.PBase
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-! ## Stores -/

theorem lazy_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.isLazyFree a = m.isLazyFree a := by simp only [Memory.isLazyFree, h]

/-! ## Reads -/

theorem ext_bytes16 (v w : BitVec 128)
    (h : ∀ j, j < 16 → v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
    -BitVec.getLsbD_eq_getElem] using this

theorem read128_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read128 a = m.read128 a :=
  ext_bytes16 _ _ fun j hj => by
    rw [read128_byte _ _ _ hj, read128_byte _ _ _ hj, read8_cells (h j hj)]

/-- A 128-bit read of bytes known to be `(bs.drop off).take 16`. -/
theorem leBytes_read128 {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length)
    (hc : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 (off + j)) = m.cells (a + BitVec.ofNat 64 (off + j))) :
    leBytes 16 (m'.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  rw [read128_congr (m := m) (fun j hj => by rw [add_add_ofNat]; exact hc j hj)]
  apply List.ext_getElem
  · simp [leBytes]; omega
  · intro j h1 h2
    have hj : j < 16 := by simpa [leBytes] using h1
    rw [leBytes_getElem, read128_of h off hn j hj]
    simp

theorem leBytes16_inj {v w : BitVec 128} (h : leBytes 16 v = leBytes 16 w) : v = w := by
  refine ext_bytes16 _ _ fun j hj => ?_
  have := congrArg (fun l => l[j]?) h
  simpa [leBytes, hj] using this

theorem read128_eq_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (v : BitVec 128) (e : (bs.drop off).take 16 = leBytes 16 v) :
    m.read128 (a + BitVec.ofNat 64 off) = v :=
  leBytes16_inj ((leBytes_read128 h off hn (fun _ _ => rfl)).trans e)

/-! ## The table and the key from their bytes -/

theorem htable_length (H : BitVec 128) : (htable H).length = 192 := by
  simp [htable, List.range_succ, leBytes]

/-- The bytes of `htable H` at `Xi + 32` give the values the segments read. -/
theorem tabOk_of_readable {m : Memory} {xiP : BitVec 64} {H : BitVec 128}
    (h : Readable m (xiP + 32#64) (htable H)) :
    TabOk4 H (fun o => m.read128 (xiP + BitVec.ofNat 64 o)) := by
  have g : ∀ (o off : Nat) (v : BitVec 128), o = 32 + off → off + 16 ≤ 192 →
      ((htable H).drop off).take 16 = leBytes 16 v → m.read128 (xiP + BitVec.ofNat 64 o) = v := by
    intro o off v ho hoff e
    have := read128_eq_of h off (by rw [htable_length]; omega) v e
    rwa [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add_ofNat, ← ho] at this
  have k : ∀ a b : BitVec 64, leBytes 16 (b ++ a) = leBytes 8 a ++ leBytes 8 b := by
    intro a b
    have h1 : (b ++ a).extractLsb' 0 64 = a := lo_append b a
    have h2 : (b ++ a).extractLsb' 64 64 = b := hi_append b a
    rw [leBytes16_split, h1, h2, unpack64_eq_leBytes, unpack64_eq_leBytes]
  have ht : htable H =
      leBytes 16 (twist (hpow H 1)) ++ (leBytes 16 (kara (twist (hpow H 2)) ++ kara (twist (hpow H 1))) ++
      (leBytes 16 (twist (hpow H 2)) ++ (leBytes 16 (twist (hpow H 3)) ++
      (leBytes 16 (kara (twist (hpow H 4)) ++ kara (twist (hpow H 3))) ++
      (leBytes 16 (twist (hpow H 4)) ++ (leBytes 16 (twist (hpow H 5)) ++
      (leBytes 16 (kara (twist (hpow H 6)) ++ kara (twist (hpow H 5))) ++
      (leBytes 16 (twist (hpow H 6)) ++ (leBytes 16 (twist (hpow H 7)) ++
      (leBytes 16 (kara (twist (hpow H 8)) ++ kara (twist (hpow H 7))) ++
      leBytes 16 (twist (hpow H 8)))))))))))) := by
    simp only [k, htable, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, Nat.reduceMul,
      Nat.reduceAdd, Nat.mul_zero, Nat.zero_add]
  have d : ∀ (v : BitVec 128) (l : List (BitVec 8)) (n : Nat),
      (leBytes 16 v ++ l).drop (n + 16) = l.drop n := by
    intro v l n
    rw [show n + 16 = (leBytes 16 v).length + n by rw [leBytes_length]; omega, List.drop_append,
      List.drop_of_length_le (by omega), List.nil_append]
    congr 1; omega
  have t : ∀ (v : BitVec 128) (l : List (BitVec 8)), (leBytes 16 v ++ l).take 16 = leBytes 16 v :=
    fun v l => List.take_left' (leBytes_length _ _)
  have t' : ∀ (v : BitVec 128), (leBytes 16 v).take 16 = leBytes 16 v :=
    fun v => List.take_of_length_le (by rw [leBytes_length])
  constructor
  case p1 => refine g 32 0 _ rfl (by omega) ?_; rw [ht]; simp only [d, List.drop_zero, t, t']
  case p2 => refine g 64 32 _ rfl (by omega) ?_; rw [ht]; simp only [d, List.drop_zero, t, t']
  case p3 => refine g 80 48 _ rfl (by omega) ?_; rw [ht]; simp only [d, List.drop_zero, t, t']
  case p4 => refine g 112 80 _ rfl (by omega) ?_; rw [ht]; simp only [d, List.drop_zero, t, t']

/-- The `AES_KEY` bytes give the round keys. -/
theorem keysOk_of_readable {m : Memory} {keyP : BitVec 64} {key ks : List (BitVec 8)}
    (hk : KeySchedOk key ks) (h : Readable m keyP ks) :
    KeysOkN (rounds key.length) key (fun j => m.read128 (keyP + BitVec.ofNat 64 (16 * j))) := by
  intro j hj
  obtain ⟨hkl, hlen, ht, _⟩ := hk
  have hr : rounds key.length ≤ 14 := by rcases hkl with h | h | h <;> simp [rounds, h]
  rw [leBytes_read128 h (16 * j) (by omega) (fun _ _ => rfl), ← ht, List.drop_take,
    List.take_take, Nat.min_eq_left (by omega)]

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.PInv
/-! # The run's ghost data and memory invariant, shared by the plain kernels (enc and dec, any key)

`LG`: the ghost of one call (buffers, key, message, `H`, `Xi`, `ivec`, the `ivec` register `c0`,
the registers `r0` and `sp0` the loop keeps). `Layout g m0`: what is known of the memory `m0`
before the run. `MemAt g m0 m k`: `m` differs from `m0` only in the first `k` output blocks, which
hold the output. `LG.acc g enc j`: GHASH over the first `j` ciphertext blocks (the output `y` when
encrypting, the input `x` when decrypting). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem y_length (L : Layout g m0) : g.y.length = 16 * g.N := by
  rw [LG.y, AesGcmKdec.gctr_length L.sched g.x g.N _ L.xLen, L.xLen]

theorem hx_length (L : Layout g m0) (enc : Bool) : (g.hx enc).length = 16 * g.N := by
  cases enc
  · exact L.xLen
  · exact y_length L

/-! ## Reads after the output stores of the interleaved loops -/

end

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.PGlueBack
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The footprint comes back (port of `AesGcmDebianCtKenc/Frame.lean`, `Back.lean`)

`Dlt W m₀ m`: `m` has the permissions and anonymous bits of `m₀`, sets no new lazy-free byte, and
has the same bytes outside `W`. A run that changes only bytes of owned regions leaves a memory
satisfying the same separating conjunction with new contents of those regions (`back1`, `back4`).
Also: distinct pieces of a separating conjunction do not overlap (`disj_*`), and owned bytes that
are `Readable` as `y` hold `y` (`bytes_eq_of_readable`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw

theorem inR_sub {b a : BitVec 64} {k n L : Nat} (h : InR (b + BitVec.ofNat 64 k) n a)
    (hk : k + n ≤ L) : InR b L a := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨k + i, by omega, by rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]⟩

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

/-- A copy keeps what already agrees with the source. -/
theorem copy_keep (src m : Memory) (a : BitVec 64) (n : Nat) (x : BitVec 64)
    (h : m.read8 x = src.read8 x ∧ m.isLazyFree x = false) :
    (copy src m a n).read8 x = src.read8 x ∧ (copy src m a n).isLazyFree x = false := by
  obtain ⟨d, v⟩ := copy_facts src m a n
  by_cases c : InR a n x
  · exact v x c
  · exact ⟨(d.out x c).1.trans h.1, (d.out x c).2.trans h.2⟩

theorem owned_lazy {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) (x : BitVec 64) (hx : InR a bs.length x) :
    m.isLazyFree x = false := by
  obtain ⟨i, hi, e⟩ := hx
  rw [e]; exact (sat_bytes_read h i hi).2.2

theorem to_front {m : Memory} {P Q R : SepProp} (h : m ⊨ P ∗ Q ∗ R) : m ⊨ Q ∗ P ∗ R :=
  Satisfies.of_eq h (by ac_rfl)

/-- One owned region changes. -/
theorem back1 {m f : Memory} {a : BitVec 64} {b : List (BitVec 8)} {R : SepProp}
    (h : m ⊨ (a ↦ₛ b) ∗ R) (d : Dlt (InR a b.length) m f) :
    ∃ y : List (BitVec 8), y.length = b.length ∧ (f ⊨ (a ↦ₛ y) ∗ R) := by
  have l1 := owned_lazy h
  obtain ⟨y1, e1, s1⟩ := copy_sat (src := f) h b.length (Nat.le_refl _)
  refine ⟨y1, e1, ?_⟩
  have D1 := (copy_facts f m a b.length).1
  refine sat_congr s1 fun x => ⟨?_, ?_, ?_, ?_⟩
  · by_cases c : InR a b.length x
    · exact ((copy_facts f m a b.length).2 x c).1.symm
    · rw [(D1.out x c).1, (d.out x c).1]
  · rw [d.perm, D1.perm]
  · rw [d.anon, D1.anon]
  · by_cases c : InR a b.length x
    · rw [((copy_facts f m a b.length).2 x c).2]
      cases hf : f.isLazyFree x with
      | false => rfl
      | true => have := d.lazy x hf; rw [l1 x c] at this; cases this
    · rw [(D1.out x c).2, (d.out x c).2]

theorem back4 {m f : Memory} {a1 a2 a3 a4 : BitVec 64} {b1 b2 b3 b4 : List (BitVec 8)}
    {R : SepProp} {W : BitVec 64 → Prop}
    (h : m ⊨ (a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗ (a3 ↦ₛ b3) ∗ (a4 ↦ₛ b4) ∗ R)
    (d : Dlt W m f)
    (hW : ∀ x, W x → InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
      InR a4 b4.length x) :
    ∃ y1 y2 y3 y4 : List (BitVec 8), y1.length = b1.length ∧ y2.length = b2.length ∧
      y3.length = b3.length ∧ y4.length = b4.length ∧
      (f ⊨ (a1 ↦ₛ y1) ∗ (a2 ↦ₛ y2) ∗ (a3 ↦ₛ y3) ∗ (a4 ↦ₛ y4) ∗ R) := by
  have l1 := owned_lazy h
  have l2 := owned_lazy (to_front h)
  have l3 := owned_lazy (to_front (Satisfies.of_eq h (show _ =
    ((a1 ↦ₛ b1) ∗ (a3 ↦ₛ b3) ∗ ((a2 ↦ₛ b2) ∗ (a4 ↦ₛ b4) ∗ R)) by ac_rfl)))
  have l4 := owned_lazy (to_front (Satisfies.of_eq h (show _ =
    ((a1 ↦ₛ b1) ∗ (a4 ↦ₛ b4) ∗ ((a2 ↦ₛ b2) ∗ (a3 ↦ₛ b3) ∗ R)) by ac_rfl)))
  obtain ⟨y1, e1, s1⟩ := copy_sat (src := f) h b1.length (Nat.le_refl _)
  have s1' : copy f m a1 b1.length ⊨ (a2 ↦ₛ b2) ∗ ((a1 ↦ₛ y1) ∗ (a3 ↦ₛ b3) ∗ (a4 ↦ₛ b4) ∗ R) :=
    Satisfies.of_eq s1 (by ac_rfl)
  obtain ⟨y2, e2, s2⟩ := copy_sat (src := f) s1' b2.length (Nat.le_refl _)
  have s2' : copy f (copy f m a1 b1.length) a2 b2.length ⊨
      (a3 ↦ₛ b3) ∗ ((a1 ↦ₛ y1) ∗ (a2 ↦ₛ y2) ∗ (a4 ↦ₛ b4) ∗ R) :=
    Satisfies.of_eq s2 (by ac_rfl)
  obtain ⟨y3, e3, s3⟩ := copy_sat (src := f) s2' b3.length (Nat.le_refl _)
  have s3' : copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length ⊨
      (a4 ↦ₛ b4) ∗ ((a1 ↦ₛ y1) ∗ (a2 ↦ₛ y2) ∗ (a3 ↦ₛ y3) ∗ R) :=
    Satisfies.of_eq s3 (by ac_rfl)
  obtain ⟨y4, e4, s4⟩ := copy_sat (src := f) s3' b4.length (Nat.le_refl _)
  refine ⟨y1, y2, y3, y4, e1, e2, e3, e4, ?_⟩
  have s4' : copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
      b4.length ⊨ (a1 ↦ₛ y1) ∗ (a2 ↦ₛ y2) ∗ (a3 ↦ₛ y3) ∗ (a4 ↦ₛ y4) ∗ R :=
    Satisfies.of_eq s4 (by ac_rfl)
  have D1 := (copy_facts f m a1 b1.length).1
  have D2 := (copy_facts f (copy f m a1 b1.length) a2 b2.length).1
  have D3 := (copy_facts f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length).1
  have D4 := (copy_facts f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
    b4.length).1
  refine sat_congr s4' fun x => ⟨?_, ?_, ?_, ?_⟩
  all_goals
    have flazy : (InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
        InR a4 b4.length x) → f.isLazyFree x = false := fun hx => by
      have m0 : m.isLazyFree x = false := by
        rcases hx with c | c | c | c
        exacts [l1 x c, l2 x c, l3 x c, l4 x c]
      cases hf : f.isLazyFree x with
      | false => rfl
      | true => rw [d.lazy x hf] at m0; cases m0
  all_goals
    have inside : (InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
        InR a4 b4.length x) →
        (copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
          b4.length).read8 x = f.read8 x ∧
        (copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
          b4.length).isLazyFree x = false := fun hx => by
      rcases hx with c | c | c | c
      · exact copy_keep _ _ _ _ _ (copy_keep _ _ _ _ _ (copy_keep _ _ _ _ _
          ((copy_facts f m a1 b1.length).2 x c)))
      · exact copy_keep _ _ _ _ _ (copy_keep _ _ _ _ _ ((copy_facts f _ a2 b2.length).2 x c))
      · exact copy_keep _ _ _ _ _ ((copy_facts f _ a3 b3.length).2 x c)
      · exact (copy_facts f _ a4 b4.length).2 x c
  all_goals
    have outside : ¬ (InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
        InR a4 b4.length x) →
        (copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
          b4.length).read8 x = f.read8 x ∧
        (copy f (copy f (copy f (copy f m a1 b1.length) a2 b2.length) a3 b3.length) a4
          b4.length).isLazyFree x = f.isLazyFree x := fun c => by
      rw [not_or, not_or, not_or] at c
      obtain ⟨c1, c2, c3, c4⟩ := c
      have w := d.out x (fun w => by
        rcases hW x w with k | k | k | k
        exacts [c1 k, c2 k, c3 k, c4 k])
      refine ⟨?_, ?_⟩
      · rw [(D4.out x c4).1, (D3.out x c3).1, (D2.out x c2).1, (D1.out x c1).1, w.1]
      · rw [(D4.out x c4).2, (D3.out x c3).2, (D2.out x c2).2, (D1.out x c1).2, w.2]
  · by_cases c : InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
      InR a4 b4.length x
    · exact ((inside c).1).symm
    · exact ((outside c).1).symm
  · rw [d.perm, D4.perm, D3.perm, D2.perm, D1.perm]
  · rw [d.anon, D4.anon, D3.anon, D2.anon, D1.anon]
  · by_cases c : InR a1 b1.length x ∨ InR a2 b2.length x ∨ InR a3 b3.length x ∨
      InR a4 b4.length x
    · rw [(inside c).2, flazy c]
    · exact ((outside c).2).symm

/-! ## Disjointness of the pieces -/

/-- The heap of an owned piece and that of a piece holding a cell at `b` do not meet there. -/
theorem disj_core {m : Memory} {a b : BitVec 64} {bs : List (BitVec 8)} {P F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ P ∗ F) (hP : ∀ hp : Heap, P.holds hp → hp.phys b ≠ none)
    (i : Nat) (hi : i < bs.length) : a + BitVec.ofNat 64 i ≠ b := by
  intro e
  obtain ⟨hh, hh1, -⟩ := SepProp.satisfies_iff.mp h
  obtain ⟨h1, h23, hd, -, h1h, h23h⟩ := SepProp.holds_sepConj_iff.mp hh1
  obtain ⟨h2, h3, -, rfl, h2h, -⟩ := SepProp.holds_sepConj_iff.mp h23h
  have p1 := bytes_phys h1h i hi
  rw [e] at p1
  have p2 := hP h2 h2h
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp p2
  have p23 : (h2.union h3).phys b = some c := by simp only [Heap.union, hc]
  rcases hd.1 b with x | x | ⟨v, x1, -⟩
  · rw [p1] at x; cases x
  · rw [p23] at x; cases x
  · rw [p1] at x1; cases x1

theorem phys_bytes {b : BitVec 64} {cs : List (BitVec 8)} (j : Nat) (hj : j < cs.length) :
    ∀ hp : Heap, (b ↦ₛ cs).holds hp → hp.phys (b + BitVec.ofNat 64 j) ≠ none :=
  fun hp h => by rw [bytes_phys h j hj]; exact Option.some_ne_none _

theorem phys_bytesIn {ro : Bool} {b : BitVec 64} {cs : List (BitVec 8)} (j : Nat)
    (hj : j < cs.length) :
    ∀ hp : Heap, (AesGcmDebian.bytesIn ro b cs).holds hp → hp.phys (b + BitVec.ofNat 64 j) ≠ none :=
  fun hp h => by
    cases ro
    · rw [bytes_phys h j hj]; exact Option.some_ne_none _
    · rw [bytesRO_phys h j hj]; exact Option.some_ne_none _

/-- An owned piece does not meet a piece of bytes (owned or read-only) beside it. -/
theorem disj_bytesIn {m : Memory} {a b : BitVec 64} {bs cs : List (BitVec 8)} {ro : Bool}
    {F : SepProp} (h : m ⊨ (a ↦ₛ bs) ∗ AesGcmDebian.bytesIn ro b cs ∗ F) :
    ∀ i j, i < bs.length → j < cs.length → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j :=
  fun i j hi hj => disj_core h (phys_bytesIn j hj) i hi

theorem disj_bytes {m : Memory} {a b : BitVec 64} {bs cs : List (BitVec 8)}
    {F : SepProp} (h : m ⊨ (a ↦ₛ bs) ∗ (b ↦ₛ cs) ∗ F) :
    ∀ i j, i < bs.length → j < cs.length → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j :=
  fun i j hi hj => disj_core h (phys_bytes j hj) i hi

/-- Owned bytes readable as `y` hold `y`. -/
theorem bytes_eq_of_readable {m : Memory} {a : BitVec 64} {bs y : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) (r : Readable m a y) (hl : bs.length = y.length) : bs = y := by
  apply List.ext_getElem hl
  intro j h1 h2
  rw [← (sat_bytes_read h j h1).1, (r j h2).1]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.PGluePre
/-! # The memory of the contract in a normal form

`Shape`: the four owned regions the kernel writes (output buffer, `Xi`, `ivec`, the 112-byte stack
frame) first, then the separate input (if any), the table, the key schedule and the frame `F`.
`pre_shape` brings `bulkMem ∗ stackFrame ∗ F` into it, `post_of_shape` takes it back to the
postcondition's form. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

theorem pre_shape {m : Memory} {io : Option Bool} {roK roH : Bool}
    {key ks x o xi ivb : List (BitVec 8)} {H : BitVec 128} {X0 X2 X3 X4 X5 fr : BitVec 64}
    {F : SepProp}
    (h : m ⊨ bulkMem X0 X2 X3 X4 X5 (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
      memRegion fr 112 ∗ F) (hol : o.length = x.length) :
    ∃ buf st : List (BitVec 8), buf.length = x.length ∧ st.length = 112 ∧
      (io = none → X0 = X2 ∧ buf = x) ∧
      (m ⊨ Shape io X0 X2 X3 X4 X5 fr roH roK x ks buf xi ivb st H F) := by
  have h1 : m ⊨ memRegion fr 112 ∗ (bulkMem X0 X2 X3 X4 X5 (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
      F) := Satisfies.of_eq h (by ac_rfl)
  have h' := sat_sep_mono h1 (memRegion_entails_bytes fr 112 (by omega))
  rw [sepExists_sepConj] at h'
  obtain ⟨st, hb⟩ := sat_sepExists.mp h'
  rw [sepConj_assoc] at hb
  obtain ⟨hsl, hb⟩ := sat_pure_sep.mp hb
  change m ⊨ (fr ↦ₛ st) ∗ ((ioPre io X0 X2 x o ∗ (X3 ↦ₛ xi) ∗
    bytesIn roH (X3 + 32#64) (htable H) ∗ (X4 ↦ₛ ivb) ∗ bytesIn roK X5 ks) ∗ F) at hb
  cases io with
  | none =>
    simp only [ioPre] at hb
    have hb' : m ⊨ ⌜X0 = X2⌝ ∗ ((X0 ↦ₛ x) ∗ (X3 ↦ₛ xi) ∗ (X4 ↦ₛ ivb) ∗ (fr ↦ₛ st) ∗
        (bytesIn roH (X3 + 32#64) (htable H) ∗ bytesIn roK X5 ks ∗ F)) :=
      Satisfies.of_eq hb (by ac_rfl)
    obtain ⟨e, hb2⟩ := sat_pure_sep.mp hb'
    subst e
    refine ⟨x, st, rfl, hsl, fun _ => ⟨rfl, rfl⟩, ?_⟩
    unfold Shape inPart
    exact Satisfies.of_eq hb2 (by rw [emp_sepConj])
  | some ro =>
    simp only [ioPre] at hb
    refine ⟨o, st, hol, hsl, fun e => (by cases e), ?_⟩
    unfold Shape inPart
    exact Satisfies.of_eq hb (by ac_rfl)

theorem post_of_shape {m : Memory} {io : Option Bool} {roK roH : Bool}
    {ks x y xi ivb st : List (BitVec 8)} {H : BitVec 128} {X0 X2 X3 X4 X5 fr : BitVec 64}
    {F : SepProp} (hip : io = none → X0 = X2) (hst : st.length = 112)
    (h : m ⊨ Shape io X0 X2 X3 X4 X5 fr roH roK x ks y xi ivb st H F) :
    m ⊨ (ioPost io X0 X2 x y ∗ (X3 ↦ₛ xi) ∗ bytesIn roH (X3 + 32#64) (htable H) ∗ (X4 ↦ₛ ivb) ∗
      bytesIn roK X5 ks) ∗ memRegion fr 112 ∗ F := by
  unfold Shape at h
  have h1 : m ⊨ (fr ↦ₛ st) ∗ ((X2 ↦ₛ y) ∗ (X3 ↦ₛ xi) ∗ (X4 ↦ₛ ivb) ∗ inPart io X0 x ∗
      bytesIn roH (X3 + 32#64) (htable H) ∗ bytesIn roK X5 ks ∗ F) :=
    Satisfies.of_eq h (by ac_rfl)
  have reg := bytes_entails_memRegion fr st
  rw [hst] at reg
  have h2 := sat_sep_mono h1 reg
  cases io with
  | none =>
    obtain e := hip rfl
    subst e
    simp only [ioPost]
    unfold inPart at h2
    rw [emp_sepConj] at h2
    exact Satisfies.of_eq h2 (by ac_rfl)
  | some ro =>
    simp only [ioPost]
    unfold inPart at h2
    exact Satisfies.of_eq h2 (by ac_rfl)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.PGlueShape
/-! # What a memory in `Shape` gives: readable bytes, permissions, disjoint regions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

theorem owned_perm {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.perm (a + BitVec.ofNat 64 j) = some Perm.rw := (sat_bytes_read h j hj).2.1

theorem owned_wr {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ bs) ∗ F) : Wr m a bs.length := fun k len hk => by
  refine canWrite_of fun i hi => ?_
  rw [add_add_ofNat]; exact owned_perm h (k + i) (by omega)

theorem readable_rd {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (r : Readable m a bs) :
    Rd m a bs.length := fun k len hk => canRead_slice r k len hk

section
variable {m : Memory} {io : Option Bool} {inp out xiP ivP keyP fr : BitVec 64} {roH roK : Bool}
  {x ks buf xi ivb st : List (BitVec 8)} {H : BitVec 128} {F : SepProp}

theorem sh_out (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    m ⊨ (out ↦ₛ buf) ∗ ((xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F) := h

theorem sh_xi (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    m ⊨ (xiP ↦ₛ xi) ∗ ((out ↦ₛ buf) ∗ (ivP ↦ₛ ivb) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F) :=
  Satisfies.of_eq h (by unfold Shape; ac_rfl)

theorem sh_iv (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    m ⊨ (ivP ↦ₛ ivb) ∗ ((out ↦ₛ buf) ∗ (xiP ↦ₛ xi) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F) :=
  Satisfies.of_eq h (by unfold Shape; ac_rfl)

theorem sh_fr (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    m ⊨ (fr ↦ₛ st) ∗ ((out ↦ₛ buf) ∗ (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F) :=
  Satisfies.of_eq h (by unfold Shape; ac_rfl)

theorem sh_tab (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    m ⊨ bytesIn roH (xiP + 32#64) (htable H) ∗ ((out ↦ₛ buf) ∗ (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗
      (fr ↦ₛ st) ∗ inPart io inp x ∗ bytesIn roK keyP ks ∗ F) :=
  Satisfies.of_eq h (by unfold Shape; ac_rfl)

theorem sh_key (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    m ⊨ bytesIn roK keyP ks ∗ ((out ↦ₛ buf) ∗ (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗
      (fr ↦ₛ st) ∗ inPart io inp x ∗ bytesIn roH (xiP + 32#64) (htable H) ∗ F) :=
  Satisfies.of_eq h (by unfold Shape; ac_rfl)

/-! ## Readable bytes -/

theorem sh_rd_out (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Readable m out buf := readable_of_rw (sh_out h)
theorem sh_rd_xi (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Readable m xiP xi := readable_of_rw (sh_xi h)
theorem sh_rd_iv (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Readable m ivP ivb := readable_of_rw (sh_iv h)
theorem sh_rd_fr (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Readable m fr st := readable_of_rw (sh_fr h)
theorem sh_rd_tab (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Readable m (xiP + 32#64) (htable H) := readable_of_bytesIn (sh_tab h)
theorem sh_rd_key (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Readable m keyP ks := readable_of_bytesIn (sh_key h)

theorem sh_rd_in (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F)
    (hip : io = none → inp = out ∧ buf = x) : Readable m inp x := by
  cases io with
  | none =>
    obtain ⟨e1, e2⟩ := hip rfl
    rw [e1, ← e2]; exact sh_rd_out h
  | some ro =>
    have h' : m ⊨ bytesIn ro inp x ∗ ((out ↦ₛ buf) ∗ (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗
        (fr ↦ₛ st) ∗ bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F) :=
      Satisfies.of_eq h (by unfold Shape inPart; ac_rfl)
    exact readable_of_bytesIn h'

theorem sh_wr_out (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Wr m out buf.length := owned_wr (sh_out h)
theorem sh_wr_xi (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Wr m xiP xi.length := owned_wr (sh_xi h)
theorem sh_wr_iv (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Wr m ivP ivb.length := owned_wr (sh_iv h)
theorem sh_wr_fr (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    Wr m fr st.length := owned_wr (sh_fr h)

/-! ## Disjoint regions (`a + i ≠ b + j`, the first one owned) -/

theorem sh_d_out_xi (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    ∀ i j, i < buf.length → j < xi.length → out + BitVec.ofNat 64 i ≠ xiP + BitVec.ofNat 64 j :=
  disj_bytes h

theorem sh_d_out_iv (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    ∀ i j, i < buf.length → j < ivb.length → out + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j :=
  disj_bytes (F := (xiP ↦ₛ xi) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F)
    (Satisfies.of_eq h (by unfold Shape; ac_rfl))

theorem sh_d_out_fr (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    ∀ i j, i < buf.length → j < st.length → out + BitVec.ofNat 64 i ≠ fr + BitVec.ofNat 64 j :=
  disj_bytes (F := (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F)
    (Satisfies.of_eq h (by unfold Shape; ac_rfl))

theorem sh_d_out_tab (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    ∀ i j, i < buf.length → j < (htable H).length →
      out + BitVec.ofNat 64 i ≠ (xiP + 32#64) + BitVec.ofNat 64 j :=
  disj_bytesIn (ro := roH) (F := (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
      bytesIn roK keyP ks ∗ F)
    (Satisfies.of_eq h (by unfold Shape; ac_rfl))

theorem sh_d_out_key (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    ∀ i j, i < buf.length → j < ks.length → out + BitVec.ofNat 64 i ≠ keyP + BitVec.ofNat 64 j :=
  disj_bytesIn (ro := roK) (F := (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ F)
    (Satisfies.of_eq h (by unfold Shape; ac_rfl))

theorem sh_d_out_in {ro : Bool}
    (h : m ⊨ Shape (some ro) inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    ∀ i j, i < buf.length → j < x.length → out + BitVec.ofNat 64 i ≠ inp + BitVec.ofNat 64 j :=
  disj_bytesIn (ro := ro) (F := (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗ (fr ↦ₛ st) ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F)
    (Satisfies.of_eq h (by unfold Shape inPart; ac_rfl))

theorem sh_d_xi_iv (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    ∀ i j, i < xi.length → j < ivb.length → xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j :=
  disj_bytes (F := (out ↦ₛ buf) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F)
    (Satisfies.of_eq h (by unfold Shape; ac_rfl))

theorem sh_d_fr_iv (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    ∀ i j, i < st.length → j < ivb.length → fr + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j :=
  disj_bytes (F := (out ↦ₛ buf) ∗ (xiP ↦ₛ xi) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F)
    (Satisfies.of_eq h (by unfold Shape; ac_rfl))

theorem sh_d_fr_xi (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F) :
    ∀ i j, i < st.length → j < xi.length → fr + BitVec.ofNat 64 i ≠ xiP + BitVec.ofNat 64 j :=
  disj_bytes (F := (out ↦ₛ buf) ∗ (ivP ↦ₛ ivb) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F)
    (Satisfies.of_eq h (by unfold Shape; ac_rfl))

end

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.EGlue
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # From the contract's memory to `Layout`, and back (shared by the plain kernels)

`gfacts_of`: `Layout` and the frame's disjointness from a memory in `Shape`. `dlt_pro`, `dlt_end`:
the bytes the prologue and the rest of the run change. `shape_pro`, `shape_end`: the memory stays
in `Shape`, at the end with the output, `Xi` and `ivec` read off. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

theorem off32 (a : BitVec 64) (i : Nat) (h : 32 ≤ i) :
    a + 32#64 + BitVec.ofNat 64 (i - 32) = a + BitVec.ofNat 64 i := by
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add_ofNat,
    Nat.add_sub_cancel' h]

theorem ofNat_inj_small {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : BitVec.ofNat 64 i = BitVec.ofNat 64 j) : i = j := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

section
variable {m0 : Memory} {io : Option Bool} {fr : BitVec 64} {roH roK : Bool}
  {buf st : List (BitVec 8)} {F : SepProp}

theorem gfacts_of (g : LG)
    (h : m0 ⊨ Shape io g.inp g.out g.xiP g.ivP g.keyP fr roH roK g.x g.ks buf g.xi g.ivb st g.H F)
    (hbuf : buf.length = 16 * g.N) (hst : st.length = 112)
    (hxiL : g.xi.length = 16) (hivL : g.ivb.length = 16) (hks : KeySchedOk g.key g.ks)
    (hxl : g.x.length = 16 * g.N) (hb : 16 * g.N ≤ 2 ^ 36)
    (hsg : g.inp.toInt + 16 * g.N ≤ 2 ^ 63) (hip : io = none → g.inp = g.out ∧ buf = g.x)
    (hc0 : g.c0 = m0.read128 g.ivP) : GFacts g m0 fr := by
  have hksl : g.ks.length = 244 := hks.2.1
  have hnr : g.nr ≤ 14 := by
    obtain ⟨hkl, _⟩ := hks
    unfold LG.nr; rcases hkl with h | h | h <;> simp [Fips197.rounds, h]
  have hht : (htable g.H).length = 192 := htable_length g.H
  have rIv := sh_rd_iv h
  have rXi := sh_rd_xi h
  have wx := sh_wr_xi h
  have wi := sh_wr_iv h
  rw [hxiL] at wx
  rw [hivL] at wi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine
      { sched := hks, xLen := hxl, bound := hb, hsigned := hsg
        inR := sh_rd_in h hip, outW := ?_, outR := ?_, sep := ?_
        keyR := ?_, keys := keysOk_of_readable hks (sh_rd_key h), keyD := ?_
        xiR := ?_, tabR := ?_, tab := tabOk_of_readable (sh_rd_tab h), tabD := ?_
        xi := rXi, xiL := hxiL, xiW := wx, ivR := ?_, ivW := wi, ivD := ?_, xiv := ?_
        c0 := hc0, c0_iv := ?_ }
    · have := sh_wr_out h; rwa [hbuf] at this
    · intro j hj
      rw [owned_perm (sh_out h) j (by omega)]; rfl
    · intro i j hi hj e
      cases io with
      | none =>
        rw [(hip rfl).1] at e
        exact ofNat_inj_small (by omega) (by omega)
          (by have e2 := congrArg (· - g.out) e; simpa using e2)
      | some ro =>
        exact absurd e.symm (sh_d_out_in h j i (by omega) (by omega))
    · intro k len hk
      exact readable_rd (sh_rd_key h) k len (by omega)
    · intro i hi j hj e
      exact sh_d_out_key h j i (by omega) (by omega) e.symm
    · have := readable_rd rXi; rwa [hxiL] at this
    · have := readable_rd (sh_rd_tab h)
      intro k len hk
      exact this k len (by omega)
    · intro i hi hor j hj e
      rcases hor with h16 | h32
      · exact sh_d_out_xi h j i (by omega) (by omega) e.symm
      · have := sh_d_out_tab h j (i - 32) (by omega) (by omega)
        rw [off32 _ _ h32] at this
        exact this e.symm
    · have := readable_rd rIv; rwa [hivL] at this
    · intro i hi j hj e
      exact sh_d_out_iv h j i (by omega) (by omega) e.symm
    · intro i j hi hj
      exact sh_d_xi_iv h i j (by omega) (by omega)
    · have := leBytes_read128 rIv 0 (by omega) (m' := m0) fun _ _ => rfl
      rw [show g.ivP + BitVec.ofNat 64 0 = g.ivP from BitVec.add_zero _] at this
      rw [hc0, this, List.drop_zero, List.take_of_length_le (by omega)]
  · have := readable_rd (sh_rd_out h); rwa [hbuf] at this
  · intro i j hi hj e
    exact sh_d_out_fr h j i (by omega) (by omega) e.symm
  · intro i j hi hj
    exact sh_d_fr_xi h i j (by omega) (by omega)
  · intro i j hi hj
    exact sh_d_fr_iv h i j (by omega) (by omega)

end

section
variable {pl : Placement} {ex : String → Option (State → State)}

/-- The prologue changes only the 112 bytes below `sp`. -/
theorem dlt_pro {K : Nat} {s t : State} (A : AtPro pl ex K s t) :
    Dlt (InR (s.sp - 112#64) 112) s.mem t.mem := by
  refine ⟨A.perm, A.wok.anon, A.wok.lazy, fun a ha => ?_⟩
  have c := A.frame a fun j hj e => ha ⟨j, hj, e⟩
  exact ⟨read8_cells c, lazy_cells c⟩

/-- The rest of the run changes only output, `Xi` and `ivec` bytes. -/
theorem dlt_end {g : LG} {m0 : Memory} {E : Nat} {enc : Bool} {R : BitVec 5 → BitVec 64}
    {u : State} (A : AtEnd pl ex g m0 E enc R u) :
    Dlt (fun a => InR g.out (16 * g.N) a ∨ InR g.xiP 16 a ∨ InR g.ivP 16 a) m0 u.mem := by
  refine ⟨A.perm, A.wok.anon, A.wok.lazy, fun a ha => ?_⟩
  have c := A.frame a (fun j hj e => ha (Or.inl ⟨j, hj, e⟩))
    (fun j hj e => ha (Or.inr (Or.inl ⟨j, hj, e⟩))) (fun j hj e => ha (Or.inr (Or.inr ⟨j, hj, e⟩)))
  exact ⟨read8_cells c, lazy_cells c⟩

end

/-- The final memory, from the memory after the prologue and the contents read at the end. -/
theorem shape_end {m0 mf : Memory} {io : Option Bool} {inp out xiP ivP keyP fr : BitVec 64}
    {roH roK : Bool} {x ks buf xi ivb st y xi' ivb' : List (BitVec 8)} {H : BitVec 128}
    {F : SepProp} {N : Nat}
    (h : m0 ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F)
    (hbuf : buf.length = 16 * N) (hxiL : xi.length = 16) (hivL : ivb.length = 16)
    (hst : st.length = 112)
    (d : Dlt (fun a => InR out (16 * N) a ∨ InR xiP 16 a ∨ InR ivP 16 a) m0 mf)
    (ry : Readable mf out y) (hy : y.length = 16 * N)
    (rx : Readable mf xiP xi') (hx : xi'.length = 16)
    (ri : Readable mf ivP ivb') (hi : ivb'.length = 16) :
    ∃ st' : List (BitVec 8), st'.length = 112 ∧
      (mf ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks y xi' ivb' st' H F) := by
  unfold Shape at h
  obtain ⟨y1, y2, y3, y4, e1, e2, e3, e4, hf⟩ := back4 h d (fun a w => by
    rw [hbuf, hxiL, hivL]
    rcases w with w | w | w
    · exact Or.inl w
    · exact Or.inr (Or.inl w)
    · exact Or.inr (Or.inr (Or.inl w)))
  have q1 : y1 = y := bytes_eq_of_readable hf ry (by omega)
  have hf2 : mf ⊨ (xiP ↦ₛ y2) ∗ ((out ↦ₛ y1) ∗ (ivP ↦ₛ y3) ∗ (fr ↦ₛ y4) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F) :=
    Satisfies.of_eq hf (by ac_rfl)
  have q2 : y2 = xi' := bytes_eq_of_readable hf2 rx (by omega)
  have hf3 : mf ⊨ (ivP ↦ₛ y3) ∗ ((out ↦ₛ y1) ∗ (xiP ↦ₛ y2) ∗ (fr ↦ₛ y4) ∗ inPart io inp x ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F) :=
    Satisfies.of_eq hf (by ac_rfl)
  have q3 : y3 = ivb' := bytes_eq_of_readable hf3 ri (by omega)
  subst q1 q2 q3
  exact ⟨y4, by omega, hf⟩

/-- The prologue keeps the memory in `Shape` (with new frame bytes). -/
theorem shape_pro {m mt : Memory} {io : Option Bool} {inp out xiP ivP keyP fr : BitVec 64}
    {roH roK : Bool} {x ks buf xi ivb st : List (BitVec 8)} {H : BitVec 128} {F : SepProp}
    (h : m ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st H F)
    (hst : st.length = 112) (d : Dlt (InR fr 112) m mt) :
    ∃ st' : List (BitVec 8), st'.length = 112 ∧
      (mt ⊨ Shape io inp out xiP ivP keyP fr roH roK x ks buf xi ivb st' H F) := by
  have h1 := sh_fr h
  rw [← hst] at d
  obtain ⟨y, e, hy⟩ := back1 h1 d
  refine ⟨y, by omega, ?_⟩
  unfold Shape
  exact Satisfies.of_eq hy (by ac_rfl)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.EGlueMain
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The contract of a plain kernel on a nonempty input, from its core (shared by the kernels)

`main_nonempty`: `bti; cbz`, the prologue, the kernel's core (from `+0x2c` to the epilogue, a
hypothesis `core` proved per kernel), the epilogue and `ret`. `epi_done`: the epilogue restores
`x19 … x24` and `d8 … d15` from the frame the prologue wrote, and the run kept `x25 … x30`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D

theorem tz' (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

theorem bytesOfBlock_len (v : BitVec 128) : (bytesOfBlock v).length = 16 := by
  simp [bytesOfBlock]

theorem ghash_acc' {g : LG} {m0 : Memory} (L : Layout g m0) (enc : Bool) :
    ghashFrom g.H g.xi (g.hx enc) = bytesOfBlock (g.acc enc g.N) := by
  show bytesOfBlock (G g.H (blockOfBytes g.xi) ((chunks16 (g.hx enc)).map blockOfBytes)) = _
  rw [LG.acc, List.take_of_length_le (by rw [hx_length L enc])]

section
variable {pl : Placement} {ex : String → Option (State → State)}

theorem epi_done {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {K E : Nat} (SE : Slice E wEpi)
    (SE2 : Slice (E + 28) [3596551104#32]) (hE : E % 4 = 0 ∧ E + 32 ≤ 79792)
    (RE : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < E ∨ E + 4 * wEpi.length ≤ r.off)) = true)
    (RE2 : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < E + 28 ∨ E + 28 + 4 ≤ r.off)) = true)
    (s0 s t u : State)
    (hss : s.sp = s0.sp) (hsr : s.regs.regs = s0.regs.regs) (hsv : s.vregs.regs = s0.vregs.regs)
    (A : AtPro pl ex K s t) {g : LG} {enc : Bool}
    (AE : AtEnd pl ex g t.mem E enc t.regs.regs u) (hsp0 : g.sp0 = s0.sp - 112#64)
    (frO : ∀ i j, i < 112 → j < 16 * g.N →
      s0.sp - 112#64 + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j)
    (frX : ∀ i j, i < 112 → j < 16 → s0.sp - 112#64 + BitVec.ofNat 64 i ≠ g.xiP + BitVec.ofNat 64 j)
    (frI : ∀ i j, i < 112 → j < 16 → s0.sp - 112#64 + BitVec.ofNat 64 i ≠ g.ivP + BitVec.ofNat 64 j)
    (hRd : Rd u.mem u.sp 112) (Q : State → Prop)
    (hQ : ∀ s' : State, s'.status = .Running → s'.pc = s0.regs.regs 30#5 → s'.sp = s0.sp →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → s'.regs.regs k = s0.regs.regs k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (s'.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64) →
      s'.mem = u.mem → s'.regs.regs 0#5 = BitVec.ofNat 64 (16 * g.N) → Q s') :
    Reach cpu (P pl ex) u Q := by
  have usp : u.sp = s0.sp - 112#64 := AE.sp.trans hsp0
  have hi25 : ∀ k : BitVec 5, 25 ≤ k.toNat → u.regs.regs k = s0.regs.regs k := by
    intro k hk
    have n16 : k ≠ 16#5 := fun e => by rw [e] at hk; simp at hk
    have n8 : k ≠ 8#5 := fun e => by rw [e] at hk; simp at hk
    rw [AE.hi k hk, A.regs, upd_ne _ _ n8, upd_ne _ _ n16, hsr]
  have frv : ∀ j, j < 14 → ∀ a, a = s0.sp - 112#64 + BitVec.ofNat 64 (8 * j) →
      u.mem.read64 a = savedVal s0.regs.regs s0.vregs.regs j := by
    intro j hj a ha
    have sv := A.saved j hj
    rw [hss, hsr, hsv] at sv
    rw [← sv, ha]
    refine read64_congr fun i hi' => ?_
    rw [add_add_ofNat]
    refine AE.frame _ ?_ ?_ ?_
    · exact fun j' hj' => frO (8 * j + i) j' (by omega) hj'
    · exact fun j' hj' => frX (8 * j + i) j' (by omega) hj'
    · exact fun j' hj' => frI (8 * j + i) j' (by omega) hj'
  have frR : ∀ j, j < 6 → ∀ a, a = s0.sp - 112#64 + BitVec.ofNat 64 (8 * j) →
      u.mem.read64 a = s0.regs.regs (BitVec.ofNat 5 (19 + j)) := fun j hj a ha => by
    rw [frv j (by omega) a ha, savedVal, if_pos hj]
  have frD : ∀ j, 6 ≤ j → j < 14 → ∀ a, a = s0.sp - 112#64 + BitVec.ofNat 64 (8 * j) →
      u.mem.read64 a = (s0.vregs.regs (BitVec.ofNat 5 (2 + j))).truncate 64 := fun j h1 h2 a ha => by
    rw [frv j h2 a ha, savedVal, if_neg (by omega)]
  refine reach_epilogue hcpu hP SE SE2 hE RE RE2 u Q AE.run AE.code AE.pc AE.al hRd ?_
  intro s' hrun hpc hsp hreg hmem hps hv
  refine Reach.done (hQ s' hrun (hpc.trans (hi25 30#5 (by decide))) ?_ ?_ ?_ hmem ?_)
  · rw [hsp, usp]; exact BitVec.sub_add_cancel _ _
  · intro k h1 h2
    rw [hreg]
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize k.toNat = j at hk h1 h2
    subst hk
    interval_cases j <;>
      simp (config := { decide := true }) only [epiRegs, upd, if_true, if_false, Nat.reduceAdd] <;>
      first
      | exact hi25 _ (by decide)
      | (apply frR 0 (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frR 1 (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frR 2 (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frR 3 (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frR 4 (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frR 5 (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
  · intro k h1 h2
    rw [hv]
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize k.toNat = j at hk h1 h2
    subst hk
    interval_cases j <;>
      simp (config := { decide := true }) only [epiV, upd, if_true, if_false, Nat.reduceAdd] <;>
      rw [tz'] <;>
      first
      | (apply frD 6 (by decide) (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frD 7 (by decide) (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frD 8 (by decide) (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frD 9 (by decide) (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frD 10 (by decide) (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frD 11 (by decide) (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frD 12 (by decide) (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
      | (apply frD 13 (by decide) (by decide); rw [usp]; try simp; try (rw [BitVec.add_assoc]; rfl))
  · rw [hreg]
    have : (epiRegs u.regs.regs u.mem u.sp) 0#5 = u.regs.regs 0#5 := by
      simp (config := { decide := true }) only [epiRegs, upd, if_false]
    rw [this]; exact AE.x0

theorem x1_eq' {X1 : BitVec 64} {N : Nat} (h : X1.toNat = 128 * N) (hN : 128 * N < 2 ^ 64) :
    X1 = BitVec.ofNat 64 (128 * N) :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN])

set_option maxHeartbeats 1000000 in
/-- **The contract on a nonempty input**, from the kernel's core. -/
theorem main_nonempty {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {K E kl : Nat} {enc : Bool}
    (hkl0 : kl ≠ 0) {w : BitVec 32} {off : BitVec 64}
    (S1 : Slice K [0xd503245f#32, w]) (hw : decode w = some (.cbz .W64 false (.gpr 1#5) off))
    (R1 : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < K ∨ K + 8 ≤ r.off)) = true)
    (hK1 : K % 4 = 0 ∧ K + 8 ≤ 79792)
    (SP : Slice (K + 8) wPro) (hKP : K % 4 = 0 ∧ K + 44 ≤ 79792)
    (RP : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < K + 8 ∨ K + 8 + 4 * wPro.length ≤ r.off)) = true)
    (SE : Slice E wEpi) (SE2 : Slice (E + 28) [3596551104#32]) (hE : E % 4 = 0 ∧ E + 32 ≤ 79792)
    (RE : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < E ∨ E + 4 * wEpi.length ≤ r.off)) = true)
    (RE2 : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < E + 28 ∨ E + 28 + 4 ≤ r.off)) = true)
    (pl : Placement) (ex : String → Option (State → State)) (hEnv : AesGcmDebianAll.EnvOk pl ex)
    (core : CoreOk cpu pl ex K E kl enc)
    (gh : BulkGhost) (R : SepProp) (s0 : State) (hne : gh.input ≠ [])
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 K) (hrun : s0.status = .Running)
    (hpre : s0.mem ⊨ (kernelSpecF 112 kl enc).pre gh s0 ∗ roData pl ∗ R)
    (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem) :
    Reach cpu (P pl ex) s0 (Done pl (kernelSpecF 112 kl enc) gh R s0) := by
  have hP := placeable hEnv
  obtain ⟨io, roK, roH, key, ks, x, o, xi, H, ivb⟩ := gh
  change x ≠ [] at hne
  change s0.mem ⊨ (⌜NoSignedWrap (s0.readReg64 .x0) x.length ∧
      BulkOk kl (io, roK, roH, key, ks, x, o, xi, H, ivb) ∧
      (s0.readReg64 .x1).toNat = 8 * x.length⌝ ∗
    bulkMem (s0.readReg64 .x0) (s0.readReg64 .x2) (s0.readReg64 .x3) (s0.readReg64 .x4)
      (s0.readReg64 .x5) (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗ stackFrame s0 112) ∗
    roData pl ∗ R at hpre
  have hp1 : s0.mem ⊨ ⌜NoSignedWrap (s0.readReg64 .x0) x.length ∧
      BulkOk kl (io, roK, roH, key, ks, x, o, xi, H, ivb) ∧
      (s0.readReg64 .x1).toNat = 8 * x.length⌝ ∗
      (bulkMem (s0.readReg64 .x0) (s0.readReg64 .x2) (s0.readReg64 .x3) (s0.readReg64 .x4)
        (s0.readReg64 .x5) (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗ stackFrame s0 112 ∗
        (roData pl ∗ R)) := Satisfies.of_eq hpre (by ac_rfl)
  obtain ⟨⟨hnw, hok, hx1⟩, hp3⟩ := sat_pure_sep.mp hp1
  obtain ⟨hks, hkl, h16, h36, hol, hxiL, hivL⟩ := hok
  have hkl' : key.length = kl := hkl.resolve_left hkl0
  obtain ⟨buf, st, hbuf, hst, hip, hS0⟩ := pre_shape (fr := s0.sp - 112#64) hp3 hol
  -- the number of blocks
  have hxl : x.length = 16 * (x.length / 16) := by omega
  have hN : 1 ≤ x.length / 16 := by
    have : x.length ≠ 0 := fun e => hne (List.eq_nil_of_length_eq_zero e)
    omega
  have hx1' : (s0.readReg64 .x1).toNat = 128 * (x.length / 16) := by omega
  have hbig : 128 * (x.length / 16) < 2 ^ 64 := by omega
  have e1 : s0.regs.regs 1#5 = BitVec.ofNat 64 (128 * (x.length / 16)) := x1_eq' hx1' hbig
  have e1nz : s0.regs.regs 1#5 ≠ 0#64 := by
    rw [e1]; intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbig] at this
    simp at this; omega
  -- `bti; cbz` and the prologue
  refine reach_entry hP S1 hw R1 hK1 s0 _ hrun hCL hpc e1nz ?_
  have hW := sh_wr_fr hS0
  rw [hst] at hW
  refine prologue_run hcpu hP SP hKP RP { s0 with pc := pl.base + BitVec.ofNat 64 (K + 8) } rfl
    hrun hCL hal hW _ fun t A => ?_
  have dp0 := dlt_pro A
  have dp : Dlt (InR (s0.sp - 112#64) 112) s0.mem t.mem := dp0
  obtain ⟨st1, hst1, hS⟩ := shape_pro hS0 hst dp
  -- the ghost of the run
  let g : LG :=
    { inp := s0.readReg64 .x0, out := s0.readReg64 .x2, xiP := s0.readReg64 .x3,
      ivP := s0.readReg64 .x4, keyP := s0.readReg64 .x5, N := x.length / 16, key := key,
      ks := ks, x := x, H := H, xi := xi, ivb := ivb, c0 := t.mem.read128 (s0.readReg64 .x4),
      r0 := fun _ => 0#64, sp0 := s0.sp - 112#64 }
  have hsg : g.inp.toInt + 16 * g.N ≤ 2 ^ 63 := by
    have := hnw
    unfold NoSignedWrap at this
    show (s0.readReg64 .x0).toInt + 16 * ((x.length / 16 : Nat) : Int) ≤ 2 ^ 63
    omega
  have GF := gfacts_of g hS (by show buf.length = 16 * (x.length / 16); omega) hst1 hxiL hivL
    hks hxl (by show 16 * (x.length / 16) ≤ 2 ^ 36; omega) hsg
    (fun e => ⟨(hip e).1, (hip e).2⟩) rfl
  have rg : ∀ i : BitVec 5, i ≠ 16#5 → i ≠ 8#5 → t.regs.regs i = s0.regs.regs i :=
    fun i a b => by rw [A.regs, upd_ne _ _ b, upd_ne _ _ a]
  refine Reach.trans (core g t GF.L hkl' hN GF.houtR A.pc A.run A.code A.al A.sp
    (rg _ (by decide) (by decide)) ((rg _ (by decide) (by decide)).trans e1)
    (rg _ (by decide) (by decide)) (rg _ (by decide) (by decide))
    (by rw [A.regs]; rfl) (by rw [A.regs]; rfl)) fun u AE => ?_
  -- the final memory
  obtain ⟨st2, hst2, hF⟩ := shape_end hS (by show buf.length = 16 * (x.length / 16); omega)
    hxiL hivL hst1 (dlt_end AE) AE.out (y_length GF.L) AE.xi (bytesOfBlock_len _) AE.iv
    (bytesOfBlock_len _)
  have hRd : Rd u.mem u.sp 112 := by
    have := readable_rd (sh_rd_fr hF)
    rw [hst2] at this
    rw [AE.sp]; exact this
  refine epi_done hcpu hP SE SE2 hE RE RE2 s0 { s0 with pc := pl.base + BitVec.ofNat 64 (K + 8) }
    t u rfl rfl rfl A AE rfl GF.frO GF.frX GF.frI hRd _ ?_
  intro s' hrun' hpc' hsp' hr' hv' hmem' hx0'
  rw [← mkS_self s']
  refine done_of_mkS hrun' hpc' hsp' hr' hv' ?_
  have post := post_of_shape (fun e => (hip e).1) hst2 hF
  rw [show g.y = gctr key (blockOfBytes ivb) x from rfl,
    show bytesOfBlock (g.acc enc g.N) =
      ghashFrom H xi (if enc then gctr key (blockOfBytes ivb) x else x) from
      (ghash_acc' GF.L enc).symm] at post
  have h0 : ((mkS s' s'.pc s'.regs.regs s'.sp s'.pstate s'.mem s'.vregs.regs).readReg64 .x0).toNat =
      x.length := by
    have hx0'' : s'.regs.regs 0#5 = BitVec.ofNat 64 (16 * (x.length / 16)) := hx0'
    show (s'.regs.regs 0#5).toNat = _
    rw [hx0'', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine (congrArg (fun m : Memory => m ⊨ _) hmem').mpr ?_
  exact Satisfies.of_eq (sat_pure_sep.mpr ⟨h0, post⟩) (by
    simp only [kernelSpecF, bulkMemPost, stackFrame, sepConj_assoc]
    rfl)

end

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.Kdec.Base.Empty
/-! # The decrypt kernels on empty input

All three `unroll8_eor3_aes_gcm_dec_*_kernel` functions start `bti c; cbz x1, L` and end
`L: mov w0, #0; ret`.  On an empty input they return `0` with no memory touched; this proves the
contract `kernelSpec` for that case. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw Sp80038D

/-- The postcondition memory on empty input is the precondition memory. -/
theorem bulkMem_empty {enc : Bool} {inp out xiP ivP keyP : BitVec 64} {g : BulkGhost} {kl : Nat}
    (hok : BulkOk kl g) (he : g.input = []) {m : Memory} {F : SepProp}
    (h : m ⊨ bulkMem inp out xiP ivP keyP g ∗ F) :
    m ⊨ bulkMemPost enc inp out xiP ivP keyP g ∗ F := by
  obtain ⟨io, roK, roH, key, ks, x, o, xi, H, ivb⟩ := g
  change x = [] at he
  subst he
  obtain ⟨_, _, _, _, ho, hxi, hiv⟩ := hok
  have ho' : o = [] := List.eq_nil_of_length_eq_zero (by simpa using ho)
  subst ho'
  have hX : ghashFrom H xi [] = xi := by
    show bytesOfBlock (blockOfBytes xi) = xi
    exact bytesOfBlock_blockOfBytes xi hxi
  have hI : bytesOfBlock (incN (([] : List (BitVec 8)).length / 16) (blockOfBytes ivb)) = ivb := by
    show bytesOfBlock (incN 0 (blockOfBytes ivb)) = ivb
    rw [incN_zero]; exact bytesOfBlock_blockOfBytes ivb hiv
  have hy : ∀ c, gctr key c [] = [] := fun c => rfl
  have hif : (if enc = true then gctr key (blockOfBytes ivb) [] else []) = [] := by
    cases enc <;> simp [hy]
  refine Satisfies.mono ?_ h
  refine sepConj_mono ?_ (Entails.refl _)
  show (ioPre io inp out [] [] ∗ (xiP ↦ₛ xi) ∗ bytesIn roH (xiP + 32#64) (htable H) ∗ (ivP ↦ₛ ivb) ∗
      bytesIn roK keyP ks) ⊢
    (ioPost io inp out [] (gctr key (blockOfBytes ivb) []) ∗
      (xiP ↦ₛ ghashFrom H xi (if enc = true then gctr key (blockOfBytes ivb) [] else [])) ∗
      bytesIn roH (xiP + 32#64) (htable H) ∗
      (ivP ↦ₛ bytesOfBlock (incN (([] : List (BitVec 8)).length / 16) (blockOfBytes ivb))) ∗
      bytesIn roK keyP ks)
  rw [hif, hX, hI, hy]
  refine sepConj_mono ?_ (Entails.refl _)
  cases io with
  | none =>
    show (⌜inp = out⌝ ∗ (inp ↦ₛ [])) ⊢ (inp ↦ₛ [])
    apply SepProp.entails_iff.mpr
    intro hp hh
    rcases SepProp.holds_sepConj_iff.mp hh with ⟨h1, h2, hd, hu, hp1, hp2⟩
    rw [(SepProp.holds_pure_iff.mp hp1).1, Heap.union_empty_left] at hu
    rw [← hu] at hp2; exact hp2
  | some ro => exact Entails.refl _

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainE.PEmpty
/-! # The plain kernels on empty input

All six `aes_gcm_{enc,dec}_{128,192,256}_kernel` functions start `bti c; cbz x1, L` and end
`L: mov w0, #0; ret`.  On an empty input they return `0` with no memory touched; this proves the
contract `kernelSpecF frame kl enc` for that case (any frame, any CPU: the four instructions need
no capability). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw Sp80038D

/-- The empty-input run, generic in the function's offset `K` and the offset `E` of its exit. -/
theorem run_emptyF {cpu : V2.Cpu} (frame kl : Nat) (enc : Bool) (K E : Nat) (w : BitVec 32)
    (off : BitVec 64)
    (S1 : Slice K [0xd503245f#32, w]) (S2 : Slice E [0x52800000#32, 0xd65f03c0#32])
    (R1 : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < K ∨ K + 8 ≤ r.off)) = true)
    (R2 : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < E ∨ E + 8 ≤ r.off)) = true)
    (hw : decode w = some (.cbz .W64 false (.gpr 1#5) off))
    (hK : K % 4 = 0 ∧ K + 8 ≤ 79792) (hE : E % 4 = 0 ∧ E + 8 ≤ 79792)
    (htgt : ∀ b : BitVec 64, b + BitVec.ofNat 64 (K + 4) + off = b + BitVec.ofNat 64 E)
    (pl : Placement) (ex : String → Option (State → State)) (hEnv : EnvOk pl ex)
    (g : BulkGhost) (R : SepProp) (s0 : State) (he : g.input = [])
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 K) (hrun : s0.status = .Running)
    (hpre : s0.mem ⊨ (kernelSpecF frame kl enc).pre g s0 ∗ roData pl ∗ R)
    (hCL : (P pl ex).CodeLoaded s0.mem) :
    Reach cpu (P pl ex) s0 (Done pl (kernelSpecF frame kl enc) g R s0) := by
  have hP := placeable hEnv
  have f0 : (P pl ex).fetchMem s0.mem (pl.base + BitVec.ofNat 64 K) = some (.hint 0x22#7) :=
    fetch_slice hP hCL S1 0 K (by rfl) ⟨by omega, hK.1, by omega⟩
      (relocAt_none_of_range R1 (Nat.le_refl _) (by omega)) (by decide +kernel)
  have f1 : (P pl ex).fetchMem s0.mem (pl.base + BitVec.ofNat 64 (K + 4)) =
      some (.cbz .W64 false (.gpr 1#5) off) :=
    fetch_slice hP hCL S1 1 (K + 4) (by rfl) ⟨by omega, by omega, by omega⟩
      (relocAt_none_of_range R1 (by omega) (by omega)) hw
  have f2 : (P pl ex).fetchMem s0.mem (pl.base + BitVec.ofNat 64 E) =
      some (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0) :=
    fetch_slice hP hCL S2 0 E (by rfl) ⟨by omega, hE.1, by omega⟩
      (relocAt_none_of_range R2 (Nat.le_refl _) (by omega)) (by decide +kernel)
  have f3 : (P pl ex).fetchMem s0.mem (pl.base + BitVec.ofNat 64 (E + 4)) =
      some (.ret (.gpr 30#5)) :=
    fetch_slice hP hCL S2 1 (E + 4) (by rfl) ⟨by omega, by omega, by omega⟩
      (relocAt_none_of_range R2 (by omega) (by omega)) (by decide +kernel)
  have hpre1 : s0.mem ⊨ ⌜NoSignedWrap (s0.readReg64 .x0) g.input.length ∧ BulkOk kl g ∧
        (s0.readReg64 .x1).toNat = 8 * g.input.length⌝ ∗
      ((bulkMem (s0.readReg64 .x0) (s0.readReg64 .x2) (s0.readReg64 .x3) (s0.readReg64 .x4)
        (s0.readReg64 .x5) g ∗ stackFrame s0 frame) ∗ (roData pl ∗ R)) :=
    Satisfies.of_eq hpre (by simp only [kernelSpecF, sepConj_assoc])
  obtain ⟨⟨_, hok, hx1⟩, hmem⟩ := sat_pure_sep.mp hpre1
  have h1 : s0.regs.regs 1#5 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [he] at hx1
    simpa [State.readReg64, State.readReg, readGpr_eq, RegFile.read] using hx1
  have hcpu : CpuHas [] cpu := cpuHas_nil cpu
  rw [← mkS_self s0, hpc]
  refine Reach.mk hrun f0 ?_
  rw [ex_hint, pc4]
  refine Reach.mk hrun f1 ?_
  rw [ex_cbz 1#5 (by decide), if_pos h1, htgt]
  refine Reach.mk hrun f2 ?_
  rw [ex_movz32 0#5 (by decide), pc4]
  refine Reach.mk hrun f3 ?_
  rw [ex_ret]
  refine Reach.done (done_of_mkS hrun ?_ rfl ?_ (fun _ _ _ => rfl) ?_)
  · rw [upd_ne _ _ (by decide)]; rfl
  · intro k h19 _
    rw [upd_ne]
    · rfl
    · intro e; subst e; simp at h19
  · have hm : s0.mem ⊨ bulkMem (s0.readReg64 .x0) (s0.readReg64 .x2) (s0.readReg64 .x3)
        (s0.readReg64 .x4) (s0.readReg64 .x5) g ∗
        (stackFrame s0 frame ∗ (roData pl ∗ R)) :=
      Satisfies.of_eq hmem (sepConj_assoc _ _ _)
    have h2 := AesGcmKdec.bulkMem_empty (enc := enc) hok he hm
    have h0 : ((mkS s0 (upd s0.regs.regs 0#5 (((0#16).zeroExtend 64).truncate 32 |>.zeroExtend 64) 30#5)
        (upd s0.regs.regs 0#5 (((0#16).zeroExtend 64).truncate 32 |>.zeroExtend 64)) s0.sp s0.pstate
        s0.mem s0.vregs.regs).readReg64 .x0).toNat = g.input.length := by
      rw [he]
      show (upd s0.regs.regs 0#5 (((0#16).zeroExtend 64).truncate 32 |>.zeroExtend 64) 0#5).toNat = 0
      simp [upd]
    exact Satisfies.of_eq (sat_pure_sep.mpr ⟨h0, h2⟩) (by
      simp only [kernelSpecF, sepConj_assoc]; rfl)

/-! ## The six kernels (text offsets from the symbol table; exit at `+0x9cc`, …) -/

theorem sl_head_enc128 : Slice 15584 [0xd503245f#32, 0xb4004e01#32] := by unfold Slice; decide +kernel
theorem sl_empty_enc128 : Slice 18084 [0x52800000#32, 0xd65f03c0#32] := by unfold Slice; decide +kernel

/-- An empty-input run of the plain kernel at text offset `K`, cbz word `w` with branch offset `off`
and exit at `E`. -/
theorem emptyOf {cpu : V2.Cpu} {frame kl : Nat} {enc : Bool} {K E : Nat} {w : BitVec 32} {off : BitVec 64}
    (S1 : Slice K [0xd503245f#32, w]) (S2 : Slice E [0x52800000#32, 0xd65f03c0#32])
    (R1 : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < K ∨ K + 8 ≤ r.off)) = true)
    (R2 : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < E ∨ E + 8 ≤ r.off)) = true)
    (hw : decode w = some (.cbz .W64 false (.gpr 1#5) off))
    (hK : K % 4 = 0 ∧ K + 8 ≤ 79792) (hE : E % 4 = 0 ∧ E + 8 ≤ 79792)
    (hoff : BitVec.ofNat 64 (K + 4) + off = BitVec.ofNat 64 E)
    (pl : Placement) (ex : String → Option (State → State)) (hEnv : EnvOk pl ex)
    (g : BulkGhost) (R : SepProp) (s0 : State) (he : g.input = [])
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 K) (hrun : s0.status = .Running)
    (hpre : s0.mem ⊨ (kernelSpecF frame kl enc).pre g s0 ∗ roData pl ∗ R)
    (hCL : (P pl ex).CodeLoaded s0.mem) :
    Reach cpu (P pl ex) s0 (Done pl (kernelSpecF frame kl enc) g R s0) :=
  run_emptyF frame kl enc K E w off S1 S2 R1 R2 hw hK hE
    (fun b => by rw [BitVec.add_assoc, hoff]) pl ex hEnv g R s0 he hpc hrun hpre hCL

theorem empty_enc128 {cpu : V2.Cpu} {frame kl : Nat} {enc : Bool} (pl : Placement)
    (ex : String → Option (State → State)) (hEnv : EnvOk pl ex)
    (g : BulkGhost) (R : SepProp) (s0 : State) (he : g.input = [])
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 15584) (hrun : s0.status = .Running)
    (hpre : s0.mem ⊨ (kernelSpecF frame kl enc).pre g s0 ∗ roData pl ∗ R)
    (hCL : (P pl ex).CodeLoaded s0.mem) :
    Reach cpu (P pl ex) s0 (Done pl (kernelSpecF frame kl enc) g R s0) :=
  emptyOf (off := 0x9c0#64) sl_head_enc128 sl_empty_enc128 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by omega) (by omega) (by decide) pl ex hEnv g R s0 he hpc hrun hpre hCL

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.E128.Main
/-! # `publicOk` of `aes_gcm_enc_128_kernel` on every CPU with FP, ASIMD, AES and PMULL

Empty input: `bti c; cbz x1` to `mov w0, #0; ret` (`AesGcmPlain.empty_enc128`). Otherwise
`AesGcmPlain.main_nonempty` with the kernel's core `AesGcmPlain.E128.e128_core`: entry, prologue,
head, batches, tail, epilogue. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll

open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmDebian

theorem enc128p_sym : lookup "aes_gcm_enc_128_kernel" opensslDebianAesGcmAllText.symbols =
    some 15584 := by
  unfold opensslDebianAesGcmAllText; decide +kernel

theorem enc128p_slPro : Slice (15584 + 8) wPro := by unfold Slice; decide +kernel
theorem enc128p_slEpi : Slice 18052 wEpi := by unfold Slice; decide +kernel
theorem enc128p_slRet : Slice (18052 + 28) [3596551104#32] := by unfold Slice; decide +kernel

theorem cpuHas_of_reqAesPmull {cpu : V2.Cpu} (h : ReqAesPmull cpu) : CpuHas kbits cpu := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> assumption

theorem publicOk_aes_gcm_enc_128_kernel_dev :
    publicOk "aes_gcm_enc_128_kernel" (onCpu ReqAesPmull (kernelSpecF 112 16 true)) := by
  refine publicOk_of 15584 (by unfold opensslDebianAesGcmAllLib; decide +kernel) enc128p_sym
    (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE g R s0 hpc hrun hpre hal hCL => ?_
  have h1 : s0.mem ⊨ (⌜ReqAesPmull cpu⌝ ∗ (kernelSpecF 112 16 true).pre g s0) ∗ roData pl ∗ R :=
    hpre
  obtain ⟨hreq, h2⟩ := sat_pure_sep.mp (Satisfies.of_eq h1 (sepConj_assoc _ _ _))
  have hcpu : CpuHas kbits cpu := cpuHas_of_reqAesPmull hreq
  have hP := placeable hE
  by_cases he : g.input = []
  · exact empty_enc128 pl ex hE g R s0 he hpc hrun h2 hCL
  · exact main_nonempty hcpu (K := 15584) (E := 18052) (by decide) (off := 0x9c0#64)
      sl_head_enc128 (by decide +kernel) (by decide +kernel) (by omega) enc128p_slPro (by omega)
      (by decide +kernel) enc128p_slEpi enc128p_slRet (by omega) (by decide +kernel)
      (by decide +kernel) pl ex hE
      (fun g t L hkl hN houtR hpc hrun hCL hal hsp h0 h1 h2 h3 h8 h16 =>
        E128.e128_core_pf hP L hkl hN houtR hpc hrun hCL hal hsp h0 h1 h2 h3 h8 h16)
      g R s0 he hpc hrun h2 hal hCL

end AesGcmDebianAll
end

theorem solution : type_of% @AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel_dev := @AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel_dev
