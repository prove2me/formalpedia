-- Prove2me | solution 1 for AeadNoLeaksBoringssl.kseal_init5_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T03:25:36.261269+00:00
-- url     : https://prove2.me/submissions/3fa7282e-9c3e-4bf6-b8d7-892c1eb5888d

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_1c.hex_54.Def_AeadNoLeaksBoringssl_KsealCarve
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_03.hex_77.Thm_AeadNoLeaksBoringssl_codeOk_poly_hash_ad_internal
import Theorems.hex_3d.hex_15.Thm_AeadNoLeaksBoringssl_kseal_I5_loop

section
-- module Solutions.ChachaPoly2KsealC.Fw.SepCore
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

noncomputable instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

noncomputable instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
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
-- module Solutions.ChachaPoly2KsealC.Fw.Pieces
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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
-- module Solutions.ChachaPoly2KsealC.Fw.Region
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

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

end Arm64
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Mem64
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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
-- module Solutions.ChachaPoly2KsealC.Fw.Mem
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj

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

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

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

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.MkS
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Int
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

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

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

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

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Exec
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Fw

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
        exact absurd rfl (hg.2.1 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2,
    htr.trans (AeadNoLeaksK9Tr.trace_exec _ _ _ hg.2.2), hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) (htr' : s'.trace = s.trace) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, htr.trans htr', hq⟩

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

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Program
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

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

theorem cpuOk (h : EnvOk cpu env ex) : CpuOk cpu := h.1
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

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Fw.Call
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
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

namespace AeadNoLeaksK9Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Judgments -/

/-! ## Calls -/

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
    (htrace : ∀ sf : State, (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) →
      sf.trace = (mkS sb tgt r sp ps m v).trace)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  unfold V2.subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold V2.reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (hpres sf hsteps)
  exact Reach.steps hsteps (hcont sf h1 h2) (htrace sf h2)

/-- A call to a function of the library through its `codeOk` judgment (bytes below `2^48`), at its
entry: the callee's precondition with the lent data under `UserSpace.within`, and caller frame `F`.
The callee's contract must forbid every outcome but a normal return (else `call_entry_gen`). -/
theorem call_codeOk {α : Type} {cpu : V2.Cpu} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOk entry spec) {env : LibEnv} {ex : String → Option (State → State)}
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
    (hpre : m ⊨ UserSpace.within ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (htrace : ∀ sf : State, (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → sf.trace = (mkS sb tgt r sp ps m v).trace)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry (UserSpace.Spec.within (withData env.pl (spec cpu env))) x hOk hpan hexit hoom F
    hrun hal hCL hpres (by simpa only [UserSpace.Spec.within, withData, Lent] using hpre)
    (fun sf h2 => htrace sf (Satisfies.of_eq h2
      (by simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc])))
    fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc]))

/-! ## Hooks -/

end AeadNoLeaksK9Fw
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Carve
/-! # A read argument lying inside owned bytes, carved out as owned bytes

Copied from `ChachaPolyXGlue/Sep.lean` and `Calls.lean` (q726's glue proofs): `Det X y` (every heap of
`X` owns byte `y` with one value), `carve`/`uncarve`, and `arg_pkg` (their `nonce_pkg`): an argument
`argPre at_ s0 rs a bs` owned on its own or inside the regions of `X`, as owned bytes beside a rest
that gives both back. The kernels use it for the AD inside the output region (the `hash_ad` call). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern.C

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem add_sub_toNat (a y : BitVec 64) : a + BitVec.ofNat 64 (y - a).toNat = y := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem det_bytes {a y : BitVec 64} {bs : List (BitVec 8)} (hy : InRegion a bs.length y) :
    Det (a ↦ₛ bs) y := by
  refine ⟨bs[(y - a).toNat]'hy, fun h hh => ?_⟩
  have := bytes_phys hh _ hy
  rwa [add_sub_toNat] at this

theorem det_sepL {P Q : SepProp} {y : BitVec 64} (h : Det P y) : Det (P ∗ Q) y := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, _, rfl, hp, _⟩ := SepProp.holds_sepConj_iff.mp hx
  simp only [Heap.union, hb h₁ hp]

theorem det_read {X F : SepProp} {m : Memory} {y : BitVec 64} {b : BitVec 8}
    (hb : ∀ h : Heap, X.holds h → h.phys y = some (.rw b)) (hm : m ⊨ X ∗ F) : m.read8 y = b := by
  obtain ⟨h, hh, hmt⟩ := hm
  obtain ⟨h₁, h₂, _, rfl, hx, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have e : (h₁.union h₂).phys y = some (.rw b) := by simp only [Heap.union, hb h₁ hx]
  exact (hmt.1 y _ e).1

/-- Two memories satisfying `X` agree on the bytes `X` determines. -/
theorem same_read {X F0 F1 : SepProp} {m0 m1 : Memory} {y : BitVec 64} (hd : Det X y)
    (h0 : m0 ⊨ X ∗ F0) (h1 : m1 ⊨ X ∗ F1) : m0.read8 y = m1.read8 y := by
  obtain ⟨b, hb⟩ := hd
  rw [det_read hb h0, det_read hb h1]

theorem bytes_unique : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h h' : Heap},
    (a ↦ₛ bs).holds h → (a ↦ₛ bs).holds h' → h = h'
  | _, [], h, h', e, e' => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at e e'; rw [e, e']
  | a, b :: bs, _, _, e, e' => by
    obtain ⟨h1, h2, _, rfl, e1, r1⟩ := SepProp.holds_sepConj_iff.mp e
    obtain ⟨h1', h2', _, rfl, e1', r1'⟩ := SepProp.holds_sepConj_iff.mp e'
    rw [holds_pointsTo8_iff] at e1 e1'
    rw [e1, e1', bytes_unique r1 r1']

theorem uncarve (X : SepProp) (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ∗ Sub X a bs ⊢ X := by
  intro h hh
  obtain ⟨h1', h2, _, rfl, hb', h1, hb, _, hx⟩ := SepProp.holds_sepConj_iff.mp hh
  rw [bytes_unique hb hb'] at hx
  exact hx

theorem carve {X F : SepProp} {m : Memory} {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (hfix : ∀ y, InRegion a n y → Det X y) (hs : m ⊨ X ∗ F) :
    m ⊨ (a ↦ₛ m.readBytes a n) ∗ (Sub X a (m.readBytes a n) ∗ F) := by
  obtain ⟨h, hh, hm⟩ := hs
  obtain ⟨hX, hF, hd, rfl, hx, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  let h1 : Heap := regionHeap a n m
  let h2 : Heap := { hX with phys := fun y => if InRegion a n y then none else hX.phys y }
  have eX : hX = h1.union h2 := by
    apply Heap.ext
    · funext y
      simp only [Heap.union, h1, h2, regionHeap]
      by_cases hy : InRegion a n y
      · simp only [hy, if_true]
        obtain ⟨b, hb⟩ := hfix y hy
        have e := hb hX hx
        have e' : (hX.union hF).phys y = some (.rw b) := by simp only [Heap.union, e]
        rw [e, (hm.1 y _ e').1]
      · simp only [hy, if_false]
    · funext γ k; simp only [Heap.union, h1, h2, regionHeap]
    · funext γ k; simp only [Heap.union, h1, h2, regionHeap]
    · funext y; simp only [Heap.union, h1, h2, regionHeap, Bool.false_or]
  have d12 : h1.Disjoint h2 := by
    refine Heap.Disjoint.of_phys_left rfl rfl (fun y => ?_) rfl
    by_cases hy : InRegion a n y
    · right; left; simp only [h2, hy, if_true]
    · left; simp only [h1, regionHeap, hy, if_false]
  have dX : (h1.union h2).Disjoint hF := eX ▸ hd
  obtain ⟨d13, d23⟩ := (Heap.disjoint_union_left d12).mp dX
  have d1 : h1.Disjoint (h2.union hF) := (Heap.disjoint_union_right d23).mpr ⟨d12, d13⟩
  have hb1 : (a ↦ₛ m.readBytes a n).holds h1 := regionHeap_holds_bytes n a m hn
  refine ⟨hX.union hF, SepProp.holds_sepConj_iff.mpr ⟨h1, h2.union hF, d1, ?_, hb1,
    SepProp.holds_sepConj_iff.mpr ⟨h2, hF, d23, rfl, ⟨h1, hb1, d12, eX ▸ hx⟩, hf⟩⟩, hm⟩
  rw [eX, Heap.union_assoc]

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

end AeadNoLeaksK9Kern.C
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Lanes
/-! # Four 32-bit lanes of a 128-bit vector register

`v4 a b c d` is the vector whose lane 0 (bits 0-31) is `a`, lane 1 `b`, lane 2 `c`, lane 3 `d`.
Each lemma below computes one of the semantics' AdvSIMD expressions (as written in
`Arm64.execInstWithSvc`) on `v4` arguments, lane by lane. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern

open Arm64

theorem gl32 (x : BitVec 32) (n : Nat) (h : 32 ≤ n) : x.getLsbD n = false :=
  BitVec.getLsbD_of_ge x n h

theorem getLsbD_v4 (a b c d : BitVec 32) (i : Nat) :
    (v4 a b c d).getLsbD i =
      if i < 32 then a.getLsbD i else if i < 64 then b.getLsbD (i - 32)
      else if i < 96 then c.getLsbD (i - 64) else d.getLsbD (i - 96) := by
  unfold v4
  simp only [BitVec.getLsbD_append, Nat.sub_sub]
  by_cases h1 : i < 32
  · simp [h1]
  by_cases h2 : i < 64
  · simp [h1, h2, show i - 32 < 32 by omega]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show i - (32+32) < 32 by omega]
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show ¬ i - (32+32) < 32 by omega]

@[simp] theorem lane32_v4_0 (a b c d : BitVec 32) : lane32 0 (v4 a b c d) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_1 (a b c d : BitVec 32) : lane32 1 (v4 a b c d) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega,
    -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_2 (a b c d : BitVec 32) : lane32 2 (v4 a b c d) = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 64 + i < 32 by omega, show ¬ 64 + i < 64 by omega,
    show 64 + i < 96 by omega, -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_3 (a b c d : BitVec 32) : lane32 3 (v4 a b c d) = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 96 + i < 32 by omega, show ¬ 96 + i < 64 by omega,
    show ¬ 96 + i < 96 by omega, -BitVec.getLsbD_eq_getElem]

/-! ## Bitwise operations -/

/-! ## Lane-wise maps (`zipSimdLanes`, `mapSimdLanes` at 32 bits) -/

theorem M32_eq : M32 = 4294967295#128 := by decide

theorem lane_low (x : BitVec 128) (s : Nat) :
    ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
  rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]

/-- Four masked lanes `y j` (each below `2^32`) shifted into place form `v4`. -/
theorem or4_eq (y0 y1 y2 y3 : BitVec 32) :
    0#128 ||| (y0.setWidth 128 <<< 0) ||| (y1.setWidth 128 <<< 32) ||| (y2.setWidth 128 <<< 64) |||
      (y3.setWidth 128 <<< 96) = v4 y0 y1 y2 y3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, getLsbD_v4,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Bool.false_or]
  by_cases h1 : i < 32
  · simp [h1, gl32, show i < 64 by omega, show i < 96 by omega, show i < 128 by omega]
  by_cases h2 : i < 64
  · simp [h1, h2, gl32, show i < 96 by omega, show ¬ i - 32 ≥ 32 by omega]
    rw [gl32 _ _ (by omega)]; simp; omega
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show ¬ i < 32 by omega]
    rw [gl32 y0 _ (by omega), gl32 y1 _ (by omega)]; simp; omega
  · simp [h1, h2, h3]
    rw [gl32 y0 _ (by omega), gl32 y1 _ (by omega), gl32 y2 _ (by omega)]; simp; omega

theorem setWidth_and_M (z : BitVec 128) :
    z &&& 4294967295#128 = (z.setWidth 32).setWidth 128 := by
  have := lane_low z 0
  simp only [BitVec.ushiftRight_zero] at this
  rw [this]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']

/-- `zipSimdLanes` at 32-bit lanes on `Q = 1`, lane by lane. -/
theorem zip32_eq (x y : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 32 x y f =
      v4 ((f ((lane32 0 x).setWidth 128) ((lane32 0 y).setWidth 128)).setWidth 32)
        ((f ((lane32 1 x).setWidth 128) ((lane32 1 y).setWidth 128)).setWidth 32)
        ((f ((lane32 2 x).setWidth 128) ((lane32 2 y).setWidth 128)).setWidth 32)
        ((f ((lane32 3 x).setWidth 128) ((lane32 3 y).setWidth 128)).setWidth 32) := by
  have r : zipSimdLanes true 32 x y f = 0#128 |||
      ((f ((x >>> (0 * 32)) &&& M32) ((y >>> (0 * 32)) &&& M32) &&& M32) <<< (0 * 32)) |||
      ((f ((x >>> (1 * 32)) &&& M32) ((y >>> (1 * 32)) &&& M32) &&& M32) <<< (1 * 32)) |||
      ((f ((x >>> (2 * 32)) &&& M32) ((y >>> (2 * 32)) &&& M32) &&& M32) <<< (2 * 32)) |||
      ((f ((x >>> (3 * 32)) &&& M32) ((y >>> (3 * 32)) &&& M32) &&& M32) <<< (3 * 32)) := by
    simp [zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', M32_eq]
  rw [r]
  simp only [M32_eq, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, lane_low, setWidth_and_M]
  rw [← or4_eq]
  rfl

/-- `mapSimdLanes` at 32-bit lanes on `Q = 1`, lane by lane. -/
theorem map32_eq (x : BitVec 128) (f : BitVec 128 → BitVec 128) :
    mapSimdLanes true 32 x f =
      v4 ((f ((lane32 0 x).setWidth 128)).setWidth 32) ((f ((lane32 1 x).setWidth 128)).setWidth 32)
        ((f ((lane32 2 x).setWidth 128)).setWidth 32) ((f ((lane32 3 x).setWidth 128)).setWidth 32) := by
  have r : mapSimdLanes true 32 x f = 0#128 |||
      ((f ((x >>> (0 * 32)) &&& M32) &&& M32) <<< (0 * 32)) |||
      ((f ((x >>> (1 * 32)) &&& M32) &&& M32) <<< (1 * 32)) |||
      ((f ((x >>> (2 * 32)) &&& M32) &&& M32) <<< (2 * 32)) |||
      ((f ((x >>> (3 * 32)) &&& M32) &&& M32) <<< (3 * 32)) := by
    simp [mapSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', M32_eq]
  rw [r]
  simp only [M32_eq, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, lane_low, setWidth_and_M]
  rw [← or4_eq]
  rfl

theorem sw_add (a b : BitVec 32) : (a.setWidth 128 + b.setWidth 128).setWidth 32 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have := a.isLt; have := b.isLt
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega),
    Nat.mod_eq_of_lt (a := a.toNat + b.toNat) (by omega)]

/-- `ADD Vd.4S, Vn.4S, Vm.4S`. -/
theorem add4s_v4 (a b c d e f g h : BitVec 32) :
    add4s (v4 a b c d) (v4 e f g h) = v4 (a + e) (b + f) (c + g) (d + h) := by
  unfold add4s; rw [zip32_eq]; simp [sw_add]

/-! ## Rotations: `REV32 .8H`, `USHR`+`SLI`, `TBL` with `.Lrol8` -/

/-! ## `EXT` of a register with itself: lane rotations -/

/-! ## `ZIP1`/`ZIP2`, `DUP`, `INS` -/

theorem zip1s_v4 (a b c d e f g h : BitVec 32) : zip1s (v4 a b c d) (v4 e f g h) = v4 a e b f := by
  simp only [zip1s, zipE, getSimdLane, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.range']
  simp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_v4]
  interval_cases i <;> simp

theorem zip2s_v4 (a b c d e f g h : BitVec 32) : zip2s (v4 a b c d) (v4 e f g h) = v4 c g d h := by
  simp only [zip2s, zipE, getSimdLane, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.range']
  simp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_v4]
  interval_cases i <;> simp

theorem zip1d_v4 (a b c d e f g h : BitVec 32) : zip1d (v4 a b c d) (v4 e f g h) = v4 a b e f := by
  simp only [zip1d, zipE, getSimdLane, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.range']
  simp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_v4]
  interval_cases i <;> simp

theorem zip2d_v4 (a b c d e f g h : BitVec 32) : zip2d (v4 a b c d) (v4 e f g h) = v4 c d g h := by
  simp only [zip2d, zipE, getSimdLane, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, List.range']
  simp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_v4]
  interval_cases i <;> simp

theorem dup4s_eq (x : BitVec 64) :
    dup4s x = v4 (x.setWidth 32) (x.setWidth 32) (x.setWidth 32) (x.setWidth 32) := by
  unfold dup4s; rw [map32_eq]
  have : ((x.setWidth 128 &&& ((1#128 <<< 32) - 1#128)).setWidth 32) = x.setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [show ((1#128 <<< 32) - 1#128 : BitVec 128) = 4294967295#128 by decide,
      show (4294967295#128) = BitVec.ofNat 128 (2^32-1) by decide]
    simp [hi, show i < 64 by omega, show i < 128 by omega, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, -BitVec.getLsbD_eq_getElem]
    intro _
    rw [show (4294967295 : Nat) = 2^32 - 1 by rfl, Nat.testBit_two_pow_sub_one]; simp [hi]
  simp only [BitVec.zeroExtend_eq_setWidth] at *
  rw [this]

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.ChachaMath
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK9Kern

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## The double round -/

/-- A list of sixteen words, by its entries. -/
theorem list16_eta (l : List (BitVec 32)) (h : l.length = 16) :
    l = [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!, l[10]!, l[11]!,
      l[12]!, l[13]!, l[14]!, l[15]!] := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) : (qround st x y z w).length = st.length := by
  unfold qround; simp

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length]

theorem rounds_length (k : Nat) (st : List (BitVec 32)) : (rounds k st).length = st.length := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => simp only [rounds, Function.iterate_succ_apply] at *; rw [ih, innerBlock_length]

theorem rounds_succ (k : Nat) (st : List (BitVec 32)) : rounds (k + 1) st = innerBlock (rounds k st) := by
  simp only [rounds]; exact Function.iterate_succ_apply' innerBlock k st

theorem foldl_range_eq_rounds (st : List (BitVec 32)) :
    ∀ k, (List.range k).foldl (fun st _ => innerBlock st) st = rounds k st
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_eq_rounds st k, rounds_succ]
    simp only [List.foldl_cons, List.foldl_nil]

theorem chacha20Block_eq (key : List (BitVec 8)) (c : BitVec 32) (n : List (BitVec 8)) :
    chacha20Block key c n =
      serialize (List.zipWith (· + ·) (rounds 10 (initState key c n)) (initState key c n)) := by
  simp only [chacha20Block, foldl_range_eq_rounds]

/-! ## Bytes of a vector register (little-endian, as `ST1`/`STR Q` store it) -/

theorem vbytes_length (v : BitVec 128) : (vbytes v).length = 16 := by simp [vbytes]

theorem serialize_cons (w : BitVec 32) (l : List (BitVec 32)) :
    serialize (w :: l) = [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8] ++
      serialize l := by
  simp [serialize, List.range, List.range.loop]

theorem vbytes_v4 (a b c d : BitVec 32) : vbytes (v4 a b c d) = serialize [a, b, c, d] := by
  simp only [vbytes, serialize, List.range, List.range.loop, List.map, List.flatMap_cons,
    List.flatMap_nil]
  simp only [List.append_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', getLsbD_v4, hi, decide_true, Bool.true_and]
    interval_cases i <;> simp

theorem vbytes_xor (x y : BitVec 128) : vbytes (x ^^^ y) = xorBytes (vbytes x) (vbytes y) := by
  unfold vbytes xorBytes
  rw [List.zipWith_map]
  simp only [List.zipWith_self]
  congr 1; funext i
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [hj]

/-! ## `chacha20_encrypt` by blocks -/

/-! ## The NEON rounds

`qrH`: one quarter round on rows `A B C D` of one block held horizontally (one row per register),
then the `ext` rotations of the source (`sb`, `sd`: 4/12 for the column half, 12/4 for the diagonal
half). `qr4`: one quarter round on four blocks held vertically (lane `j` of every register is block
`j`); `vdbl`: a double round on sixteen such registers. -/

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Frame
/-! # The kernels' shared frame: constants, prologue, epilogue

`kconst`: the 64 bytes of `.rodata` the kernels load first (`CONSTS`, `INC`, `ROL8`, `CLAMP`), readable
from the lent data; the `adrp`/`add` pairs that address it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem kconstData_sym : kconstData.sym = kconstSym := by decide
theorem kconstData_mem : kconstData ∈ bsslAeadLib.data.filter (·.readOnly) := by
  simp [kconstData, bsslAeadLib, bsslAeadData]

theorem kconst_patched (pl : Placement) : bsslAeadLib.patchedData pl kconstData = bsslAeadPlacedData13 := by
  simp [PlacedLib.patchedData, kconstData, bsslAeadData]

theorem satK_left {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨h1, h2, hd, rfl, a, _⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, a, Heap.Matches.of_union_left hm⟩

theorem satK_right {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ Q :=
  satK_left (Satisfies.of_eq h (sepConj_comm _ _))

theorem sat_sepAll_memK {α : Type} (f : α → SepProp) : ∀ (L : List α) (x : α), x ∈ L →
    ∀ (m : Memory) (R : SepProp), m ⊨ sepAll (L.map f) ∗ R → m ⊨ f x
  | [], _, h, _, _, _ => by cases h
  | [a], x, h, m, R, hm => by
    have : x = a := by simpa using h
    subst this
    exact satK_left hm
  | a :: b :: L, x, h, m, R, hm => by
    have hm' : m ⊨ f a ∗ (sepAll ((b :: L).map f) ∗ R) :=
      Satisfies.of_eq hm (by simp only [List.map_cons, sepAll, sepConj_assoc])
    rcases List.mem_cons.mp h with rfl | h
    · exact satK_left hm'
    · exact sat_sepAll_memK f (b :: L) x h m R (satK_right hm')

/-- The constants are readable wherever the lent data is held. -/
theorem kconst_readable {m : Memory} {pl : Placement} {R : SepProp} (h : m ⊨ Lent pl ∗ R) :
    Readable m (pl.ρ kconstSym) bsslAeadPlacedData13 := by
  have h1 : m ⊨ roData pl ∗ (weakGot pl ∗ R) := Satisfies.of_eq h (by simp only [Lent, sepConj_assoc])
  unfold roData at h1
  have h2 := sat_sepAll_memK (fun d => pl.ρ d.sym ↦ᵣ bsslAeadLib.patchedData pl d) _ _
    kconstData_mem m _ h1
  rw [kconst_patched, kconstData_sym] at h2
  exact readable_of_ro (F := SepProp.emp) (Satisfies.of_eq h2 (sepConj_emp _).symm)

/-! ## One instruction, carrying `CodeLoaded` -/

theorem reach_stepCL {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : p.CodeLoaded s'.mem → Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) s' := he ▸ Step.exec (by simpa using hrun) (by simpa using hf)
  exact Reach.step hrun hf he (h (codeLoaded_steps (Steps.step hst (Steps.refl _)) hCL)) hg

/-! ## Prologue: `stp x29, x30, [sp, #-80]!; mov x29, sp; stp d8, d9, [sp, #16]; …; stp d14, d15, [sp, #64]` -/

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Frozen
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
set_option autoImplicit false
namespace AeadNoLeaksK9Kern.Frozen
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

end AeadNoLeaksK9Kern.Frozen
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.PolyMath
/-! # Poly1305 message accounting for the AEAD kernels

`accumulate` (RFC 8439's loop) over a message cut into 16-byte blocks, the AEAD's padded message,
and the final reduction modulo `2^130 - 5`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem leBytesToNum_lt (x : List (BitVec 8)) : leBytesToNum x < 256 ^ x.length := by
  induction x with
  | nil => simp [leBytesToNum]
  | cons b x ih =>
    simp only [leBytesToNum, List.foldr_cons, List.length_cons] at *
    have := b.isLt
    rw [Nat.pow_succ]
    have h2 : (List.foldr (fun b acc => b.toNat + 256 * acc) 0 x + 1) * 256 ≤ 256 ^ x.length * 256 :=
      Nat.mul_le_mul_right _ ih
    simp only [Nat.add_mul] at h2
    simp at this
    omega

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Within
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern.W

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK9Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `UserSpace.range_of_owns`, proved here. -/
theorem range_of_owns' {h : Heap} {base : BitVec 64} {len : Nat} (hu : UserSpace.HeapOk h)
    (hlen : 0 < len) (hown : ∀ i < len, (h.phys (base + BitVec.ofNat 64 i)).isSome = true) :
    UserSpace.Range base len := by
  unfold UserSpace.Range
  have h0 : base.toNat < 2 ^ 48 := by
    have := hu _ (Or.inl (hown 0 hlen)); unfold UserSpace.Addr at this; simpa using this
  by_contra hc
  have hi : 2 ^ 48 - base.toNat < len := by omega
  have := hu _ (Or.inl (hown _ hi))
  unfold UserSpace.Addr at this
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have : (base.toNat + (2 ^ 48 - base.toNat) % 2 ^ 64) % 2 ^ 64 = 2 ^ 48 := by
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 48 - base.toNat < 2 ^ 64)]; omega
  omega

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
  sat_sep_mono h (within_elim X)

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (within_split P Q)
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
  exact range_of_owns' hok hn (bytes_phys bs a h₁ hp)

theorem rng_bytesIn {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (bytesIn ro a bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  unfold bytesIn at h
  cases ro
  · exact rng_bytes h hn
  · obtain ⟨h0, hh, hm⟩ := h
    obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
    exact range_of_owns' hok hn (bytesRO_phys bs a h₁ hp)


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
  exact range_of_owns' hok hn (bytesRO_phys bs a h₁ hp)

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

theorem Bnd_pure_sep {p : Prop} {Q : SepProp} (h : p → Bnd Q) : Bnd (⌜p⌝ ∗ Q) := by
  intro x hx
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hx
  have e1 : h₁ = Heap.empty := hp.1
  rw [e1, Heap.union_empty_left]
  exact h hp.2 _ hq

theorem within_rest {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    m ⊨ UserSpace.within B ∗ (UserSpace.within A ∗ R) :=
  Satisfies.of_eq (within_split' h) (by ac_rfl)

theorem wl {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within A ∗ F := ⟨_, within_split' h⟩

theorem wr {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within B ∗ F := ⟨_, within_rest h⟩

end AeadNoLeaksK9Kern.W
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.HashAdCall
/-! # The kernels' call to `.Lpoly_hash_ad_internal`

`bl` at text offset `Fo` (a pc-relative word, no relocation) to the helper at text `0x2e80`
(`hashAdAddr`, 320 bytes before `chacha20_poly1305_seal`), through the sibling statement
`codeOk_poly_hash_ad_internal_v2`: the AD `bytesIn ro x3 ad` and the lent data are passed and given back,
the accumulator advances by `ad ++ pad16 ad`, registers outside `hashAdWrites` and vector registers
other than `v20` are kept. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem hashAdAddr_base (pl : Placement) : hashAdAddr pl = pl.base + BitVec.ofNat 64 11904 := by
  have hl : lookup "chacha20_poly1305_seal" bsslAeadText.symbols = some 12224 := by
    unfold bsslAeadText; decide +kernel
  unfold hashAdAddr
  rw [fnAddr_of hl]
  bv_omega

/-- The call: from the `bl` at text offset `Fo` to the instruction after it, with the
contract of `.Lpoly_hash_ad_internal`. -/
theorem hashAd_call {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex) {Fo : Nat} {w : BitVec 32} {off : BitVec 64}
    (S : Slice Fo [w]) (hr : bsslAeadText.relocAt? Fo = none) (hFo : Fo % 4 = 0 ∧ Fo + 4 ≤ 28888)
    (hd : decode w = some (.bl off)) (ht : BitVec.ofNat 64 Fo + off = BitVec.ofNat 64 11904)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P env.pl ex).CodeLoaded m) (hal : sp &&& 0b1111#64 = 0#64)
    {ro : Bool} {ad : List (BitVec 8)} {F : SepProp}
    (h4 : (r 4#5).toNat = ad.length)
    (hcl : clamp ((r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat) = (r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat)
    (h15 : r 15#5 = 1#64) (h10 : (r 10#5).toNat ≤ 4)
    (hB : W.Bnd (bytesIn ro (r 3#5) ad ∗ Lent env.pl))
    (hm : m ⊨ (bytesIn ro (r 3#5) ad ∗ Lent env.pl) ∗ F)
    (h : ∀ (sb : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      sb.status = .Running → (P env.pl ex).CodeLoaded m' →
      (r' 10#5).toNat ≤ 4 →
      acc3 (r' 8#5) (r' 9#5) (r' 10#5) % p1305 =
        accumulate ((r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat) (acc3 (r 8#5) (r 9#5) (r 10#5))
          (ad ++ pad16 ad) % p1305 →
      (∀ i : BitVec 5, i.toNat ∉ hashAdWrites →
        r' i = upd r 30#5 (env.pl.base + BitVec.ofNat 64 Fo + 4#64) i) →
      (∀ i : BitVec 5, i ≠ 20#5 → v' i = v i) →
      (m' ⊨ (bytesIn ro (r 3#5) ad ∗ Lent env.pl) ∗ F) →
      Reach cpu (P env.pl ex)
        (mkS sb (env.pl.base + BitVec.ofNat 64 Fo + 4#64) r' sp ps' m' v') Q) :
    Reach cpu (P env.pl ex) (mkS s0 (env.pl.base + BitVec.ofNat 64 Fo) r sp ps m v) Q := by
  have hP := placeable hE
  have hf : (P env.pl ex).fetchMem m (env.pl.base + BitVec.ofNat 64 Fo) = some (.bl off) := by
    have := fetch_slice hP hCL S 0 Fo (w := w) rfl ⟨by simp, hFo.1, hFo.2⟩ hr hd
    exact this
  refine reach_stepCL hrun hCL hf (ex_bl off) ?_
  intro _
  have htgt : env.pl.base + BitVec.ofNat 64 Fo + off = hashAdAddr env.pl := by
    rw [hashAdAddr_base, BitVec.add_assoc, ht]
  have rd : ∀ i : BitVec 5, i ≠ 31#5 → i ≠ 30#5 →
      (mkS s0 (env.pl.base + BitVec.ofNat 64 Fo + off)
        (upd r 30#5 (env.pl.base + BitVec.ofNat 64 Fo + 4#64)) sp ps m v).readReg64 (.gpr i) = r i := by
    intro i h1 h2
    rw [mkS_readGpr, if_neg h1, upd_ne _ _ h2]
  have hw : m ⊨ UserSpace.within (hashAdSpec.pre (ro, ad)
      (mkS s0 (env.pl.base + BitVec.ofNat 64 Fo + off)
        (upd r 30#5 (env.pl.base + BitVec.ofNat 64 Fo + 4#64)) sp ps m v) ∗ Lent env.pl) ∗ F := by
    simp only [hashAdSpec, rOf]
    rw [rd 3#5 (by decide) (by decide), rd 4#5 (by decide) (by decide), rd 10#5 (by decide) (by decide),
      rd 15#5 (by decide) (by decide), rd 16#5 (by decide) (by decide), rd 17#5 (by decide) (by decide)]
    refine W.within_pre ?_ ?_
    · rw [sepConj_assoc]; exact W.Bnd_pure_sep fun _ => hB
    · rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
      rw [sepConj_assoc] at hm
      exact ⟨⟨h4, hcl, h15, h10⟩, hm⟩
  have hpan : ∀ x s s', (hashAdSpec).onPanic x s s' = ⌜False⌝ := fun _ _ _ => rfl
  have hexit : ∀ x c s s', (hashAdSpec).onExit x c s s' = ⌜False⌝ := fun _ _ _ _ => rfl
  have hoom : ∀ x s s', (hashAdSpec).onOom x s s' = ⌜False⌝ := fun _ _ _ => rfl
  refine call_codeOk (spec := fun _ _ => hashAdSpec.keepsTrace) (ro, ad)
    AeadNoLeaksBoringssl.codeOk_poly_hash_ad_internal hE hpan hexit hoom htgt F hrun hal hCL ?_ hw ?_ ?_
  · exact fun sf hs => Frozen.steps_cl hs _ hCL
  · intro sf hpost
    simp only [Spec.keepsTrace] at hpost
    rw [sepConj_assoc, sat_pure_sep] at hpost
    exact hpost.1
  intro sf hret hpost
  have e : mkS sf sf.pc sf.regs.regs sf.sp sf.pstate sf.mem sf.vregs.regs = sf := mkS_self sf
  rw [hret.pc, hret.sp, upd_same] at e
  rw [← e]
  simp only [Spec.keepsTrace] at hpost
  rw [sepConj_assoc, sat_pure_sep] at hpost
  replace hpost := hpost.2
  simp only [hashAdSpec] at hpost
  rw [sepConj_assoc, sat_pure_sep] at hpost
  obtain ⟨⟨p10, pacc, pregs, pv⟩, hm'⟩ := hpost
  have rf : ∀ i : BitVec 5, i ≠ 31#5 → sf.readReg64 (.gpr i) = sf.regs.regs i :=
    fun i hi => readGpr_eq sf i hi
  rw [rd 3#5 (by decide) (by decide)] at hm'
  rw [rf 10#5 (by decide)] at p10
  simp only [accOf, rOf] at pacc
  rw [rf 8#5 (by decide), rf 9#5 (by decide), rf 10#5 (by decide), rd 8#5 (by decide) (by decide),
    rd 9#5 (by decide) (by decide), rd 10#5 (by decide) (by decide), rd 16#5 (by decide) (by decide),
    rd 17#5 (by decide) (by decide)] at pacc
  exact h sf _ _ _ _ hret.running hret.code p10 pacc (fun i hi => pregs i hi) (fun i hi => pv i hi)
    (Satisfies.of_eq hm' (by ac_rfl))

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.IoMem
/-! # The input and output buffers of the AEAD kernels mid-run

`ioMid b y j`: the buffers of `b` (in place or separate) after the kernel has written the first `j`
bytes of its output `y`. From `IoBuf.pre` (`j = 0`) to `IoBuf.post` (`j = n`), with the input still
readable from offset `j` (in place, the unwritten output bytes are the input's), and one 16-byte or
one 1-byte store advancing `j`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- The input from offset `j` is readable, in place as the output bytes not yet written. -/
theorem ioMid_readable {b : IoBuf} {y : List (BitVec 8)} {j : Nat} {m : Memory} {F : SepProp}
    (hok : b.Ok) (hj : j ≤ y.length) (hs : m ⊨ ioMid b y j ∗ F) :
    Readable m (b.inp + BitVec.ofNat 64 j) (b.x.drop j) := by
  unfold ioMid at hs
  unfold IoBuf.Ok at hok
  cases hm : b.mode with
  | overlap => rw [hm] at hs; exact (sat_pure_sep.mp hs).1.elim
  | inPlace =>
    rw [hm] at hs hok
    obtain ⟨hio, hlen, htake⟩ := hok
    have hr := readable_take_drop (readable_of_rw hs) j (b.x.length - j)
    rw [hio]
    have e : ((y.take j ++ b.o.drop j).drop j).take (b.x.length - j) = b.x.drop j := by
      rw [List.drop_left' (by simp; omega), ← List.drop_take, htake]
    rw [e] at hr; exact hr
  | separate ro =>
    rw [hm] at hs
    have hr := readable_take_drop (readable_of_bytesIn (Satisfies.of_eq hs (by ac_rfl) :
      m ⊨ bytesIn ro b.inp b.x ∗ ((b.out ↦ₛ (y.take j ++ b.o.drop j)) ∗ F))) j b.x.length
    have e : (b.x.drop j).take b.x.length = b.x.drop j := List.take_of_length_le (by simp)
    rw [e] at hr; exact hr

theorem splice_take_drop (y o new : List (BitVec 8)) (j k : Nat) (hjy : j + k ≤ y.length)
    (hjo : j + k ≤ o.length) (hnew : new = (y.drop j).take k) :
    splice (y.take j ++ o.drop j) j new = y.take (j + k) ++ o.drop (j + k) := by
  subst hnew
  have l1 : (y.take j).length = j := by simp; omega
  have l2 : ((y.drop j).take k).length = k := by simp; omega
  unfold splice
  rw [List.take_left' l1, l2, List.drop_append, l1,
    show (y.take j).drop (j + k) = [] from List.drop_eq_nil_of_le (by rw [l1]; omega), List.nil_append,
    List.drop_drop, show j + (j + k - j) = j + k by omega, List.take_add, List.append_assoc]

theorem ioMid_len (b : IoBuf) (y : List (BitVec 8)) (j : Nat) (hj : j ≤ y.length) (hjo : j ≤ b.o.length) :
    (y.take j ++ b.o.drop j).length = b.o.length := by
  simp; omega

/-- A 16-byte store of the next output bytes. -/
theorem ioMid_write128 {b : IoBuf} {y : List (BitVec 8)} {j : Nat} {m : Memory} {F : SepProp}
    (hj : j + 16 ≤ y.length) (hjo : j + 16 ≤ b.o.length) (hs : m ⊨ ioMid b y j ∗ F) (w : BitVec 128)
    (hw : leBytes 16 w = (y.drop j).take 16) :
    m.canWrite (b.out + BitVec.ofNat 64 j) 16 = true ∧
      (m.write128 (b.out + BitVec.ofNat 64 j) w ⊨ ioMid b y (j + 16) ∗ F) := by
  have hl := ioMid_len b y j (by omega) (by omega)
  unfold ioMid at hs ⊢
  cases hm : b.mode with
  | overlap => rw [hm] at hs; exact (sat_pure_sep.mp hs).1.elim
  | inPlace =>
    rw [hm] at hs
    have h := sat_write128 hs j (by omega) w
    rw [splice_take_drop y b.o _ j 16 hj hjo hw] at h
    exact h
  | separate ro =>
    rw [hm] at hs
    have h := sat_write128 (Satisfies.of_eq hs (by ac_rfl) :
      m ⊨ (b.out ↦ₛ (y.take j ++ b.o.drop j)) ∗ (bytesIn ro b.inp b.x ∗ F)) j (by omega) w
    rw [splice_take_drop y b.o _ j 16 hj hjo hw] at h
    exact ⟨h.1, Satisfies.of_eq h.2 (by ac_rfl)⟩

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Run
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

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
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 28888 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : bsslAeadText.relocAt? (F + 4 * k) = none :=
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

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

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

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AeadNoLeaksK9Fw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AeadNoLeaksK9Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AeadNoLeaksK9Fw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AeadNoLeaksK9Fw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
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

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-! ## The plain kernels' extra shapes -/

theorem simdLoadRegs_rest (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).regs = s.regs ∧ (simdLoadRegs sz m n vt ea s).sp = s.sp ∧
        (simdLoadRegs sz m n vt ea s).mem = s.mem
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    exact simdLoadRegs_rest sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))

/-! ## The ChaCha20-Poly1305 kernels' extra shapes

Base-register offsets are natural numbers read modulo `2^64` (`BitVec.ofNat 64`): a decrement
(`sub xn, xn, #imm`, `ldrb wt, [xn, #-1]!`) adds `2^64 - imm` and reduces modulo `2^64`. -/

theorem mono_storeRegs (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory),
      Mono m (simdStoreRegs .Q128 rd k vt ea m)
  | 0, _, _, m => Mono.refl m
  | k + 1, vt, ea, m => by
    rw [simdStoreRegs]
    exact Mono.trans (mono_write128 m ea (rd vt)) (mono_storeRegs rd k _ _ _)

/-- `ld1 {vt.16b, …}, [xn], #16k`. -/
theorem one_ld1n_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (k : Nat) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz k (.gpr n) true 31#5 vt) d
      (upd d n (d n + (BitVec.ofNat 64 (k * 16)).toNat)) [⟨some n, d n, k * 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have hl := simdLoadRegs_rest (SimdMemSize.ofQ true) s.mem k vt (s.readReg64 (.gpr n)) s
  have r1 := rel_of r hl.1 hl.2.1 (by rw [hl.2.2]; exact Mono.refl _)
  have r2 := rel_write r1 hn h31 (BitVec.ofNat 64 (k * 16))
  have e2 : ∀ ea : BitVec 64, (simdLoadRegs (SimdMemSize.ofQ true) s.mem k vt ea s).readReg64 (.gpr n) =
      s.readReg64 (.gpr n) := fun ea => by
    have := (simdLoadRegs_rest (SimdMemSize.ofQ true) s.mem k vt ea s).1
    rw [AeadNoLeaksK9Fw.readGpr_eq _ n h31, AeadNoLeaksK9Fw.readGpr_eq _ n h31, this]
  rw [e2] at r2
  exact rel_of r2 rfl rfl (Mono.refl _)

/-- `st1 {vt.16b, …}, [xn], #16k`. -/
theorem one_st1n_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (k : Nat) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz k (.gpr n) true 31#5 vt) d
      (upd d n (d n + (BitVec.ofNat 64 (k * 16)).toNat)) [⟨some n, d n, k * 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.setMem (simdStoreRegs .Q128 s.readVReg128 k vt (s.readReg64 (.gpr n)) s.mem)) :=
    rel_of r rfl rfl (mono_storeRegs _ _ _ _ _)
  exact rel_of (rel_write r1 hn h31 (BitVec.ofNat 64 (k * 16))) rfl rfl (Mono.refl _)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Run2
attribute [-simp] _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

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
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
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
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-- A conditional branch. -/
theorem reach_bcond {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {c : CondCode} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.bCond c off))
    (k : Reach cpu p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q) :
    Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_bcond]
  exact k

/-! ## The signed conditions after `cmp a, b` -/

theorem cond_ge (a b : BitVec 64) :
    ConditionHolds .GE (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt ≤ a.toInt) := by
  have h : (AddWithCarry64 a (~~~b) true).2.n = (a - b).msb := by
    show (AddWithCarry64 a (~~~b) true).1.msb = _
    rw [awc_sub]
  have hv : (AddWithCarry64 a (~~~b) true).2.v =
      ((1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb != (a - b).msb) := by
    show (_ != (AddWithCarry64 a (~~~b) true).1.msb) = _
    rw [awc_sub]; rfl
  have hs : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)) =
      a.signExtend 65 - b.signExtend 65 := by
    rw [BitVec.signExtend_not (by omega : 0 < 64), BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  have hw : (a.signExtend 65 - b.signExtend 65).toInt = a.toInt - b.toInt := by
    have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
    have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
    rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  show ((AddWithCarry64 a (~~~b) true).2.n == (AddWithCarry64 a (~~~b) true).2.v) = _
  rw [h, hv, hs]
  have m65 : (a.signExtend 65 - b.signExtend 65).msb = decide (a.toInt - b.toInt < 0) := by
    rw [BitVec.msb_eq_toInt, hw]
  have m64 : (a - b).msb = decide ((a - b).toInt < 0) := BitVec.msb_eq_toInt
  rw [m65, m64, BitVec.toInt_sub]
  have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
  have key : (decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) ==
      (decide (a.toInt - b.toInt < 0) != decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0))) =
      !(decide (a.toInt - b.toInt < 0)) := by
    cases decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) <;>
      cases decide (a.toInt - b.toInt < 0) <;> rfl
  rw [key, ← decide_not, decide_eq_decide]
  omega

theorem cond_gt (a b : BitVec 64) :
    ConditionHolds .GT (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt < a.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .GT ps = (!ps.z && ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, res_eq]
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide]
    omega

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.Sym
/-! # The symbolic executor of the ChaCha20-Poly1305 kernels

`T.run is T.init` executes the instruction list `is` symbolically (by evaluation, `decide +kernel`):
the result `σ` holds, for each register, an expression (`T.E` for vector, `T.A` for general
registers) over the entry state, the memory as a chain of stores (`T.M`), and the flags.
`T.run_agree` (soundness): `T.Agree s (runI is s) σ`, i.e. every register of the state after the
block (`runI`, the success branch of every memory access) is the denotation of its expression.

The denotations use the named operations of `Ops.lean` (`add4s`, `rev32h`, `sli4s`, `tbl1`,
`mulLo`, `umulh`, `adcV`, `adcC`, ...) and BitVec `^^^ &&& ||| ~~~ + - >>>`, plus the few
operations below that `Ops.lean` lacks (`extr64`, `cselF`, `ldb`, `umovW`, `insE`).

**Flags and carries.** `σ.f = some (x, y, c)` means the flags are those of
`AddWithCarry64 x y c` (`ADDS x, y`: `(x, y, false)`; `SUBS x, y`: `(x, ~~~y, true)`;
`ADCS x, y`: `(x, y, carry-in)`; `SBCS x, y`: `(x, ~~~y, carry-in)`); `none`: the entry flags.
A carry-in is a `T.C`: a literal, the entry carry, or `carry x y c` (the carry out of
`AddWithCarry64 x y c`, denoted `adcC`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Kern

open Arm64 AeadNoLeaksK9Fw

/-! ## Operations not in `Ops.lean` -/

namespace T

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

section
variable {s0 s : State} {σ : SSt}

theorem cin_ok (h : Agree s0 s σ) : s.pstate.c = σ.cin.den s0 := by
  rw [h.f]
  unfold SSt.cin flagsDen
  rcases σ.f with _ | ⟨x, y, c⟩ <;> rfl

theorem rdX_ok (h : Agree s0 s σ) {r : Reg} {a : A} (e : rdX σ r = some a) : s.readReg64 r = a.den s0 := by
  cases r with
  | gpr n =>
    simp only [rdX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      rw [AeadNoLeaksK9Fw.readGpr_eq s n hn]; exact h.x n
  | xzr => cases e; rfl
  | sp => cases e; exact h.sp

theorem ag_adv (h : Agree s0 s σ) : Agree s0 s.advancePC σ := ⟨h.v, h.x, h.m, h.f, h.sp⟩

theorem ag_wv (h : Agree s0 s σ) (d : BitVec 5) (e : E) {x : BitVec 128} (hx : x = e.den s0) :
    Agree s0 (s.writeVReg128 d x) (σ.setV d e) := by
  refine ⟨fun j => ?_, h.x, h.m, h.f, h.sp⟩
  show (if j = d then x else s.vregs.regs j) = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem ag_wx (h : Agree s0 s σ) {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ') {x : BitVec 64}
    (hx : x = a.den s0) : Agree s0 (s.writeReg64 r x) σ' := by
  cases r with
  | gpr n =>
    simp only [wrX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      have hw : s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
        have := AeadNoLeaksK9Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
        rw [AeadNoLeaksK9Fw.mkS_self, if_neg hn] at this
        exact this
      rw [hw]
      refine ⟨h.v, fun k => ?_, h.m, h.f, h.sp⟩
      show upd s.regs.regs n x k = (upd σ.x n a k).den s0
      unfold upd
      split
      · exact hx
      · exact h.x k
  | xzr => cases e; exact ⟨h.v, h.x, h.m, h.f, h.sp⟩
  | sp => cases e

theorem ag_ps (h : Agree s0 s σ) (t : A × A × C) {ps : PState} (hp : ps = flagsDen s0 (some t)) :
    Agree s0 (s.setPState ps) (σ.setF t) := ⟨h.v, h.x, h.m, hp, h.sp⟩

theorem ag_mem (h : Agree s0 s σ) (me : M) {mm : Memory} (hm : mm = me.den s0) :
    Agree s0 (s.setMem mm) (σ.setM me) := ⟨h.v, h.x, hm, h.f, h.sp⟩

theorem addOff_den (b : A) (off : BitVec 64) : (addOff b off).den s0 = b.den s0 + off := by
  unfold addOff
  split
  · rename_i h; subst h; simp
  · rfl

/-- A vector instruction writing `d`. -/
theorem ag_v1 (h : Agree s0 s σ) {i : Instr} {d : BitVec 5} {e : E} (x : BitVec 128)
    (he : eff i s = (s.writeVReg128 d x).advancePC) (hx : x = e.den s0) : Agree s0 (eff i s) (σ.setV d e) := by
  rw [he]; exact ag_adv (ag_wv h d e hx)

/-- An integer instruction writing `r`. -/
theorem ag_x1 (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (x : BitVec 64) (he : eff i s = (s.writeReg64 r x).advancePC) (hx : x = a.den s0) :
    Agree s0 (eff i s) σ' := by
  rw [he]; exact ag_adv (ag_wx h e hx)

/-- An integer instruction writing `r` and the flags. -/
theorem ag_xf (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (t : A × A × C) (x : BitVec 64) (ps : PState)
    (he : eff i s = ((s.writeReg64 r x).setPState ps).advancePC) (hx : x = a.den s0)
    (hp : ps = flagsDen s0 (some t)) : Agree s0 (eff i s) (σ'.setF t) := by
  rw [he]; exact ag_adv (ag_ps (ag_wx h e hx) t hp)

end

/-! ## Vector instructions -/

theorem snd_three {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {rm opc rn rd : BitVec 5} (hs : sThree q u size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdThreeSame q u size rm opc rn rd) s) σ' := by
  unfold sThree at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · refine ag_v1 h (s.readVReg128 rn ^^^ s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; simp only [BitVec.xor_self]; rfl
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (s.readVReg128 rn &&& s.readVReg128 rm) rfl (by simp only [E.den, ← h.v]; rfl)
  · refine ag_v1 h (s.readVReg128 rn ||| s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; rw [BitVec.or_self]; exact h.v rn
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (add4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sub4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_two {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {opc rn rd : BitVec 5} (hs : sTwo q u size opc rn rd σ = some σ') :
    Agree s0 (eff (.simdTwoRegMisc q u size opc rn rd) s) σ' := by
  unfold sTwo at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (~~~(s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (rev32h (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_shift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {immh : BitVec 4}
    {immb : BitVec 3} {opc rn rd : BitVec 5} (hs : sShift q op immh immb opc rn rd σ = some σ') :
    Agree s0 (eff (.simdImmShift q op immh immb opc rn rd) s) σ' := by
  unfold sShift at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (ushr4s 20 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (ushr4s 25 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 12 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 7 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_ext {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sExt q rm imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdExt q rm imm4 rn rd) s) σ' := by
  unfold sExt at hs
  cases q
  · cases hs
  · simp only [if_true, Option.some.injEq] at hs; subst hs
    exact ag_v1 h (ext16 (s.readVReg128 rn) (s.readVReg128 rm) imm4.toNat) rfl
      (by simp only [E.den, ← h.v]; rfl)

theorem snd_perm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {size : BitVec 2}
    {rm : BitVec 5} {opc : BitVec 3} {rn rd : BitVec 5} (hs : sPerm q size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdPermute q size rm opc rn rd) s) σ' := by
  unfold sPerm at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (zipE 32 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 32 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem tbl_eq (s : State) (rm rn rd : BitVec 5) :
    eff (.simdTbl true rm 0#2 false rn rd) s =
      (s.writeVReg128 rd (tbl1 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  show (s.writeVReg128 rd _).advancePC = _
  congr 2
  have key : ∀ (i ix : Nat), (if ix < 16 * ((0#2).toNat + 1) then
      s.readVReg128 (rn + BitVec.ofNat 5 (ix / 16)) >>> (ix % 16 * 8) &&& 255#128
      else if false = true then s.readVReg128 rd >>> (i * 8) &&& 255#128 else 0#128) =
      (if ix < 16 * 1 then (s.readVReg128 rn >>> ((ix % 16) * 8)) &&& 0xff#128 else 0#128) := by
    intro i ix
    by_cases hlt : ix < 16
    · rw [if_pos (by simpa using hlt), if_pos (by simpa using hlt), Nat.div_eq_of_lt hlt]
      simp
    · have h1 : ¬ ix < 16 * ((0#2).toNat + 1) := by simpa using hlt
      have h2 : ¬ ix < 16 * 1 := by simpa using hlt
      simp only [h1, h2, if_false, Bool.false_eq_true]
  simp only [key]
  rfl

theorem snd_tbl {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5} {len : BitVec 2}
    {isTbx : Bool} {rn rd : BitVec 5} (hs : sTbl q rm len isTbx rn rd σ = some σ') :
    Agree s0 (eff (.simdTbl q rm len isTbx rn rd) s) σ' := by
  unfold sTbl at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  exact ag_v1 h _ (tbl_eq s rm rn rd) (by simp only [E.den, ← h.v]; rfl)

theorem snd_ins {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {imm5 : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sIns q op imm5 imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdInsDup q op imm5 imm4 rn rd) s) σ' := by
  unfold sIns at hs
  split at hs
  · exact ag_x1 h hs (umovW 8 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 1 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  all_goals first
    | (obtain ⟨a, ha, hs⟩ := Option.map_eq_some_iff.mp hs
       subst hs
       have hx := rdX_ok h ha
       first
         | exact ag_v1 h (insX 8 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 32 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 1 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | skip)
    | (simp only [Option.some.injEq] at hs; subst hs
       exact ag_v1 h (insE 32 0 0 (s.readVReg128 rn) (s.readVReg128 rd)) rfl
         (by simp only [E.den, ← h.v]; rfl))
    | cases hs
  · refine ag_v1 h (dup4s (s.readReg64 (Reg.fromZRBits rn))) rfl ?_
    simp only [E.den, ← hx]

/-! ## Integer instructions -/

theorem snd_carry {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} (hs : sCarry w op rd rn rm σ = some σ') :
    Agree s0 (eff (.addSubCarry w op rd rn rm) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  have hc := cin_ok h
  cases op
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)

theorem snd_addShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sAddShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.addSubShift w op rd rn rm sh amt) s) σ' := by
  unfold sAddShift at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_false_fst, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1
        (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).2 rfl
        (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).2 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
  · cases hs

theorem snd_imm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn : Reg} {imm : BitVec 12} {sh : Bool} (hs : sImm w op rd rn imm sh σ = some σ') :
    Agree s0 (eff (.addSubImm w op rd rn imm sh) s) σ' := by
  unfold sImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1 rfl
        (by rw [awc_false_fst, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1
        (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).2 rfl
        (by rw [hx]; rfl) (by rw [hx]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1 rfl
        (by rw [awc_sub, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).2 rfl
        (by rw [awc_sub, hx]; rfl) (by rw [hx]; rfl)
  · cases hs

theorem snd_logImm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64} (hs : sLogImm w op rd rn mask σ = some σ') :
    Agree s0 (eff (.logicalImm w op rd rn mask) s) σ' := by
  unfold sLogImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    exact ag_x1 h hs (s.readReg64 rn &&& mask) rfl (by rw [hx]; rfl)
  · exact ag_x1 h hs (0#64 ||| mask) rfl (by rw [BitVec.zero_or]; rfl)
  · cases hs

theorem snd_logShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sLogShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.logicalShift w op rd rn rm sh amt) s) σ' := by
  unfold sLogShift at hs
  split at hs
  · obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hy := rdX_ok h hb
    exact ag_x1 h hs (0#64 ||| (s.readReg64 rm <<< 0)) rfl
      (by rw [BitVec.shiftLeft_zero, BitVec.zero_or, hy])
  · cases hs

theorem snd_movz {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : MoveWideOp}
    {rd : Reg} {imm : BitVec 16} {hw : Nat} (hs : sMovz w op rd imm hw σ = some σ') :
    Agree s0 (eff (.moveWide w op rd imm hw) s) σ' := by
  unfold sMovz at hs
  split at hs
  · exact ag_x1 h hs ((imm.zeroExtend 64) <<< hw) rfl rfl
  · cases hs

theorem ubfm_lsr (dst src : BitVec 64) (r : Nat) (hr : r < 64) :
    evalBitfield .W64 .UBFM dst src r 63 = src >>> r := by
  simp +decide [evalBitfield, Nat.mod_eq_of_lt hr]

theorem snd_bf {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : BitfieldOp}
    {rd rn : Reg} {immr imms : Nat} (hs : sBf w op rd rn immr imms σ = some σ') :
    Agree s0 (eff (.bitfield w op rd rn immr imms) s) σ' := by
  unfold sBf at hs
  split at hs
  · split at hs
    · rename_i hr
      obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
      have hx := rdX_ok h ha
      exact ag_x1 h hs (evalBitfield .W64 .UBFM (s.readReg64 rd) (s.readReg64 rn) immr 63) rfl
        (by rw [ubfm_lsr _ _ _ hr, hx]; rfl)
    · cases hs
  · cases hs

theorem snd_extr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {rd rn rm : Reg} {lsb : Nat}
    (hs : sExtr w rd rn rm lsb σ = some σ') : Agree s0 (eff (.extr w rd rn rm lsb) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  exact ag_x1 h hs (extr64 (s.readReg64 rn) (s.readReg64 rm) lsb) rfl (by rw [hx, hy]; rfl)

theorem snd_dp3 {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : DataProc3Op}
    {rd rn rm ra : Reg} (hs : sDp3 w op rd rn rm ra σ = some σ') :
    Agree s0 (eff (.dataProc3 w op rd rn rm ra) s) σ' := by
  unfold sDp3 at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (mulLo (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (umulh (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · cases hs

theorem snd_csel {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : CondSelectOp}
    {rd rn rm : Reg} {cc : CondCode} (hs : sCsel w op rd rn rm cc σ = some σ') :
    Agree s0 (eff (.condSelect w op rd rn rm cc) s) σ' := by
  unfold sCsel at hs
  split at hs
  · rename_i x y c hf
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    have hp : s.pstate = (AddWithCarry64 (x.den s0) (y.den s0) (c.den s0)).2 := by rw [h.f, hf]; rfl
    exact ag_x1 h hs (if ConditionHolds cc s.pstate = true then s.readReg64 rn else s.readReg64 rm) rfl
      (by rw [hx, hy, hp]; rfl)
  · cases hs

/-! ## Memory instructions -/

theorem snd_ldp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {signed : Bool}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sLdp w signed rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.ldp w signed rt1 rt2 addr) s) σ' := by
  unfold sLdp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.Offset (.gpr n) off)) s =
        ((s.writeReg64 rt1 (s.mem.read64 (s.readReg64 (.gpr n) + off))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + off + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h1 (by simp only [A.den, M.den, addOff_den, ← h.m, hb])) hs
      (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.PostIndex (.gpr n) off)) s =
        (((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt1
          (s.mem.read64 (s.readReg64 (.gpr n)))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) h1
      (by simp only [A.den, M.den, ← h.m, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_stp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sStp w rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.stp w rt1 rt2 addr) s) σ' := by
  unfold sStp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    have e : eff (.stp .W64 rt1 rt2 (.Offset (.gpr n) off)) s =
        (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n) + off) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + off + 8#64) (s.readReg64 rt2))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_mem h _ (by simp only [A.den, M.den, addOff_den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.stp .W64 rt1 rt2 (.PostIndex (.gpr n) off)) s =
        ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + 8#64) (s.readReg64 rt2))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
      hs (by simp only [A.den, hb]))
  · cases hs

theorem snd_ldr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {sz : MemWidth}
    {signed : Bool} {rt : Reg} {addr : AddrMode} (hs : sLdr w sz signed rt addr σ = some σ') :
    Agree s0 (eff (.ldr w sz signed rt addr) s) σ' := by
  unfold sLdr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.ldr .W64 .X64 false rt (.Offset (.gpr n) off)) s =
        (s.writeReg64 rt (s.mem.read64 (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx h hs (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldr .W32 .B8 false rt (.PreIndex (.gpr n) off)) s =
        ((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt
          (ldb s.mem (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_str {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    (hs : sStr sz rt addr σ = some σ') : Agree s0 (eff (.str sz rt addr) s) σ' := by
  unfold sStr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.str .B8 rt (.PostIndex (.gpr n) off)) s =
        ((s.setMem (s.mem.writeSized .B8 (s.readReg64 (.gpr n)) (s.readReg64 rt))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha])) hs
      (by simp only [A.den, hb]))
  · cases hs

theorem ldRegs_ok {s0 : State} (m : M) (mem : Memory) (hm : mem = m.den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (s : State) (σ : SSt) (ea : BitVec 64),
      Agree s0 s σ → ea = b.den s0 + off →
      Agree s0 (simdLoadRegs .Q128 mem k vt ea s) (ldRegs m k vt b off σ)
  | 0, _, _, _, _, _, h, _ => h
  | k + 1, vt, off, s, σ, ea, h, he => by
    rw [simdLoadRegs, ldRegs]
    refine ldRegs_ok m mem hm b k (vt + 1#5) (off + 16#64) _ _ _ (ag_wv h vt _ ?_) ?_
    · simp only [E.den, addOff_den, ← hm, ← he]; rfl
    · rw [he, BitVec.add_assoc]

theorem stRegs_ok {s0 : State} (rd : BitVec 5 → BitVec 128) (vals : BitVec 5 → E)
    (hv : ∀ j, rd j = (vals j).den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (mem : Memory) (me : M) (ea : BitVec 64),
      mem = me.den s0 → ea = b.den s0 + off →
      simdStoreRegs .Q128 rd k vt ea mem = (stRegs vals k vt b off me).den s0
  | 0, _, _, _, _, _, hm, _ => hm
  | k + 1, vt, off, mem, me, ea, hm, he => by
    rw [simdStoreRegs, stRegs]
    refine stRegs_ok rd vals hv b k (vt + 1#5) (off + 16#64) _ _ _ ?_ ?_
    · simp only [M.den, addOff_den, ← hm, ← he, ← hv]; rfl
    · rw [he, BitVec.add_assoc]

theorem snd_multi {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {isLoad q : Bool} {size : BitVec 2}
    {nregs : Nat} {rn : Reg} {postIdx : Bool} {rm vt : BitVec 5}
    (hs : sMulti isLoad q nregs rn postIdx rm vt σ = some σ') :
    Agree s0 (eff (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s) σ' := by
  unfold sMulti at hs
  split at hs
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    cases hs
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) false rm vt) s =
        (simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).advancePC := rfl
    rw [e]
    exact ag_adv (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero]))
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) true 31#5 vt) s =
        ((simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero])) hs ?_)
    simp only [A.den, hb]
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi false true size nregs (.gpr n) true 31#5 vt) s =
        ((s.setMem (simdStoreRegs .Q128 s.readVReg128 nregs vt (s.readReg64 (.gpr n)) s.mem)).writeReg64
          (.gpr n) (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ag_mem h _ ?_) hs ?_)
    · exact stRegs_ok _ _ h.v _ _ _ _ _ _ _ h.m (by rw [hb, BitVec.add_zero])
    · simp only [A.den, hb]
  · cases hs

/-! ## One instruction, a block -/

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  cases i
  case simdThreeSame => exact snd_three h hs
  case simdTwoRegMisc => exact snd_two h hs
  case simdImmShift => exact snd_shift h hs
  case simdExt => exact snd_ext h hs
  case simdPermute => exact snd_perm h hs
  case simdTbl => exact snd_tbl h hs
  case simdInsDup => exact snd_ins h hs
  case simdLdSt1Multi => exact snd_multi h hs
  case addSubCarry => exact snd_carry h hs
  case addSubShift => exact snd_addShift h hs
  case addSubImm => exact snd_imm h hs
  case logicalImm => exact snd_logImm h hs
  case logicalShift => exact snd_logShift h hs
  case moveWide => exact snd_movz h hs
  case bitfield => exact snd_bf h hs
  case extr => exact snd_extr h hs
  case dataProc3 => exact snd_dp3 h hs
  case condSelect => exact snd_csel h hs
  case nop => cases hs; exact ag_adv h
  case ldp => exact snd_ldp h hs
  case stp => exact snd_stp h hs
  case ldr => exact snd_ldr h hs
  case str => exact snd_str h hs
  all_goals cases hs

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

/-! ## Snapshots (for the generated files)

`snap σ` lists the 32 vector expressions, the 32 general-register expressions, the memory and the
flags; one `decide +kernel` evaluates `run` once and compares the whole snapshot. -/

theorem snap_v {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.v (BitVec.ofNat 5 j) = V.getD j (.lit 0#128) := by
  have := congrArg (fun t => t.1.getD j (.lit 0#128)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_x {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.x (BitVec.ofNat 5 j) = X.getD j (.lit 0#64) := by
  have := congrArg (fun t => t.2.1.getD j (.lit 0#64)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_m {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.m = m := congrArg (fun t => t.2.2.1) h

theorem snap_f {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.f = f := congrArg (fun t => t.2.2.2) h

/-- From one evaluation: the block runs symbolically, with snapshot `t`. -/
theorem of_snap {is : List Instr} {t : List E × List A × M × Option (A × A × C)}
    (h : (run is init).map snap = some t) :
    ∃ σ, run is init = some σ ∧ snap σ = t := by
  cases e : run is init with
  | none => rw [e] at h; cases h
  | some σ => rw [e] at h; exact ⟨σ, rfl, Option.some.inj h⟩

end T
end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kern.V2Step
/-! # Stepping v2 extension words: the v2 fetch, and `LD4R {Vt.4S-Vt+3.4S}, [Xn]` (with and without `#16` post-index) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Fetch at an aligned offset of the block, v2: decode of the relocated word by the v2 decoder. -/
theorem fetch_word_v2 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    V2.fetchMem V2.isa (P pl ex) m (pl.base + BitVec.ofNat 64 off) =
      V2.decode V2.isa (bsslAeadText.patchedWord pl off) := by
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
  simp only [V2.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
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

/-- v2 fetch of the unrelocated word `i` of a slice (the extension's instruction `d`). -/
theorem fetch_slice_v2 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {d : V2.Decoded V2.isa}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : V2.decode V2.isa w = some d) :
    V2.fetchMem V2.isa (P pl ex) m (pl.base + BitVec.ofNat 64 off) = some d := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word_v2 hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

end AeadNoLeaksK9Fw

namespace AeadNoLeaksK9Kern

open Arm64 Arm64.Obj AeadNoLeaksK9Port
open AeadNoLeaksK9Fw (P)

/-- The four words of the kernels (`seal` / `open`): `ld4r {v0-v3}, [x11]`, `ld4r {v5-v8}, [x5], #16`,
`ld4r {v10-v13}, [x5], #16`, `ld4r {v15-v18}, [x5]`. -/
theorem decode_4d60e960 : V2.decode V2.isa 0x4d60e960#32 = some (.ext (ld4rI false 11#5 0#5)) := by
  rfl
theorem decode_4dffe8a5 : V2.decode V2.isa 0x4dffe8a5#32 = some (.ext (ld4rI true 5#5 5#5)) := by
  rfl
theorem decode_4dffe8aa : V2.decode V2.isa 0x4dffe8aa#32 = some (.ext (ld4rI true 5#5 10#5)) := by
  rfl
theorem decode_4d60e8af : V2.decode V2.isa 0x4d60e8af#32 = some (.ext (ld4rI false 5#5 15#5)) := by
  rfl

theorem reqs_ld4r (post : Bool) (n vt : BitVec 5) :
    V2.isa.reqs (ld4rI post n vt) = [V2.Hwcap.FP, V2.Hwcap.ASIMD] := rfl

theorem rep_eq (m : Memory) (a : BitVec 64) :
    mapSimdLanes true 32 0#128 (fun _ => (m.readSized .W32 false a).zeroExtend 128) = rep4s m a := by
  rw [map32_eq]
  simp only [BitVec.zeroExtend_eq_setWidth, rep4s]
  rw [BitVec.setWidth_setWidth_of_le _ (by omega)]

theorem exec_ld4r (post : Bool) (n vt : BitVec 5) (hn : n ≠ 31#5) (s : State)
    (hr : s.mem.canRead (s.regs.read n) 16 = true) :
    V2.isa.exec (ld4rI post n vt) s =
      { s with
        regs := if post then s.regs.write n (s.regs.read n + 16#64) else s.regs
        vregs := ld4rV s.vregs s.mem (s.regs.read n) vt
        pc := s.pc + 4#64 } := by
  have hn' : (n == 31#5) = false := by simpa using hn
  show V2.execSimdLane (ld4rL post n vt) s = _
  simp only [V2.execSimdLane, V2.laneShape, ld4rL]
  simp only [checkRegSPAligned, State.readReg64, hn', Bool.false_eq_true, if_false, Bool.not_true,
    MemWidth.bytes, Bool.not_true]
  cases post <;>
  · simp [List.range, List.range.loop, State.writeVReg128, State.advancePC,
      State.writeReg64, hn', hr, rep_eq, ld4rV, MemWidth.ofBits]

/-- One step of `LD4R {Vt.4S-Vt+3.4S}, [Xn]` / `[Xn], #16` on a CPU with FP and Advanced SIMD. -/
theorem r_ld4r {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop}
    {s0 : State} {pc : BitVec 64} {m : Memory} {ps : PState} {rf : RegFile} {vf : VRegFile}
    (post : Bool) (n vt : BitVec 5) (hn : n ≠ 31#5)
    (hrun : s0.status = .Running)
    (hf : V2.fetchMem V2.isa (P pl ex) m pc = some (.ext (ld4rI post n vt)))
    (hcpu : AeadNoLeaksK9Fw.CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)
    (hr : m.canRead (rf.read n) 16 = true)
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps
      (if post then rf.write n (rf.read n + 16#64) else rf) (ld4rV vf m (rf.read n) vt))) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) := by
  obtain ⟨sf, h1, htr, h2⟩ := h
  have hg : cpu.hasAll (V2.isa.reqs (ld4rI post n vt)) = true := by
    rw [reqs_ld4r]
    simp only [V2.Cpu.hasAll, List.all_eq_true]
    intro b hb
    exact hcpu b hb
  have hs := V2.Step.exec (E := V2.isa) (cpu := cpu) (prog := P pl ex) (s := mkS s0 pc m ps rf vf)
    (d := .ext (ld4rI post n vt)) (by simpa using hrun) (by simpa using hf)
  have e : V2.execDecoded cpu (P pl ex) (V2.Decoded.ext (E := V2.isa) (ld4rI post n vt)) (mkS s0 pc m ps rf vf) =
      mkS s0 (pc + 4#64) m ps (if post then rf.write n (rf.read n + 16#64) else rf) (ld4rV vf m (rf.read n) vt) := by
    have hg' : cpu.hasAll (V2.Decoded.ext (E := V2.isa) (ld4rI post n vt)).reqs = true := hg
    simp only [V2.execDecoded, hg', if_true]
    rw [exec_ld4r post n vt hn _ (by simpa using hr)]
    simp only [mkS]
  rw [e] at hs
  exact ⟨sf, V2.Steps.step hs h1, htr, h2⟩

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.SealMath
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK9Port.gread_write_ne _root_.AeadNoLeaksK9Port.gread_write_same _root_.AeadNoLeaksK9Port.vread_write_ne _root_.AeadNoLeaksK9Port.vread_write_same
/-!
# Pure-math facts about the RFC 8439 reference functions, for the seal kernel

Lengths, the block structure of `chacha20Encrypt`, the Poly1305 loop `accumulate` on 16-aligned
pieces, the AEAD message `macData`, and the order in which the seal kernel hashes
`ct ++ ex ++ pad16 (ct ++ ex)`. `List.replicate n 0#8` plays the role of `zeros n`.
-/

namespace AeadNoLeaksK9S

open ChachaPolyBoringssl Poly1305Boringssl

/-! ## ChaCha20 block length -/

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) :
    (qround st x y z w).length = st.length := by
  simp [qround]

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length]

theorem foldl_innerBlock_length (l : List Nat) (st : List (BitVec 32)) :
    (l.foldl (fun st _ => innerBlock st) st).length = st.length := by
  induction l generalizing st with
  | nil => rfl
  | cons _ l ih => simp [List.foldl_cons, ih, innerBlock_length]

theorem leWords_length (bs : List (BitVec 8)) (n : Nat) : (leWords bs n).length = n := by
  simp [leWords]

theorem initState_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (initState key c nonce).length = 16 := by
  simp [initState, leWords_length, constants]

theorem serialize_length (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  induction st with
  | nil => rfl
  | cons w st ih =>
    simp only [serialize, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at *
    rw [ih]; simp only [List.length_cons]; omega

theorem chacha20Block_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (chacha20Block key c nonce).length = 64 := by
  simp [chacha20Block, serialize_length, foldl_innerBlock_length, initState_length]

/-! ## xorBytes -/

theorem xorBytes_length (xs ks : List (BitVec 8)) :
    (xorBytes xs ks).length = min xs.length ks.length := by
  simp [xorBytes]

theorem xorBytes_nil (ks : List (BitVec 8)) : xorBytes [] ks = [] := rfl

theorem xorBytes_chunk (y ks : List (BitVec 8)) (n m : Nat) :
    ((xorBytes y ks).drop n).take m = xorBytes ((y.drop n).take m) ((ks.drop n).take m) := by
  simp [xorBytes, List.drop_zipWith, List.take_zipWith]

/-! ## ChaCha20 encryption: block structure -/

theorem chacha20Encrypt_nil (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    chacha20Encrypt key c nonce [] = [] := by
  simp [chacha20Encrypt]

/-- One block off the front. -/
theorem chacha20Encrypt_cons_block (key : List (BitVec 8)) (c : BitVec 32)
    (nonce x : List (BitVec 8)) (hx : x ≠ []) :
    chacha20Encrypt key c nonce x =
      xorBytes (x.take 64) (chacha20Block key c nonce) ++
        chacha20Encrypt key (c + 1#32) nonce (x.drop 64) := by
  have hl : 0 < x.length := List.length_pos_iff.mpr hx
  unfold chacha20Encrypt
  have : (x.length + 63) / 64 = ((x.drop 64).length + 63) / 64 + 1 := by
    simp only [List.length_drop]; omega
  rw [this, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.mul_zero, List.drop_zero, BitVec.add_zero]
  congr 1
  refine congrArg (fun f => List.flatMap f _) (funext fun j => ?_)
  have h1 : 64 * Nat.succ j = 64 + 64 * j := by omega
  have h2 : c + BitVec.ofNat 32 (Nat.succ j) = c + 1#32 + BitVec.ofNat 32 j := by bv_omega
  rw [h1, h2, List.drop_drop]

theorem chacha20Encrypt_length (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8)) :
    (chacha20Encrypt key c nonce x).length = x.length := by
  suffices h : ∀ k (x : List (BitVec 8)) c, x.length ≤ 64 * k →
      (chacha20Encrypt key c nonce x).length = x.length from h x.length x c (by omega)
  intro k
  induction k with
  | zero =>
    intro x c h
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chacha20Encrypt_nil]
  | succ k ih =>
    intro x c h
    by_cases hx : x = []
    · subst hx; simp [chacha20Encrypt_nil]
    · rw [chacha20Encrypt_cons_block key c nonce x hx, List.length_append, xorBytes_length,
        chacha20Block_length, ih _ _ (by simp only [List.length_drop]; omega)]
      simp only [List.length_take, List.length_drop]; omega

/-- A message of at most one block. -/
theorem chacha20Encrypt_short (key : List (BitVec 8)) (c : BitVec 32) (nonce y : List (BitVec 8))
    (hy : y.length ≤ 64) :
    chacha20Encrypt key c nonce y = xorBytes y (chacha20Block key c nonce) := by
  by_cases h : y = []
  · subst h; simp [chacha20Encrypt_nil, xorBytes_nil]
  · rw [chacha20Encrypt_cons_block key c nonce y h, List.take_of_length_le hy,
      List.drop_eq_nil_of_le hy, chacha20Encrypt_nil, List.append_nil]

/-- Splitting the message at a block boundary. -/
theorem chacha20Encrypt_split (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8))
    (j : Nat) (hj : 64 * j ≤ x.length) :
    chacha20Encrypt key c nonce x =
      chacha20Encrypt key c nonce (x.take (64 * j)) ++
        chacha20Encrypt key (c + BitVec.ofNat 32 j) nonce (x.drop (64 * j)) := by
  induction j generalizing c x with
  | zero => simp [chacha20Encrypt_nil]
  | succ j ih =>
    have hx : x ≠ [] := by
      intro h; subst h; simp at hj
    have hx' : x.take (64 * (j + 1)) ≠ [] := by
      intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h
      · omega
      · exact hx h
    rw [chacha20Encrypt_cons_block key c nonce x hx,
      chacha20Encrypt_cons_block key c nonce _ hx', List.take_take,
      List.drop_take, ih (c + 1#32) (x.drop 64) (by simp only [List.length_drop]; omega),
      List.drop_drop]
    have h1 : min 64 (64 * (j + 1)) = 64 := by omega
    have h2 : 64 * (j + 1) - 64 = 64 * j := by omega
    have h3 : 64 + 64 * j = 64 * (j + 1) := by omega
    have h4 : c + 1#32 + BitVec.ofNat 32 j = c + BitVec.ofNat 32 (j + 1) := by bv_omega
    rw [h1, h2, h3, h4, List.append_assoc]

/-- Block `j` of the ciphertext. -/
theorem chacha20Encrypt_block (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8))
    (j : Nat) (hj : 64 * j ≤ x.length) :
    ((chacha20Encrypt key c nonce x).drop (64 * j)).take 64 =
      xorBytes ((x.drop (64 * j)).take 64) (chacha20Block key (c + BitVec.ofNat 32 j) nonce) := by
  rw [chacha20Encrypt_split key c nonce x j hj, List.drop_left' (by
    rw [chacha20Encrypt_length, List.length_take]; omega)]
  generalize x.drop (64 * j) = x'
  generalize c + BitVec.ofNat 32 j = c'
  by_cases h : 64 ≤ x'.length
  · rw [chacha20Encrypt_split key c' nonce x' 1 (by omega), List.take_left' (by
      rw [chacha20Encrypt_length, List.length_take]; omega)]
    exact chacha20Encrypt_short key c' nonce _ (by simp only [List.length_take]; omega)
  · rw [List.take_of_length_le (by rw [chacha20Encrypt_length]; omega),
      List.take_of_length_le (by omega)]
    exact chacha20Encrypt_short key c' nonce _ (by omega)

/-! ## pad16 and the AEAD message -/

/-! ## Little-endian values -/

theorem leBytesToNum_nil : leBytesToNum [] = 0 := rfl

theorem leBytesToNum_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNum (b :: bs) = b.toNat + 256 * leBytesToNum bs := rfl

theorem leBytesToNum_append (xs ys : List (BitVec 8)) :
    leBytesToNum (xs ++ ys) = leBytesToNum xs + 256 ^ xs.length * leBytesToNum ys := by
  induction xs with
  | nil => simp [leBytesToNum_nil]
  | cons x xs ih =>
    rw [List.cons_append, leBytesToNum_cons, leBytesToNum_cons, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (256 ^ xs.length) 256,
      Nat.mul_assoc]

theorem leBytesToNum_leBytes (a n : Nat) :
    leBytesToNum ((List.range n).map fun i => BitVec.ofNat 8 (a / 256 ^ i)) = a % 256 ^ n := by
  induction n with
  | zero => simp [leBytesToNum_nil, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.map_append, leBytesToNum_append, ih, List.length_map,
      List.length_range, Nat.pow_succ, Nat.mod_mul]
    simp [leBytesToNum_cons, leBytesToNum_nil, BitVec.toNat_ofNat]

/-! ## The Poly1305 loop -/

/-! ## The AEAD tag -/

/-! ## The order in which the seal kernel hashes `ct ++ ex` -/

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.FinOk
/-! # Finalize (`0xe80–0xf30`) and the epilogue of the seal kernel

From `FinInv`: the lengths block `v31` is hashed (`polyBlk` at `0xe80`), the accumulator reduced and
`s` added (the generated segment `FinC`, `0xefc–0xf34`, which also stores the tag at `x5`), then the
epilogue returns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem umovL_lane (v : BitVec 128) (j : Nat) :
    (umovL 64 j v).toNat = (v.toNat / 2 ^ (j * 64)) % 2 ^ 64 := by
  have e : ((1#128 <<< 64) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [umovL, getSimdLane, e, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [show (2 ^ 64 - 1) % 2 ^ 128 = 2 ^ 64 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  have : v.toNat / 2 ^ (j * 64) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  rw [Nat.mod_eq_of_lt this]

theorem umovL_val (v : BitVec 128) :
    (umovL 64 0 v).toNat + 2 ^ 64 * (umovL 64 1 v).toNat = v.toNat := by
  rw [umovL_lane, umovL_lane]
  have := v.isLt
  simp only [Nat.zero_mul, pow_zero, Nat.div_one, Nat.one_mul]
  omega

end AeadNoLeaksK9S
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5CChain
/-! Generated by `gen.py`: segment `I5C`, function offsets 0x3bc to 0x3c4 of
`chacha20_poly1305_seal` (text offsets 0x337c to 0x3384). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5C : Slice 13180 wI5C := by unfold Slice wI5C; decide +kernel
theorem dI5C : wI5C.map decode = iI5C.map some := by decide +kernel
theorem gI5C : ∀ i ∈ iI5C, Good i := by
  unfold iI5C
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5C (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iI5C s) → Q (runI iI5C s)) :
    chain Q iI5C s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iI5C (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5C
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachI5C {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 13180) (hal : s.spAligned = true)
    (h : (runI iI5C s).status = .Running →
      (runI iI5C s).pc = pl.base + BitVec.ofNat 64 13188 →
      (P pl ex).CodeLoaded (runI iI5C s).mem → (runI iI5C s).sp = s.sp →
      Mono s.mem (runI iI5C s).mem → Reach cpu (P pl ex) (runI iI5C s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5C dI5C gI5C (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5C s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5CRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5C`
(function offsets 0x3bc to 0x3c4 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5CSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5C T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5C) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5C s) sym := T.run_agree run_eq.1 s

theorem out_x3 (s : State) : (runI iI5C s).regs.regs 3#5 =
    (s.regs.regs 0#5) := by
  rw [(agree s).x, T.snap_x run_eq.2 3 (by decide)]
  show T.A.den s (.reg 0#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[3#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([3#5] : List (BitVec 5))) :
    (runI iI5C s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([3#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iI5C s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5C s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iI5C s).pstate =
    (AddWithCarry64 (s.regs.regs 2#5) (~~~((0x100#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.reg 2#5), (.not (.lit ((0x100#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5CSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5EChain
/-! Generated by `gen.py`: segment `I5E`, function offsets 0x428 to 0x434 of
`chacha20_poly1305_seal` (text offsets 0x33e8 to 0x33f4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5E : Slice 13288 wI5E := by unfold Slice wI5E; decide +kernel
theorem dI5E : wI5E.map decode = iI5E.map some := by decide +kernel
theorem gI5E : ∀ i ∈ iI5E, Good i := by
  unfold iI5E
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5E (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iI5E s) → Q (runI iI5E s)) :
    chain Q iI5E s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iI5E (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5E
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachI5E {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 13288) (hal : s.spAligned = true)
    (h : (runI iI5E s).status = .Running →
      (runI iI5E s).pc = pl.base + BitVec.ofNat 64 13300 →
      (P pl ex).CodeLoaded (runI iI5E s).mem → (runI iI5E s).sp = s.sp →
      Mono s.mem (runI iI5E s).mem → Reach cpu (P pl ex) (runI iI5E s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5E dI5E gI5E (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5E s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5ERegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5E`
(function offsets 0x428 to 0x434 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5ESeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5E T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5E) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5E s) sym := T.run_agree run_eq.1 s

theorem out_x2 (s : State) : (runI iI5E s).regs.regs 2#5 =
    ((s.regs.regs 2#5) - ((0x100#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 2 (by decide)]
  show T.A.den s (.sub (.reg 2#5) (.lit ((0x100#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x6 (s : State) : (runI iI5E s).regs.regs 6#5 =
    (((0x0004#16).zeroExtend 64) <<< 0) := by
  rw [(agree s).x, T.snap_x run_eq.2 6 (by decide)]
  show T.A.den s (.lit (((0x0004#16).zeroExtend 64) <<< 0)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x7 (s : State) : (runI iI5E s).regs.regs 7#5 =
    (((0x0006#16).zeroExtend 64) <<< 0) := by
  rw [(agree s).x, T.snap_x run_eq.2 7 (by decide)]
  show T.A.den s (.lit (((0x0006#16).zeroExtend 64) <<< 0)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[2#5, 6#5, 7#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([2#5, 6#5, 7#5] : List (BitVec 5))) :
    (runI iI5E s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([2#5, 6#5, 7#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iI5E s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5E s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5ESeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5FChain
/-! Generated by `gen.py`: segment `I5F`, function offsets 0x2d0 to 0x3b8 of
`chacha20_poly1305_seal` (text offsets 0x3290 to 0x3378). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5F : Slice 12944 wI5F := by unfold Slice wI5F; decide +kernel
theorem dI5F : wI5F.map decode = iI5F.map some := by decide +kernel
theorem gI5F : ∀ i ∈ iI5F, Good i := by
  unfold iI5F
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5F (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iI5F s) → Q (runI iI5F s)) :
    chain Q iI5F s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iI5F (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5F
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachI5F {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 12944) (hal : s.spAligned = true)
    (h : (runI iI5F s).status = .Running →
      (runI iI5F s).pc = pl.base + BitVec.ofNat 64 13176 →
      (P pl ex).CodeLoaded (runI iI5F s).mem → (runI iI5F s).sp = s.sp →
      Mono s.mem (runI iI5F s).mem → Reach cpu (P pl ex) (runI iI5F s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5F dI5F gI5F (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5F s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5FRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5F`
(function offsets 0x2d0 to 0x3b8 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5FSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5F T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5F) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5F s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iI5F s).vregs.regs 0#5 =
    (add4s (zip1d (zip1s (s.vregs.regs 0#5) (s.vregs.regs 1#5)) (zip1s (s.vregs.regs 2#5) (s.vregs.regs 3#5))) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 false (.v 0#5) (.v 1#5)) (.zip 32 false (.v 2#5) (.v 3#5))) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iI5F s).vregs.regs 1#5 =
    (add4s (zip2d (zip1s (s.vregs.regs 0#5) (s.vregs.regs 1#5)) (zip1s (s.vregs.regs 2#5) (s.vregs.regs 3#5))) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 false (.v 0#5) (.v 1#5)) (.zip 32 false (.v 2#5) (.v 3#5))) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v2 (s : State) : (runI iI5F s).vregs.regs 2#5 =
    (add4s (zip1d (zip2s (s.vregs.regs 0#5) (s.vregs.regs 1#5)) (zip2s (s.vregs.regs 2#5) (s.vregs.regs 3#5))) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 2 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 true (.v 0#5) (.v 1#5)) (.zip 32 true (.v 2#5) (.v 3#5))) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v3 (s : State) : (runI iI5F s).vregs.regs 3#5 =
    (add4s (zip2d (zip2s (s.vregs.regs 0#5) (s.vregs.regs 1#5)) (zip2s (s.vregs.regs 2#5) (s.vregs.regs 3#5))) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 3 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 true (.v 0#5) (.v 1#5)) (.zip 32 true (.v 2#5) (.v 3#5))) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iI5F s).vregs.regs 5#5 =
    (add4s (zip1d (zip1s (s.vregs.regs 5#5) (s.vregs.regs 6#5)) (zip1s (s.vregs.regs 7#5) (s.vregs.regs 8#5))) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 false (.v 5#5) (.v 6#5)) (.zip 32 false (.v 7#5) (.v 8#5))) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iI5F s).vregs.regs 6#5 =
    (add4s (zip2d (zip1s (s.vregs.regs 5#5) (s.vregs.regs 6#5)) (zip1s (s.vregs.regs 7#5) (s.vregs.regs 8#5))) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 false (.v 5#5) (.v 6#5)) (.zip 32 false (.v 7#5) (.v 8#5))) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iI5F s).vregs.regs 7#5 =
    (add4s (zip1d (zip2s (s.vregs.regs 5#5) (s.vregs.regs 6#5)) (zip2s (s.vregs.regs 7#5) (s.vregs.regs 8#5))) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 true (.v 5#5) (.v 6#5)) (.zip 32 true (.v 7#5) (.v 8#5))) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v8 (s : State) : (runI iI5F s).vregs.regs 8#5 =
    (add4s (zip2d (zip2s (s.vregs.regs 5#5) (s.vregs.regs 6#5)) (zip2s (s.vregs.regs 7#5) (s.vregs.regs 8#5))) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 8 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 true (.v 5#5) (.v 6#5)) (.zip 32 true (.v 7#5) (.v 8#5))) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iI5F s).vregs.regs 10#5 =
    (add4s (zip1d (zip1s (s.vregs.regs 10#5) (s.vregs.regs 11#5)) (zip1s (s.vregs.regs 12#5) (s.vregs.regs 13#5))) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 false (.v 10#5) (.v 11#5)) (.zip 32 false (.v 12#5) (.v 13#5))) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iI5F s).vregs.regs 11#5 =
    (add4s (zip2d (zip1s (s.vregs.regs 10#5) (s.vregs.regs 11#5)) (zip1s (s.vregs.regs 12#5) (s.vregs.regs 13#5))) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 false (.v 10#5) (.v 11#5)) (.zip 32 false (.v 12#5) (.v 13#5))) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iI5F s).vregs.regs 12#5 =
    (add4s (zip1d (zip2s (s.vregs.regs 10#5) (s.vregs.regs 11#5)) (zip2s (s.vregs.regs 12#5) (s.vregs.regs 13#5))) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 true (.v 10#5) (.v 11#5)) (.zip 32 true (.v 12#5) (.v 13#5))) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v13 (s : State) : (runI iI5F s).vregs.regs 13#5 =
    (add4s (zip2d (zip2s (s.vregs.regs 10#5) (s.vregs.regs 11#5)) (zip2s (s.vregs.regs 12#5) (s.vregs.regs 13#5))) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 13 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 true (.v 10#5) (.v 11#5)) (.zip 32 true (.v 12#5) (.v 13#5))) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iI5F s).vregs.regs 15#5 =
    (add4s (zip1d (zip1s (add4s (s.vregs.regs 15#5) (s.vregs.regs 25#5)) (s.vregs.regs 16#5)) (zip1s (s.vregs.regs 17#5) (s.vregs.regs 18#5))) (s.vregs.regs 30#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 false (.v 17#5) (.v 18#5))) (.v 30#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iI5F s).vregs.regs 16#5 =
    (add4s (zip2d (zip1s (add4s (s.vregs.regs 15#5) (s.vregs.regs 25#5)) (s.vregs.regs 16#5)) (zip1s (s.vregs.regs 17#5) (s.vregs.regs 18#5))) (s.vregs.regs 30#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 false (.v 17#5) (.v 18#5))) (.v 30#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iI5F s).vregs.regs 17#5 =
    (add4s (zip1d (zip2s (add4s (s.vregs.regs 15#5) (s.vregs.regs 25#5)) (s.vregs.regs 16#5)) (zip2s (s.vregs.regs 17#5) (s.vregs.regs 18#5))) (s.vregs.regs 30#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 true (.v 17#5) (.v 18#5))) (.v 30#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v18 (s : State) : (runI iI5F s).vregs.regs 18#5 =
    (add4s (zip2d (zip2s (add4s (s.vregs.regs 15#5) (s.vregs.regs 25#5)) (s.vregs.regs 16#5)) (zip2s (s.vregs.regs 17#5) (s.vregs.regs 18#5))) (s.vregs.regs 30#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 18 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 true (.v 17#5) (.v 18#5))) (.v 30#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v25 (s : State) : (runI iI5F s).vregs.regs 25#5 =
    (add4s (s.vregs.regs 25#5) (dup4s (((0x0004#16).zeroExtend 64) <<< 0))) := by
  rw [(agree s).v, T.snap_v run_eq.2 25 (by decide)]
  show T.E.den s (.add4s (.v 25#5) (.dup4s (.lit (((0x0004#16).zeroExtend 64) <<< 0)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v27 (s : State) : (runI iI5F s).vregs.regs 27#5 =
    (add4s (s.vregs.regs 9#5) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 27 (by decide)]
  show T.E.den s (.add4s (.v 9#5) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x16 (s : State) : (runI iI5F s).regs.regs 16#5 =
    (umovL 64 0 ((add4s (s.vregs.regs 4#5) (s.vregs.regs 24#5)) &&& (s.vregs.regs 27#5))) := by
  rw [(agree s).x, T.snap_x run_eq.2 16 (by decide)]
  show T.A.den s (.lane 64 0 (.and (.add4s (.v 4#5) (.v 24#5)) (.v 27#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x17 (s : State) : (runI iI5F s).regs.regs 17#5 =
    (umovL 64 1 ((add4s (s.vregs.regs 4#5) (s.vregs.regs 24#5)) &&& (s.vregs.regs 27#5))) := by
  rw [(agree s).x, T.snap_x run_eq.2 17 (by decide)]
  show T.A.den s (.lane 64 1 (.and (.add4s (.v 4#5) (.v 24#5)) (.v 27#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[11#5, 16#5, 17#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([11#5, 16#5, 17#5] : List (BitVec 5))) :
    (runI iI5F s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([11#5, 16#5, 17#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 15#5, 16#5, 17#5, 18#5, 20#5, 21#5, 22#5, 23#5, 25#5, 27#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 15#5, 16#5, 17#5, 18#5, 20#5, 21#5, 22#5, 23#5, 25#5, 27#5] : List (BitVec 5))) :
    (runI iI5F s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 15#5, 16#5, 17#5, 18#5, 20#5, 21#5, 22#5, 23#5, 25#5, 27#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5F s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5FSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M1Chain
/-! Generated by `gen.py`: segment `I5M1`, function offsets 0x54 to 0x58 of
`chacha20_poly1305_seal` (text offsets 0x3014 to 0x3018). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5M1 : Slice 12308 wI5M1 := by unfold Slice wI5M1; decide +kernel
theorem dI5M1 : wI5M1.map decode = iI5M1.map some := by decide +kernel
theorem gI5M1 : ∀ i ∈ iI5M1, Good i := by
  unfold iI5M1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5M1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iI5M1 s) → Q (runI iI5M1 s)) :
    chain Q iI5M1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iI5M1 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5M1
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachI5M1 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 12308) (hal : s.spAligned = true)
    (h : (runI iI5M1 s).status = .Running →
      (runI iI5M1 s).pc = pl.base + BitVec.ofNat 64 12312 →
      (P pl ex).CodeLoaded (runI iI5M1 s).mem → (runI iI5M1 s).sp = s.sp →
      Mono s.mem (runI iI5M1 s).mem → Reach cpu (P pl ex) (runI iI5M1 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5M1 dI5M1 gI5M1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5M1 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5M1`
(function offsets 0x54 to 0x58 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5M1Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5M1 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5M1) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5M1 s) sym := T.run_agree run_eq.1 s

theorem out_v4 (s : State) : (runI iI5M1 s).vregs.regs 4#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 4 (by decide)]
  show T.E.den s (.v 24#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iI5M1 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[4#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([4#5] : List (BitVec 5))) :
    (runI iI5M1 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([4#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5M1 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5M1Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M2Chain
/-! Generated by `gen.py`: segment `I5M2`, function offsets 0x5c to 0x60 of
`chacha20_poly1305_seal` (text offsets 0x301c to 0x3020). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5M2 : Slice 12316 wI5M2 := by unfold Slice wI5M2; decide +kernel
theorem dI5M2 : wI5M2.map decode = iI5M2.map some := by decide +kernel
theorem gI5M2 : ∀ i ∈ iI5M2, Good i := by
  unfold iI5M2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5M2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iI5M2 s) → Q (runI iI5M2 s)) :
    chain Q iI5M2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iI5M2 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5M2
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachI5M2 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 12316) (hal : s.spAligned = true)
    (h : (runI iI5M2 s).status = .Running →
      (runI iI5M2 s).pc = pl.base + BitVec.ofNat 64 12320 →
      (P pl ex).CodeLoaded (runI iI5M2 s).mem → (runI iI5M2 s).sp = s.sp →
      Mono s.mem (runI iI5M2 s).mem → Reach cpu (P pl ex) (runI iI5M2 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5M2 dI5M2 gI5M2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5M2 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5M2`
(function offsets 0x5c to 0x60 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5M2Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5M2 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5M2) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5M2 s) sym := T.run_agree run_eq.1 s

theorem out_v9 (s : State) : (runI iI5M2 s).vregs.regs 9#5 =
    (s.vregs.regs 28#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.v 28#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iI5M2 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[9#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([9#5] : List (BitVec 5))) :
    (runI iI5M2 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([9#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5M2 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5M2Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M3Chain
/-! Generated by `gen.py`: segment `I5M3`, function offsets 0x64 to 0x68 of
`chacha20_poly1305_seal` (text offsets 0x3024 to 0x3028). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5M3 : Slice 12324 wI5M3 := by unfold Slice wI5M3; decide +kernel
theorem dI5M3 : wI5M3.map decode = iI5M3.map some := by decide +kernel
theorem gI5M3 : ∀ i ∈ iI5M3, Good i := by
  unfold iI5M3
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5M3 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iI5M3 s) → Q (runI iI5M3 s)) :
    chain Q iI5M3 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iI5M3 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5M3
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachI5M3 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 12324) (hal : s.spAligned = true)
    (h : (runI iI5M3 s).status = .Running →
      (runI iI5M3 s).pc = pl.base + BitVec.ofNat 64 12328 →
      (P pl ex).CodeLoaded (runI iI5M3 s).mem → (runI iI5M3 s).sp = s.sp →
      Mono s.mem (runI iI5M3 s).mem → Reach cpu (P pl ex) (runI iI5M3 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5M3 dI5M3 gI5M3 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5M3 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5M3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5M3`
(function offsets 0x64 to 0x68 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5M3Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5M3 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5M3) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5M3 s) sym := T.run_agree run_eq.1 s

theorem out_v14 (s : State) : (runI iI5M3 s).vregs.regs 14#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.v 29#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iI5M3 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[14#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([14#5] : List (BitVec 5))) :
    (runI iI5M3 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([14#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5M3 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5M3Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5StChain
/-! Generated by `gen.py`: segment `I5St`, function offsets 0x6c to 0x80 of
`chacha20_poly1305_seal` (text offsets 0x302c to 0x3040). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5St : Slice 12332 wI5St := by unfold Slice wI5St; decide +kernel
theorem dI5St : wI5St.map decode = iI5St.map some := by decide +kernel
theorem gI5St : ∀ i ∈ iI5St, Good i := by
  unfold iI5St
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5St (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iI5St s) → Q (runI iI5St s)) :
    chain Q iI5St s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iI5St (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5St
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachI5St {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 12332) (hal : s.spAligned = true)
    (h : (runI iI5St s).status = .Running →
      (runI iI5St s).pc = pl.base + BitVec.ofNat 64 12352 →
      (P pl ex).CodeLoaded (runI iI5St s).mem → (runI iI5St s).sp = s.sp →
      Mono s.mem (runI iI5St s).mem → Reach cpu (P pl ex) (runI iI5St s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5St dI5St gI5St (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5St s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5StRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5St`
(function offsets 0x6c to 0x80 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5StSeg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5St T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5St) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5St s) sym := T.run_agree run_eq.1 s

theorem out_v15 (s : State) : (runI iI5St s).vregs.regs 15#5 =
    (add4s (s.vregs.regs 15#5) (s.vregs.regs 25#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.add4s (.v 15#5) (.v 25#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iI5St s).vregs.regs 19#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.v 30#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x5 (s : State) : (runI iI5St s).regs.regs 5#5 =
    ((s.regs.regs 5#5) - ((0x020#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 5 (by decide)]
  show T.A.den s (.sub (.reg 5#5) (.lit ((0x020#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x6 (s : State) : (runI iI5St s).regs.regs 6#5 =
    (((0x000a#16).zeroExtend 64) <<< 0) := by
  rw [(agree s).x, T.snap_x run_eq.2 6 (by decide)]
  show T.A.den s (.lit (((0x000a#16).zeroExtend 64) <<< 0)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[5#5, 6#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([5#5, 6#5] : List (BitVec 5))) :
    (runI iI5St s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([5#5, 6#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[15#5, 19#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([15#5, 19#5] : List (BitVec 5))) :
    (runI iI5St s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([15#5, 19#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5St s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5StSeg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W0Chain
/-! Generated by `gen.py`: segment `I5W0`, function offsets 0x3c8 to 0x3e0 of
`chacha20_poly1305_seal` (text offsets 0x3388 to 0x33a0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5W0 : Slice 13192 wI5W0 := by unfold Slice wI5W0; decide +kernel
theorem dI5W0 : wI5W0.map decode = iI5W0.map some := by decide +kernel
theorem gI5W0 : ∀ i ∈ iI5W0, Good i := by
  unfold iI5W0
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5W0 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iI5W0 s) → d 0#5 = 64 → d 1#5 = 64 → Q (runI iI5W0 s)) :
    chain Q iI5W0 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iI5W0 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 1#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5W0
      exact
      (Sim.cons (one_ld1n_post 0x0#2 4 0x14#5 0x01#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_st1n_post 0x0#2 4 0x14#5 0x00#5 (by decide) (by decide)) <|
      Sim.nil _ _))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachI5W0 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 13192) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iI5W0 s).status = .Running →
      (runI iI5W0 s).pc = pl.base + BitVec.ofNat 64 13216 →
      (P pl ex).CodeLoaded (runI iI5W0 s).mem → (runI iI5W0 s).sp = s.sp →
      Mono s.mem (runI iI5W0 s).mem → Reach cpu (P pl ex) (runI iI5W0 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5W0 dI5W0 gI5W0 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5W0 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W0Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5W0`
(function offsets 0x3c8 to 0x3e0 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5W0Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5W0 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5W0) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5W0 s) sym := T.run_agree run_eq.1 s

theorem out_x0 (s : State) : (runI iI5W0 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iI5W0 s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5] : List (BitVec 5))) :
    (runI iI5W0 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5, 21#5, 22#5, 23#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5))) :
    (runI iI5W0 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5W0 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 0#5))) ((s.regs.regs 0#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 16#64)) ^^^ (s.vregs.regs 5#5))) ((s.regs.regs 0#5) + 32#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 32#64)) ^^^ (s.vregs.regs 10#5))) ((s.regs.regs 0#5) + 48#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 48#64)) ^^^ (s.vregs.regs 15#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 5#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 10#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 15#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5W0Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W1Chain
/-! Generated by `gen.py`: segment `I5W1`, function offsets 0x3e0 to 0x3f8 of
`chacha20_poly1305_seal` (text offsets 0x33a0 to 0x33b8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5W1 : Slice 13216 wI5W1 := by unfold Slice wI5W1; decide +kernel
theorem dI5W1 : wI5W1.map decode = iI5W1.map some := by decide +kernel
theorem gI5W1 : ∀ i ∈ iI5W1, Good i := by
  unfold iI5W1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5W1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iI5W1 s) → d 0#5 = 64 → d 1#5 = 64 → Q (runI iI5W1 s)) :
    chain Q iI5W1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iI5W1 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 1#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5W1
      exact
      (Sim.cons (one_ld1n_post 0x0#2 4 0x14#5 0x01#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_st1n_post 0x0#2 4 0x14#5 0x00#5 (by decide) (by decide)) <|
      Sim.nil _ _))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachI5W1 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 13216) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iI5W1 s).status = .Running →
      (runI iI5W1 s).pc = pl.base + BitVec.ofNat 64 13240 →
      (P pl ex).CodeLoaded (runI iI5W1 s).mem → (runI iI5W1 s).sp = s.sp →
      Mono s.mem (runI iI5W1 s).mem → Reach cpu (P pl ex) (runI iI5W1 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5W1 dI5W1 gI5W1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5W1 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5W1`
(function offsets 0x3e0 to 0x3f8 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5W1Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5W1 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5W1) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5W1 s) sym := T.run_agree run_eq.1 s

theorem out_x0 (s : State) : (runI iI5W1 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iI5W1 s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5] : List (BitVec 5))) :
    (runI iI5W1 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5, 21#5, 22#5, 23#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5))) :
    (runI iI5W1 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5W1 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 1#5))) ((s.regs.regs 0#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 16#64)) ^^^ (s.vregs.regs 6#5))) ((s.regs.regs 0#5) + 32#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 32#64)) ^^^ (s.vregs.regs 11#5))) ((s.regs.regs 0#5) + 48#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 48#64)) ^^^ (s.vregs.regs 16#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 1#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 6#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 11#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 16#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5W1Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W2Chain
/-! Generated by `gen.py`: segment `I5W2`, function offsets 0x3f8 to 0x410 of
`chacha20_poly1305_seal` (text offsets 0x33b8 to 0x33d0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5W2 : Slice 13240 wI5W2 := by unfold Slice wI5W2; decide +kernel
theorem dI5W2 : wI5W2.map decode = iI5W2.map some := by decide +kernel
theorem gI5W2 : ∀ i ∈ iI5W2, Good i := by
  unfold iI5W2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5W2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iI5W2 s) → d 0#5 = 64 → d 1#5 = 64 → Q (runI iI5W2 s)) :
    chain Q iI5W2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iI5W2 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 1#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5W2
      exact
      (Sim.cons (one_ld1n_post 0x0#2 4 0x14#5 0x01#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_st1n_post 0x0#2 4 0x14#5 0x00#5 (by decide) (by decide)) <|
      Sim.nil _ _))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachI5W2 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 13240) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iI5W2 s).status = .Running →
      (runI iI5W2 s).pc = pl.base + BitVec.ofNat 64 13264 →
      (P pl ex).CodeLoaded (runI iI5W2 s).mem → (runI iI5W2 s).sp = s.sp →
      Mono s.mem (runI iI5W2 s).mem → Reach cpu (P pl ex) (runI iI5W2 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5W2 dI5W2 gI5W2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5W2 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5W2`
(function offsets 0x3f8 to 0x410 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5W2Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5W2 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5W2) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5W2 s) sym := T.run_agree run_eq.1 s

theorem out_x0 (s : State) : (runI iI5W2 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iI5W2 s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5] : List (BitVec 5))) :
    (runI iI5W2 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5, 21#5, 22#5, 23#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5))) :
    (runI iI5W2 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5W2 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 2#5))) ((s.regs.regs 0#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 16#64)) ^^^ (s.vregs.regs 7#5))) ((s.regs.regs 0#5) + 32#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 32#64)) ^^^ (s.vregs.regs 12#5))) ((s.regs.regs 0#5) + 48#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 48#64)) ^^^ (s.vregs.regs 17#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 2#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 7#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 12#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 17#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5W2Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W3Chain
/-! Generated by `gen.py`: segment `I5W3`, function offsets 0x410 to 0x428 of
`chacha20_poly1305_seal` (text offsets 0x33d0 to 0x33e8). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern
open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sI5W3 : Slice 13264 wI5W3 := by unfold Slice wI5W3; decide +kernel
theorem dI5W3 : wI5W3.map decode = iI5W3.map some := by decide +kernel
theorem gI5W3 : ∀ i ∈ iI5W3, Good i := by
  unfold iI5W3
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainI5W3 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iI5W3 s) → d 0#5 = 64 → d 1#5 = 64 → Q (runI iI5W3 s)) :
    chain Q iI5W3 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iI5W3 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 1#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iI5W3
      exact
      (Sim.cons (one_ld1n_post 0x0#2 4 0x14#5 0x01#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_st1n_post 0x0#2 4 0x14#5 0x00#5 (by decide) (by decide)) <|
      Sim.nil _ _))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachI5W3 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 13264) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iI5W3 s).status = .Running →
      (runI iI5W3 s).pc = pl.base + BitVec.ofNat 64 13288 →
      (P pl ex).CodeLoaded (runI iI5W3 s).mem → (runI iI5W3 s).sp = s.sp →
      Mono s.mem (runI iI5W3 s).mem → Reach cpu (P pl ex) (runI iI5W3 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sI5W3 dI5W3 gI5W3 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainI5W3 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK9Kern
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Gen.I5W3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `I5W3`
(function offsets 0x410 to 0x428 of `chacha20_poly1305_seal`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK9Kern.I5W3Seg
open Arm64 Arm64.Obj AeadNoLeaksK9Fw AeadNoLeaksK9Kern

theorem run_eq : T.run iI5W3 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iI5W3) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iI5W3 s) sym := T.run_agree run_eq.1 s

theorem out_x0 (s : State) : (runI iI5W3 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iI5W3 s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5] : List (BitVec 5))) :
    (runI iI5W3 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5, 21#5, 22#5, 23#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5))) :
    (runI iI5W3 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iI5W3 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 3#5))) ((s.regs.regs 0#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 16#64)) ^^^ (s.vregs.regs 8#5))) ((s.regs.regs 0#5) + 32#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 32#64)) ^^^ (s.vregs.regs 13#5))) ((s.regs.regs 0#5) + 48#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 48#64)) ^^^ (s.vregs.regs 18#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 3#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 8#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 13#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 18#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK9Kern.I5W3Seg
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.TailLib
/-! # Shared pieces of the 64-byte and 16-byte tail loops of the seal kernel

Facts from `Hyp` (placement, CPU bits, `KernelPre`, the buffers' layout, `sp` alignment), memory
permissions in the form the generated segments take (`Rd`, `Wr`), the values of loaded blocks
(`vbytes`, `umovL`), the ciphertext 16 bytes at a time, one Poly1305 block on the registers, and
the fetch of `poly_mul` at a text offset. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.TB

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## From `Hyp` -/

section hyp
variable {c : Ctx}

theorem hP (hc : Hyp c) : bsslAeadLib.Placeable c.env.pl := placeable hc.entry.1

theorem hcpu (hc : Hyp c) : CpuHas kbits c.cpu := by
  intro b hb
  simp only [kbits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact (cpuOk hc.entry.1).1
  · exact (cpuOk hc.entry.1).2

theorem pre (hc : Hyp c) : KernelPre c.g c.s0 ∧ c.g.io.Ok := by
  have h := W.unwithin hc.within
  simp only [kernelSealSpec] at h
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  unfold IoBuf.pre at h2
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h2
  exact h2.1

theorem n_le_o (hc : Hyp c) : c.n ≤ c.g.io.o.length := (pre hc).1.2.2.2.1

theorem n_lt (hc : Hyp c) : c.n < 2 ^ 38 := by
  have := (pre hc).1.2.2.2.2.2.2.1
  unfold Ctx.n; omega

theorem ct_length (c : Ctx) : c.ct.length = c.n := by
  unfold Ctx.ct Ctx.n; exact chacha20Encrypt_length _ _ _ _

theorem al (hc : Hyp c) {s : State} (h : s.sp = c.sp1) : s.spAligned = true := by
  have h0 : (c.s0.sp &&& 0b1111#64) = 0#64 := hc.entry.2.2.2.2.1
  unfold State.spAligned
  rw [h]
  unfold Ctx.sp1
  have e : ∀ x : BitVec 64, (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    intro x
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h1 : c.s0.sp.toNat % 16 = 0 := by
    have := congrArg BitVec.toNat h0; rw [e] at this; simpa using this
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

end hyp

/-! ## Permissions -/

theorem rd_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (off n : Nat)
    (hn : off + n ≤ bs.length) : Rd m (a + BitVec.ofNat 64 off) n := by
  intro k len hk
  rw [add_add_ofNat]
  exact canRead_slice h _ _ (by omega)

theorem wr_of {m : Memory} {b : BitVec 64} {n : Nat}
    (h : ∀ i < n, ((fun p : Option Perm => p.w && !p.x) (m.perm (b + BitVec.ofNat 64 i))) = true) :
    Wr m b n := by
  intro k len hk
  refine (Frozen.allPerm_iff m _ _ len).2 fun i hi => ?_
  rw [add_add_ofNat]
  exact h (k + i) (by omega)

/-- Four 16-byte writable chunks make 64 writable bytes. -/
theorem wr64 {m : Memory} {b : BitVec 64} (h : ∀ j < 4, m.canWrite (b + BitVec.ofNat 64 (16 * j)) 16 = true) :
    Wr m b 64 := by
  refine wr_of fun i hi => ?_
  have := (Frozen.allPerm_iff m _ _ 16).1 (h (i / 16) (by omega)) (i % 16) (Nat.mod_lt _ (by omega))
  rwa [add_add_ofNat, show 16 * (i / 16) + i % 16 = i by omega] at this

/-! ## Values -/

theorem vbytes_read128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    vbytes (m.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  apply List.ext_getElem
  · simp [vbytes_length]; omega
  · intro j h1 h2
    simp only [vbytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [read128_of h off hn j (by simpa [vbytes_length] using h1)]

theorem extract8_eq (w : BitVec 128) (i : Nat) :
    w.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

theorem leBytesToNum_vbytes (w : BitVec 128) : leBytesToNum (vbytes w) = w.toNat := by
  have e : vbytes w = (List.range 16).map fun i => BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
    simp only [vbytes, extract8_eq]
  rw [e, leBytesToNum_leBytes]
  exact Nat.mod_eq_of_lt (by have := w.isLt; simpa using this)

/-! ## The ciphertext 16 bytes at a time -/

theorem take16_of_take64 (l : List (BitVec 8)) (a b : Nat) (hb : b + 16 ≤ 64) :
    (((l.drop a).take 64).drop b).take 16 = (l.drop (a + b)).take 16 := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem kb_succ (c : Ctx) (j : Nat) :
    chacha20Block c.g.key (1#32 + BitVec.ofNat 32 j) c.g.nonce = c.kb (1 + j) := by
  unfold Ctx.kb
  congr 1
  rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]

/-- Bytes `[k, k + 16)` of the ciphertext: the input's, xored with bytes `k % 64 …` of block `1 + k / 64`. -/
theorem ct_chunk (c : Ctx) (k : Nat) (hk16 : k % 16 = 0) (hk : k + 16 ≤ c.n) :
    (c.ct.drop k).take 16 =
      xorBytes ((c.g.io.x.drop k).take 16) (((c.kb (1 + k / 64)).drop (k % 64)).take 16) := by
  have hb : k % 64 + 16 ≤ 64 := by omega
  have hk' : k = 64 * (k / 64) + k % 64 := by omega
  have h1 := AeadNoLeaksK9S.chacha20Encrypt_block c.g.key 1#32 c.g.nonce c.g.io.x (k / 64)
    (by unfold Ctx.n at hk; omega)
  rw [kb_succ] at h1
  have e1 : (c.ct.drop k).take 16 = (((c.ct.drop (64 * (k / 64))).take 64).drop (k % 64)).take 16 := by
    rw [take16_of_take64 _ _ _ hb, ← hk']
  have e2 : (c.g.io.x.drop k).take 16 =
      (((c.g.io.x.drop (64 * (k / 64))).take 64).drop (k % 64)).take 16 := by
    rw [take16_of_take64 _ _ _ hb, ← hk']
  rw [e1, e2]
  unfold Ctx.ct
  rw [h1, AeadNoLeaksK9S.xorBytes_chunk]

/-! ## One Poly1305 block on the registers -/

/-! ## `poly_mul` fetched at a text offset -/

/-! ## Memory at the labels -/

section memk
variable {c : Ctx}

theorem dataBytes_length (hc : Hyp c) : c.dataBytes.length = 64 := by
  have h := (pre hc).1
  unfold Ctx.dataBytes
  simp only [List.length_append, h.2.1, h.2.2.1, zeros, List.length_replicate, leN, List.length_map,
    List.length_range]

/-- The input from byte `k` on. -/
theorem inp_readable (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) :
    Readable m (c.g.io.inp + BitVec.ofNat 64 k) (c.g.io.x.drop k) :=
  ioMid_readable (pre hc).2 (by rw [ct_length]; exact hk) hm

theorem rd_inp (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) (len : Nat)
    (hl : k + len ≤ c.n) : Rd m (c.g.io.inp + BitVec.ofNat 64 k) len := by
  have := rd_of (inp_readable hc hk hm) 0 len (by simp; unfold Ctx.n at hl; omega)
  simpa using this

theorem read_inp (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) (off : Nat)
    (hl : k + off + 16 ≤ c.n) :
    vbytes (m.read128 (c.g.io.inp + BitVec.ofNat 64 k + BitVec.ofNat 64 off)) =
      (c.g.io.x.drop (k + off)).take 16 := by
  rw [vbytes_read128 (inp_readable hc hk hm) off (by simp; unfold Ctx.n at hl; omega), List.drop_drop]

/-- Storing the 16 ciphertext bytes `[k, k + 16)`. -/
theorem store16 (hc : Hyp c) {m : Memory} {k : Nat} (hk : k + 16 ≤ c.n) (hm : m ⊨ c.memK k)
    (w : BitVec 128) (hw : vbytes w = (c.ct.drop k).take 16) :
    m.canWrite (c.g.io.out + BitVec.ofNat 64 k) 16 = true ∧
      (m.write128 (c.g.io.out + BitVec.ofNat 64 k) w ⊨ c.memK (k + 16)) :=
  ioMid_write128 (by rw [ct_length]; exact hk) (by have := n_le_o hc; omega) hm w hw

end memk

/-! ## Chained Poly1305 blocks and `poly_mul` as a step -/

/-! ## 64 bytes at a time -/

theorem ioMid_canWrite {b : IoBuf} {y : List (BitVec 8)} {j : Nat} {m : Memory} {F : SepProp}
    (hj : j ≤ y.length) (hjo : j ≤ b.o.length) (hs : m ⊨ ioMid b y j ∗ F) (off : Nat)
    (h : off + 16 ≤ b.o.length) : m.canWrite (b.out + BitVec.ofNat 64 off) 16 = true := by
  have hl := ioMid_len b y j hj hjo
  unfold ioMid at hs
  cases hm : b.mode with
  | overlap => rw [hm] at hs; exact (sat_pure_sep.mp hs).1.elim
  | inPlace =>
    rw [hm] at hs
    exact (sat_write128 hs off (by rw [hl]; exact h) 0).1
  | separate ro =>
    rw [hm] at hs
    exact (sat_write128 (Satisfies.of_eq hs (by ac_rfl) :
      m ⊨ (b.out ↦ₛ (y.take j ++ b.o.drop j)) ∗ (bytesIn ro b.inp b.x ∗ F)) off
        (by rw [hl]; exact h) 0).1

theorem wr_out64 {c : Ctx} (hc : Hyp c) {m : Memory} {k : Nat} (hk : k + 64 ≤ c.n) (hm : m ⊨ c.memK k) :
    Wr m (c.g.io.out + BitVec.ofNat 64 k) 64 := by
  have hno := n_le_o hc
  refine wr64 fun j hj => ?_
  rw [add_add_ofNat]
  exact ioMid_canWrite (by rw [ct_length]; omega) (by omega) hm _ (by omega)

/-- `Poly` carries over when `x8–x10`, `x16`, `x17` and `v27` are kept. -/
theorem poly_keep {c : Ctx} {msg : List (BitVec 8)} {s s' : State} (h : Poly c msg s)
    (e8 : s'.regs.regs 8#5 = s.regs.regs 8#5) (e9 : s'.regs.regs 9#5 = s.regs.regs 9#5)
    (e10 : s'.regs.regs 10#5 = s.regs.regs 10#5) (e16 : s'.regs.regs 16#5 = s.regs.regs 16#5)
    (e17 : s'.regs.regs 17#5 = s.regs.regs 17#5) (e27 : s'.vregs.regs 27#5 = s.vregs.regs 27#5) :
    Poly c msg s' := by
  refine ⟨?_, by rw [e16]; exact h.k16, by rw [e17]; exact h.k17, by rw [e27]; exact h.v27,
    by rw [e10]; exact h.a10, ?_⟩
  · unfold keyR; rw [e16, e17]; exact h.key
  · unfold accR; rw [e8, e9, e10]; exact h.acc

end AeadNoLeaksK9S.TB
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainMath
/-! # Seal main loop: the ChaCha20 states of the five blocks, row vectors, keystream slots

`stB c b`: the initial state of block `b`. The constant rows `sigmaV`, `keyV1`, `keyV2`, `ctrV` as
four lanes; a slot whose rows are `v4` of the words of `rounds 10 st + st` holds block `b`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.ML

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem stB_eq (c : Ctx) (b : Nat) :
    stB c b = [C0, C1, C2, C3, kw c 0, kw c 1, kw c 2, kw c 3, kw c 4, kw c 5, kw c 6, kw c 7,
      BitVec.ofNat 32 b, nw c 0, nw c 1, nw c 2] := by
  simp [stB, initState, constants, leWords, List.range, List.range.loop, kw, nw, C0, C1, C2, C3]

theorem stB_length (c : Ctx) (b : Nat) : (stB c b).length = 16 := by rw [stB_eq]; rfl

/-! ## Rows as four lanes -/

theorem byte_app4 (b0 b1 b2 b3 : BitVec 8) :
    (b3.append (b2.append (b1.append b0))).extractLsb' 0 8 = b0 ∧
    (b3.append (b2.append (b1.append b0))).extractLsb' 8 8 = b1 ∧
    (b3.append (b2.append (b1.append b0))).extractLsb' 16 8 = b2 ∧
    (b3.append (b2.append (b1.append b0))).extractLsb' 24 8 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.append_eq, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and] <;>
    interval_cases i <;> simp

theorem ser16 (bs : List (BitVec 8)) (h : bs.length = 16) :
    serialize [leWord bs 0, leWord bs 1, leWord bs 2, leWord bs 3] = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    have e0 : serialize ([] : List (BitVec 32)) = [] := rfl
    simp only [serialize_cons, leWord, e0, List.append_nil,
      List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.reduceMul, Nat.reduceAdd,
      (byte_app4 _ _ _ _).1, (byte_app4 _ _ _ _).2.1, (byte_app4 _ _ _ _).2.2.1, (byte_app4 _ _ _ _).2.2.2,
      List.cons_append, List.nil_append]

theorem ofLe_v4 (bs : List (BitVec 8)) (h : bs.length = 16) :
    ofLe bs = v4 (leWord bs 0) (leWord bs 1) (leWord bs 2) (leWord bs 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [← TB.leBytesToNum_vbytes (v4 _ _ _ _), vbytes_v4, ser16 bs h]
  unfold ofLe
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := AeadNoLeaksK9Kern.leBytesToNum_lt bs
  rw [h] at this
  simpa using this

theorem sigmaV_eq : sigmaV = v4 C0 C1 C2 C3 := by decide

theorem getElem!_take' (l : List (BitVec 8)) (n i : Nat) (h : i < n) : (l.take n)[i]! = l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, h, if_true]

theorem getElem!_drop' (l : List (BitVec 8)) (n i : Nat) : (l.drop n)[i]! = l[n + i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

theorem leWord_take (l : List (BitVec 8)) (n i : Nat) (h : 4 * i + 4 ≤ n) :
    leWord (l.take n) i = leWord l i := by
  unfold leWord
  rw [getElem!_take' _ _ _ (by omega), getElem!_take' _ _ _ (by omega), getElem!_take' _ _ _ (by omega),
    getElem!_take' _ _ _ (by omega)]

theorem leWord_drop (l : List (BitVec 8)) (m i : Nat) :
    leWord (l.drop (4 * m)) i = leWord l (m + i) := by
  unfold leWord
  rw [getElem!_drop', getElem!_drop', getElem!_drop', getElem!_drop']
  simp only [show 4 * m + (4 * i + 3) = 4 * (m + i) + 3 by omega, show 4 * m + (4 * i + 2) = 4 * (m + i) + 2 by omega,
    show 4 * m + (4 * i + 1) = 4 * (m + i) + 1 by omega, show 4 * m + 4 * i = 4 * (m + i) by omega]

theorem keyV1_eq (c : Ctx) (hk : c.g.key.length = 32) : keyV1 c = v4 (kw c 0) (kw c 1) (kw c 2) (kw c 3) := by
  unfold keyV1
  rw [ofLe_v4 _ (by simp [hk]), leWord_take _ _ _ (by omega), leWord_take _ _ _ (by omega),
    leWord_take _ _ _ (by omega), leWord_take _ _ _ (by omega)]; rfl

theorem keyV2_eq (c : Ctx) (hk : c.g.key.length = 32) : keyV2 c = v4 (kw c 4) (kw c 5) (kw c 6) (kw c 7) := by
  unfold keyV2
  rw [ofLe_v4 _ (by simp [hk]), show (16 : Nat) = 4 * 4 from rfl, leWord_drop, leWord_drop, leWord_drop,
    leWord_drop]; rfl

theorem leWord_zeros_nonce (c : Ctx) (i : Nat) :
    leWord (zeros 4 ++ c.g.nonce) (1 + i) = nw c i := by
  rw [show nw c i = leWord ((zeros 4 ++ c.g.nonce).drop (4 * 1)) i by unfold nw; simp [zeros],
    leWord_drop]

theorem leWord_zeros0 (l : List (BitVec 8)) : leWord (zeros 4 ++ l) 0 = 0#32 := by
  simp [leWord, zeros]

theorem ctrV_eq (c : Ctx) (hn : c.g.nonce.length = 12) : ctrV c = v4 0#32 (nw c 0) (nw c 1) (nw c 2) := by
  unfold ctrV
  rw [ofLe_v4 _ (by simp [hn, zeros]), leWord_zeros0, show (1 : Nat) = 1 + 0 from rfl, leWord_zeros_nonce,
    show (2 : Nat) = 1 + 1 from rfl, leWord_zeros_nonce, show (3 : Nat) = 1 + 2 from rfl, leWord_zeros_nonce]

/-! ## Slots -/

theorem serialize_drop (l : List (BitVec 32)) (m : Nat) : (serialize l).drop (4 * m) = serialize (l.drop m) := by
  induction l generalizing m with
  | nil => simp [serialize]
  | cons w l ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [serialize_cons, List.drop_succ_cons, show 4 * (m + 1) = 4 + 4 * m by omega, ← List.drop_drop,
        List.drop_left' (by simp), ih]

theorem serialize_take (l : List (BitVec 32)) (m : Nat) : (serialize l).take (4 * m) = serialize (l.take m) := by
  induction l generalizing m with
  | nil => simp [serialize]
  | cons w l ih =>
    cases m with
    | zero => simp [serialize]
    | succ m =>
      rw [serialize_cons, List.take_succ_cons, serialize_cons, show 4 * (m + 1) = 4 + 4 * m by omega,
        List.take_append, List.take_of_length_le (by simp)]
      simp only [List.length_cons, List.length_nil, show 4 + 4 * m - (0 + 1 + 1 + 1 + 1) = 4 * m by omega, ih]

theorem ser_chunk (l : List (BitVec 32)) (h : l.length = 16) (r : Nat) (hr : r < 4) :
    ((serialize l).drop (16 * r)).take 16 = serialize [l[4 * r]!, l[4 * r + 1]!, l[4 * r + 2]!, l[4 * r + 3]!] := by
  rw [show 16 * r = 4 * (4 * r) by omega, show (16 : Nat) = 4 * 4 from rfl, serialize_drop, serialize_take,
    list16_eta l h]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem getElem!_zipWith16 (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : List (BitVec 32)) (ha : a.length = 16)
    (hb : b.length = 16) (i : Nat) (hi : i < 16) : (List.zipWith f a b)[i]! = f a[i]! b[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (show i < a.length by omega), List.getElem?_eq_getElem (show i < b.length by omega)]
  rfl

/-- A slot whose rows are the words of `rounds 10 st + st` holds block `b`. -/
theorem slot_of_rows (c : Ctx) (s : State) (j b : Nat)
    (h : ∀ r, r < 4 → s.vregs.regs (BitVec.ofNat 5 (5 * r + j)) =
      v4 ((rounds 10 (stB c b))[4 * r]! + (stB c b)[4 * r]!)
        ((rounds 10 (stB c b))[4 * r + 1]! + (stB c b)[4 * r + 1]!)
        ((rounds 10 (stB c b))[4 * r + 2]! + (stB c b)[4 * r + 2]!)
        ((rounds 10 (stB c b))[4 * r + 3]! + (stB c b)[4 * r + 3]!)) :
    SlotOk c s j b := by
  intro r hr
  have l1 : (rounds 10 (stB c b)).length = 16 := by rw [rounds_length, stB_length]
  have l2 := stB_length c b
  rw [h r hr, vbytes_v4, Ctx.kb, chacha20Block_eq, ← stB,
    ser_chunk _ (by rw [List.length_zipWith, l1, l2]; rfl) r hr,
    getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), getElem!_zipWith16 _ _ _ l1 l2 _ (by omega),
    getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), getElem!_zipWith16 _ _ _ l1 l2 _ (by omega)]

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainWrite
/-! # Seal main loop: one 64-byte write (`ld1 {v20-v23}, [x1], #64`; xor with slot `j`;
`st1 {v20-v23}, [x0], #64`)

`WInv c k j r s`: before the `j`-th write of the pass at `k` (reference state `r` after `b.le`):
`x0, x1` at byte `k + 64 j`, the ciphertext written up to there, the other registers as in `r`,
`v0–v19` as in `r`. `wstep` takes one write segment (given by its generated equations) to `j + 1`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Row `i` of a slot holding block `1 + q / 64`, xored with input bytes `[q + 16 i, q + 16 i + 16)`. -/
theorem chunkJ {c : Ctx} (hc : Hyp c) {m : Memory} {q : Nat} (V : Nat → BitVec 128) (hq64 : q % 64 = 0)
    (hq : q + 64 ≤ c.n) (hm : m ⊨ c.memK q)
    (hV : ∀ i, i < 4 → vbytes (V i) = ((c.kb (1 + q / 64)).drop (16 * i)).take 16) (i : Nat) (hi : i < 4) :
    vbytes (m.read128 (c.g.io.inp + BitVec.ofNat 64 q + BitVec.ofNat 64 (16 * i)) ^^^ V i) =
      (c.ct.drop (q + 16 * i)).take 16 := by
  rw [vbytes_xor, TB.read_inp hc (by omega) hm _ (by omega), hV i hi,
    TB.ct_chunk c _ (by omega) (by omega)]
  have e1 : (q + 16 * i) / 64 = q / 64 := by omega
  have e2 : (q + 16 * i) % 64 = 16 * i := by omega
  rw [e1, e2]

theorem add_ofNat' (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The four stores of one write. -/
theorem wmem {c : Ctx} (hc : Hyp c) {m : Memory} {q : Nat} (V : Nat → BitVec 128) (hq64 : q % 64 = 0)
    (hq : q + 64 ≤ c.n) (hm : m ⊨ c.memK q)
    (hV : ∀ i, i < 4 → vbytes (V i) = ((c.kb (1 + q / 64)).drop (16 * i)).take 16) :
    Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 m
      (c.g.io.out + BitVec.ofNat 64 q) (m.read128 (c.g.io.inp + BitVec.ofNat 64 q) ^^^ V 0))
      (c.g.io.out + BitVec.ofNat 64 q + 16#64)
        (m.read128 (c.g.io.inp + BitVec.ofNat 64 q + 16#64) ^^^ V 1))
      (c.g.io.out + BitVec.ofNat 64 q + 32#64)
        (m.read128 (c.g.io.inp + BitVec.ofNat 64 q + 32#64) ^^^ V 2))
      (c.g.io.out + BitVec.ofNat 64 q + 48#64)
        (m.read128 (c.g.io.inp + BitVec.ofNat 64 q + 48#64) ^^^ V 3) ⊨ c.memK (q + 64) := by
  have w0 := chunkJ hc V hq64 hq hm hV 0 (by omega)
  rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero, Nat.mul_zero, Nat.add_zero] at w0
  have w1 := chunkJ hc V hq64 hq hm hV 1 (by omega)
  have w2 := chunkJ hc V hq64 hq hm hV 2 (by omega)
  have w3 := chunkJ hc V hq64 hq hm hV 3 (by omega)
  have hst0 := TB.store16 hc (k := q) (by omega) hm _ w0
  have hst1 := TB.store16 hc (k := q + 16) (by omega) hst0.2 _ w1
  have hst2 := TB.store16 hc (k := q + 16 + 16) (by omega) hst1.2 _ (by
    rw [show q + 16 + 16 = q + 16 * 2 by omega]; exact w2)
  have hst3 := TB.store16 hc (k := q + 16 + 16 + 16) (by omega) hst2.2 _ (by
    rw [show q + 16 + 16 + 16 = q + 16 * 3 by omega]; exact w3)
  have a1 : c.g.io.out + BitVec.ofNat 64 q + 16#64 = c.g.io.out + BitVec.ofNat 64 (q + 16) :=
    add_ofNat' _ _ 16
  have a2 : c.g.io.out + BitVec.ofNat 64 q + 32#64 = c.g.io.out + BitVec.ofNat 64 (q + 16 + 16) := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_ofNat']
  have a3 : c.g.io.out + BitVec.ofNat 64 q + 48#64 =
      c.g.io.out + BitVec.ofNat 64 (q + 16 + 16 + 16) := by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_ofNat']
  rw [a1, a2, a3, show q + 64 = q + 16 + 16 + 16 + 16 by omega]
  exact hst3.2

theorem slot_notin20 (i j : Nat) (hi : i < 4) (hj : j < 5) :
    BitVec.ofNat 5 (5 * i + j) ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) := by
  intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have e : (BitVec.ofNat 5 (5 * i + j)).toNat = 5 * i + j := by
    simp only [BitVec.toNat_ofNat]; omega
  rcases h with h | h | h | h <;> rw [h] at e <;> simp at e <;> omega

/-- One write segment `is` (at text offset `F`, 24 bytes). -/
theorem wstep {c : Ctx} (hc : Hyp c) {is : List Instr} {F : Nat} {k j : Nat} {r s : State}
    {Q : State → Prop} (hk64 : k % 64 = 0) (hkn : k + 64 * j + 64 ≤ c.n) (hj : j < 5)
    (hsl : SlotOk c r j (1 + k / 64 + j)) (hW : WInv c k j r s)
    (hreach : Rd s.mem (baseVal s (some 1#5)) 64 → Wr s.mem (baseVal s (some 0#5)) 64 →
      ((runI is s).status = .Running → (runI is s).pc = c.env.pl.base + BitVec.ofNat 64 (F + 24) →
        c.p.CodeLoaded (runI is s).mem → (runI is s).sp = s.sp → Reach c.cpu c.p (runI is s) Q) →
      Reach c.cpu c.p s Q)
    (e0 : (runI is s).regs.regs 0#5 = s.regs.regs 0#5 + 64#64)
    (e1 : (runI is s).regs.regs 1#5 = s.regs.regs 1#5 + 64#64)
    (xk : ∀ i, i ∉ ([0#5, 1#5] : List (BitVec 5)) → (runI is s).regs.regs i = s.regs.regs i)
    (vk : ∀ i, i ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      (runI is s).vregs.regs i = s.vregs.regs i)
    (em : (runI is s).mem =
      Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem
        (s.regs.regs 0#5) (s.mem.read128 (s.regs.regs 1#5) ^^^ s.vregs.regs (BitVec.ofNat 5 (5 * 0 + j))))
        (s.regs.regs 0#5 + 16#64)
          (s.mem.read128 (s.regs.regs 1#5 + 16#64) ^^^ s.vregs.regs (BitVec.ofNat 5 (5 * 1 + j))))
        (s.regs.regs 0#5 + 32#64)
          (s.mem.read128 (s.regs.regs 1#5 + 32#64) ^^^ s.vregs.regs (BitVec.ofNat 5 (5 * 2 + j))))
        (s.regs.regs 0#5 + 48#64)
          (s.mem.read128 (s.regs.regs 1#5 + 48#64) ^^^ s.vregs.regs (BitVec.ofNat 5 (5 * 3 + j))))
    (K : ∀ t, WInv c k (j + 1) r t → t.pc = c.env.pl.base + BitVec.ofNat 64 (F + 24) →
      Reach c.cpu c.p t Q) :
    Reach c.cpu c.p s Q := by
  have hq : k + 64 * j + 64 ≤ c.n := hkn
  refine hreach ?_ ?_ fun hrun hpc hcl hsp => K _ ⟨hrun, hcl, by rw [hsp]; exact hW.sp, ?_, ?_, ?_, ?_, ?_⟩ hpc
  · simp only [baseVal]; rw [hW.x1]; exact TB.rd_inp hc (by omega) hW.mem 64 hq
  · simp only [baseVal]; rw [hW.x0]; exact TB.wr_out64 hc hq hW.mem
  · intro i h0 h1
    rw [xk i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact fun h => h.elim h0 h1)]
    exact hW.xk i h0 h1
  · intro i hi
    rw [vk i hi]; exact hW.vk i hi
  · rw [e0, hW.x0, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, add_ofNat',
      show k + 64 * j + 64 = k + 64 * (j + 1) by omega]
  · rw [e1, hW.x1, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, add_ofNat',
      show k + 64 * j + 64 = k + 64 * (j + 1) by omega]
  · rw [em, hW.x0, hW.x1, show k + 64 * (j + 1) = k + 64 * j + 64 by omega]
    refine wmem hc (fun i => s.vregs.regs (BitVec.ofNat 5 (5 * i + j))) (by omega) hq hW.mem ?_
    intro i hi
    show vbytes (s.vregs.regs (BitVec.ofNat 5 (5 * i + j))) = _
    rw [hW.vk _ (slot_notin20 i j hi hj), show 1 + (k + 64 * j) / 64 = 1 + k / 64 + j by omega]
    exact hsl i hi

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainEnd
/-! # Seal main loop: the end of a pass (`0x7c8–0x948`)

From the loop exit `XInv c k`: the feed-forward (`MainFF`) puts blocks `1 + k/64 … 5 + k/64` in the
slots; `cmp x2, #320; b.le 0x94c` goes to the 64-byte loop with `TailInv c k 5`; otherwise five
64-byte writes (`MainW0`–`MainW4`), `sub x2, #320; mov x6, #0; mov x7, #10` (`MainWE`) and
`b 0x434` reach `MainInv c (k + 320) false`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem notin_P {i : BitVec 5} (P : BitVec 5 → Prop) (hi : ¬ P i) (l : List (BitVec 5))
    (hl : ∀ x ∈ l, P x) : i ∉ l := fun hm => hi (hl i hm)

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Init5End
/-! # More than 128 bytes: after the cmp at `0x3c0` (`0x3c4–0x430`)

From the state after `mov x3, x0; cmp x2, #256`: `b.le 0x94c` (`TailInv c 0 4`) or four writes and
`MainInv c 256 true`. The rest of this comment describes the whole path (`Init5Ok`).


The initial states of blocks 1–4 (vertical) and 0 (horizontal) (`Init5Setup`), ten double rounds
(`Init5Loop`), the feed-forward and the Poly1305 key (`I5F`, `Init5FF`), `bl .Lpoly_hash_ad_internal`
(`hashAd_call`, memory plumbing `Q128.pre_call`), `mov x3, x0; cmp x2, #256` (`I5C`); `b.le 0x94c`
goes to the 64-byte loop with `TailInv c 0 4`; otherwise four 64-byte writes (`I5W0`–`I5W3`,
`ML.wstep`), `sub x2, #256; mov x6, #4; mov x7, #6` (`I5E`) and the fall-through into `0x434` give
`MainInv c 256 true`.

`PreInv` does not state `x11` (the constants' address, set at `0x18`); the theorem takes it as
`extra_x11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.I5

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sLE : Slice 13188 [0x54002c4d#32] := by unfold Slice; decide +kernel

theorem fLE {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 13188) = some (.bCond .LE 0x0000000000000588#64) :=
  fetch1 hP sLE (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem le256_cond (n : Nat) (hn : n < 2 ^ 38) :
    ConditionHolds .LE (AddWithCarry64 (BitVec.ofNat 64 n) (~~~((0x100#12).zeroExtend 64)) true).2 =
      decide (n ≤ 256) := by
  have e : ∀ ps : PState, ConditionHolds .LE ps = !(ConditionHolds .GT ps) := fun _ => rfl
  rw [e, cond_gt, toInt_small _ (by decide), toInt_small _ (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [show ((0x100#12 : BitVec 12).zeroExtend 64).toNat = 256 by decide]
  simp only [decide_eq_decide, ← decide_not]
  omega

theorem sub256 (n : Nat) (hn : n < 2 ^ 38) (h : 256 < n) :
    BitVec.ofNat 64 n - (0x100#12).zeroExtend 64 = BitVec.ofNat 64 (n - 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [show ((0x100#12 : BitVec 12).zeroExtend 64).toNat = 256 by decide]
  omega

theorem slot_tr {c : Ctx} {s s' : State} {j b : Nat} (hj : j < 5)
    (hv : ∀ i : BitVec 5, i ≠ 20#5 → s'.vregs.regs i = s.vregs.regs i) (h : SlotOk c s j b) :
    SlotOk c s' j b := by
  intro r hr
  rw [hv]
  · exact h r hr
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega

theorem ne_of_toNat {i j : BitVec 5} (h : i.toNat ≠ j.toNat) : i ≠ j := fun e => h (by rw [e])

theorem kp_of (i : BitVec 5) (h : i.toNat ≤ 2 ∨ i.toNat = 5 ∨ i.toNat = 15 ∨ (19 ≤ i.toNat ∧ i.toNat < 29) ∨
    i.toNat = 31) : KP i := by
  unfold KP hashAdWrites
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem i5_end (c : Ctx) (hc : Hyp c) (ht : KTail c) (hm : KMain c) (s0 : State) (hp : PreInv c 0x50 s0)
    (Y : State) (hrunY : Y.status = .Running) (hclY : c.p.CodeLoaded Y.mem)
    (hpcY : Y.pc = c.env.pl.base + BitVec.ofNat 64 13188) (Ysp : Y.sp = c.sp1)
    (Yr : ∀ i : BitVec 5, KP i → Y.regs.regs i = s0.regs.regs i)
    (Y3 : Y.regs.regs 3#5 = c.g.io.out)
    (hcond : ConditionHolds .LE Y.pstate = decide (c.n ≤ 256))
    (Yslots : ∀ j, j < 4 → SlotOk c Y j (1 + 0 / 64 + j))
    (Ypoly : Poly c (c.ct.take 0) Y)
    (Yv31 : Y.vregs.regs 31#5 = s0.vregs.regs 31#5)
    (Yvk : ∀ i : BitVec 5, 24 ≤ i.toNat → i ≠ 25#5 → i ≠ 27#5 → Y.vregs.regs i = s0.vregs.regs i)
    (Y25 : Y.vregs.regs 25#5 = v4 5#32 6#32 7#32 8#32)
    (Ymem : Y.mem ⊨ c.memK 0) (hn : 128 < c.n) : Reach c.cpu c.p Y c.Q := by
  have hP := TB.hP hc
  have hcpu := TB.hcpu hc
  have hnlt := TB.n_lt hc
  have Yfix : ∀ Z : State, Z.status = .Running → c.p.CodeLoaded Z.mem → Z.sp = c.sp1 →
      (∀ i : BitVec 5, KP i → i.toNat ≠ 0 → i.toNat ≠ 1 → i.toNat ≠ 2 → i.toNat ≠ 7 →
        Z.regs.regs i = s0.regs.regs i) →
      Z.vregs.regs 31#5 = s0.vregs.regs 31#5 → Fix c Z := by
    intro Z hr hcl hsp hx hv
    refine ⟨hr, hcl, hsp, ?_, ?_, ?_, by rw [hv]; exact hp.v31⟩
    · rw [hx _ (kp_of _ (by decide)) (by decide) (by decide) (by decide) (by decide)]; exact hp.x5
    · rw [hx _ (kp_of _ (by decide)) (by decide) (by decide) (by decide) (by decide)]; exact hp.x15
    · intro j h1 h2
      rw [hx _ (kp_of _ (by omega)) (by omega) (by omega) (by omega) (by omega)]; exact hp.cs j h1 h2
  refine reach_bcond hrunY (by rw [hpcY]; exact fLE hP hclY) ?_
  rw [hcond]
  by_cases hle : c.n ≤ 256
  · -- to the 64-byte loop
    rw [decide_eq_true hle, if_pos rfl]
    refine ht 0 4 _ ⟨Yfix _ hrunY hclY Ysp (fun i h _ _ _ _ => Yr i h) Yv31, ?_, by omega, by omega,
      by omega, by omega, ?_, ?_, ?_, ?_, TB.poly_keep Ypoly rfl rfl rfl rfl rfl rfl, ?_⟩
    · show Y.pc + 0x0000000000000588#64 = _
      rw [hpcY, BitVec.add_assoc]; rfl
    · show Y.regs.regs 0#5 = _
      rw [Yr _ (kp_of _ (by decide)), hp.x0]; simp
    · show Y.regs.regs 1#5 = _
      rw [Yr _ (kp_of _ (by decide)), hp.x1]; simp
    · show Y.regs.regs 2#5 = _
      rw [Yr _ (kp_of _ (by decide)), hp.x2, Nat.sub_zero]
    · intro j hj r hr
      exact Yslots j hj r hr
    · show Y.mem ⊨ _
      exact Ymem
  -- four writes
  rw [decide_eq_false hle]
  simp only [Bool.false_eq_true, if_false]
  have hgt : 256 < c.n := by omega
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = { Y with pc := Y.pc + 4#64 } := ⟨_, rfl⟩
  rw [← hs3]
  have hW0 : ML.WInv c 0 0 s3 s3 :=
    ⟨by rw [hs3]; exact hrunY, by rw [hs3]; exact hclY, by rw [hs3]; exact Ysp,
      fun _ _ _ => rfl, fun _ _ => rfl,
      by rw [hs3]; show Y.regs.regs 0#5 = _; rw [Yr _ (kp_of _ (by decide)), hp.x0]; simp,
      by rw [hs3]; show Y.regs.regs 1#5 = _; rw [Yr _ (kp_of _ (by decide)), hp.x1]; simp,
      by rw [hs3]; exact Ymem⟩
  have hpc3 : s3.pc = c.env.pl.base + BitVec.ofNat 64 13192 := by
    rw [hs3]; show Y.pc + 4#64 = _; rw [hpcY, BitVec.add_assoc]; rfl
  have sl3 : ∀ j, j < 4 → SlotOk c s3 j (1 + 0 / 64 + j) := fun j hj r hr => by
    rw [hs3]; exact Yslots j hj r hr
  refine ML.wstep hc (F := 13192) (k := 0) (j := 0) (Nat.zero_mod 64) (by omega) (by omega) (sl3 0 (by omega)) hW0
    (fun hI hO h => reachI5W0 hP s3 _ hW0.run hW0.cl hpc3 (TB.al hc hW0.sp) hI hO
      (fun a b c' d _ => h a b c' d))
    (I5W0Seg.out_x0 s3) (I5W0Seg.out_x1 s3) (I5W0Seg.x_keep s3) (I5W0Seg.v_keep s3)
    (I5W0Seg.out_mem s3) ?_
  intro t1 hW1 hp1
  refine ML.wstep hc (F := 13216) (k := 0) (j := 1) (Nat.zero_mod 64) (by omega) (by omega) (sl3 1 (by omega)) hW1
    (fun hI hO h => reachI5W1 hP t1 _ hW1.run hW1.cl hp1 (TB.al hc hW1.sp) hI hO
      (fun a b c' d _ => h a b c' d))
    (I5W1Seg.out_x0 t1) (I5W1Seg.out_x1 t1) (I5W1Seg.x_keep t1) (I5W1Seg.v_keep t1)
    (I5W1Seg.out_mem t1) ?_
  intro t2 hW2 hp2
  refine ML.wstep hc (F := 13240) (k := 0) (j := 2) (Nat.zero_mod 64) (by omega) (by omega) (sl3 2 (by omega)) hW2
    (fun hI hO h => reachI5W2 hP t2 _ hW2.run hW2.cl hp2 (TB.al hc hW2.sp) hI hO
      (fun a b c' d _ => h a b c' d))
    (I5W2Seg.out_x0 t2) (I5W2Seg.out_x1 t2) (I5W2Seg.x_keep t2) (I5W2Seg.v_keep t2)
    (I5W2Seg.out_mem t2) ?_
  intro t3 hW3 hp3
  refine ML.wstep hc (F := 13264) (k := 0) (j := 3) (Nat.zero_mod 64) (by omega) (by omega) (sl3 3 (by omega)) hW3
    (fun hI hO h => reachI5W3 hP t3 _ hW3.run hW3.cl hp3 (TB.al hc hW3.sp) hI hO
      (fun a b c' d _ => h a b c' d))
    (I5W3Seg.out_x0 t3) (I5W3Seg.out_x1 t3) (I5W3Seg.x_keep t3) (I5W3Seg.v_keep t3)
    (I5W3Seg.out_mem t3) ?_
  intro t4 hW4 hp4
  -- sub x2, #256; mov x6, #4; mov x7, #6; fall into 0x434
  refine reachI5E hP t4 _ hW4.run hW4.cl hp4 (TB.al hc hW4.sp) ?_
  intro hrun6 hpc6 hcl6 hsp6 _
  have k6 : ∀ i : BitVec 5, i.toNat ≠ 0 → i.toNat ≠ 1 → i.toNat ≠ 2 → i.toNat ≠ 6 → i.toNat ≠ 7 →
      (runI iI5E t4).regs.regs i = Y.regs.regs i := by
    intro i h0 h1 h2 h6 h7
    rw [I5ESeg.x_keep t4 i (ML.notin_P (fun x => x.toNat = 2 ∨ x.toNat = 6 ∨ x.toNat = 7)
        (by omega) _ (by decide)),
      hW4.xk i (ne_of_toNat (by simpa using h0)) (ne_of_toNat (by simpa using h1)), hs3]
  have v6 : ∀ i : BitVec 5, 24 ≤ i.toNat → (runI iI5E t4).vregs.regs i = Y.vregs.regs i := by
    intro i h
    rw [I5ESeg.v_keep t4 i (by simp), hW4.vk i (ML.notin_P (fun x => x.toNat < 24) (by omega) _
      (by decide)), hs3]
  have s6sp : (runI iI5E t4).sp = c.sp1 := by rw [hsp6]; exact hW4.sp
  generalize hs6 : runI iI5E t4 = s6 at hrun6 hpc6 hcl6 hsp6 k6 v6 s6sp
  have v6' : ∀ i : BitVec 5, 24 ≤ i.toNat → i ≠ 25#5 → i ≠ 27#5 → s6.vregs.regs i = s0.vregs.regs i :=
    fun i h h1 h2 => by rw [v6 i h, Yvk i h h1 h2]
  refine hm 256 true s6 ⟨Yfix _ hrun6 hcl6 s6sp (fun i h a0 a1 a2 a7 => by
      rw [k6 i a0 a1 a2 h.2.2.1 a7]; exact Yr i h) (by rw [v6 _ (by decide)]; exact Yv31),
    ?_, by omega, by simp, hgt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc6]; rfl
  · show s6.regs.regs 0#5 = _
    rw [← hs6, I5ESeg.x_keep t4 _ (by decide), hW4.x0]
  · show s6.regs.regs 1#5 = _
    rw [← hs6, I5ESeg.x_keep t4 _ (by decide), hW4.x1]
  · show s6.regs.regs 2#5 = _
    rw [← hs6, I5ESeg.out_x2, hW4.xk _ (by decide) (by decide), hs3]
    show Y.regs.regs 2#5 - _ = _
    rw [Yr _ (kp_of _ (by decide)), hp.x2, sub256 _ hnlt hgt]
  · show s6.regs.regs 3#5 = _
    rw [k6 _ (by decide) (by decide) (by decide) (by decide) (by decide), Y3]
    simp
  · show s6.regs.regs 6#5 = _
    rw [← hs6, I5ESeg.out_x6]; rfl
  · show s6.regs.regs 7#5 = _
    rw [← hs6, I5ESeg.out_x7]; rfl
  · show s6.vregs.regs 24#5 = _
    rw [v6' _ (by decide) (by decide) (by decide)]; exact hp.v24
  · show s6.vregs.regs 25#5 = _
    rw [v6 _ (by decide), Y25]
  · show s6.vregs.regs 26#5 = _
    rw [v6' _ (by decide) (by decide) (by decide)]; exact hp.v26
  · show s6.vregs.regs 28#5 = _
    rw [v6' _ (by decide) (by decide) (by decide)]; exact hp.v28
  · show s6.vregs.regs 29#5 = _
    rw [v6' _ (by decide) (by decide) (by decide)]; exact hp.v29
  · show s6.vregs.regs 30#5 = _
    rw [v6' _ (by decide) (by decide) (by decide)]; exact hp.v30
  · simp only [if_true, Nat.sub_self]
    refine TB.poly_keep Ypoly ?_ ?_ ?_ ?_ ?_ ?_
    · exact k6 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact k6 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact k6 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact k6 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact k6 _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact v6 _ (by decide)
  · show s6.mem ⊨ _
    rw [← hs6, I5ESeg.out_mem]
    have := hW4.mem
    rwa [show 0 + 64 * 4 = 256 by omega] at this

end AeadNoLeaksK9S.I5
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128FF
/-! # The ≤128-byte path: rows after the set-up, the feed-forward, the Poly1305 key

`Ks128a` (`0xf4c–0xf88`): blocks A, B, C start as the states of blocks 1, 2, 0. `Ks128F`
(`0x112c–0x1168`): the initial rows added back give keystream blocks 1 and 2 in slots 0 and 1, the
first row of block 0 clamped into `x16, x17`, its second row (`s`) into `v27`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.Q128

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem and_mod (a b k : Nat) : (a &&& b) % 2 ^ k = (a % 2 ^ k) &&& (b % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
  cases decide (i < k) <;> simp

theorem and_div (a b k : Nat) : (a &&& b) / 2 ^ k = (a / 2 ^ k) &&& (b / 2 ^ k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_div_two_pow, Nat.testBit_and]

theorem Mk_toNat : Mk.toNat = 0x0ffffffc0ffffffc0ffffffc0fffffff := by decide

theorem clamp_clamp (x : Nat) : clamp (clamp x) = clamp x := by
  unfold clamp; rw [Nat.and_assoc, Nat.and_self]

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Init5FF
/-! # The >128-byte set-up path: the feed-forward and the Poly1305 key (`0x2d0–0x3b4`)

After ten double rounds: `v15 += v25` (the counters 1–4), `v25 += 4`, the transposition of the four
vertical blocks and the initial rows added back give keystream blocks 1–4 in slots 0–3; the first
row of block 0 (`v4 + v24`) clamped (`and v4, v4, v27`) into `x16, x17`, its second row
(`v9 + v28`, `s`) into `v27`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.I5

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)
open AeadNoLeaksK9S.ML (vlist hrow stB stB_length stB_eq C0 C1 C2 C3 kw nw sigmaV_eq keyV1_eq keyV2_eq
  ctrV_eq slot_of_rows)

/-- The bytes of row `r` of block `b`'s output. -/
theorem row_bytes (c : Ctx) (b r : Nat) (hr : r < 4) :
    vbytes (v4 ((rounds 10 (stB c b))[4 * r]! + (stB c b)[4 * r]!)
        ((rounds 10 (stB c b))[4 * r + 1]! + (stB c b)[4 * r + 1]!)
        ((rounds 10 (stB c b))[4 * r + 2]! + (stB c b)[4 * r + 2]!)
        ((rounds 10 (stB c b))[4 * r + 3]! + (stB c b)[4 * r + 3]!)) = ((c.kb b).drop (16 * r)).take 16 := by
  have l1 : (rounds 10 (stB c b)).length = 16 := by rw [rounds_length, stB_length]
  have l2 := stB_length c b
  rw [vbytes_v4, Ctx.kb, chacha20Block_eq, ← stB,
    ML.ser_chunk _ (by rw [List.length_zipWith, l1, l2]; rfl) r hr,
    ML.getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), ML.getElem!_zipWith16 _ _ _ l1 l2 _ (by omega),
    ML.getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), ML.getElem!_zipWith16 _ _ _ l1 l2 _ (by omega)]

theorem dup4 : dup4s (((0x0004#16).zeroExtend 64) <<< 0) = v4 4#32 4#32 4#32 4#32 := by
  rw [dup4s_eq]; rfl

/-- Slots 0–3 hold blocks 1–4, `v25` the next counters. -/
theorem ff_slots (c : Ctx) (hk : c.g.key.length = 32) (hn : c.g.nonce.length = 12) (s : State)
    (hv : vlist s = cols (rounds 10 (stB c 1)) (rounds 10 (stB c 2)) (rounds 10 (stB c 3))
      (rounds 10 (stB c 4)))
    (h24 : s.vregs.regs 24#5 = sigmaV) (h25 : s.vregs.regs 25#5 = v4 1#32 2#32 3#32 4#32)
    (h28 : s.vregs.regs 28#5 = keyV1 c) (h29 : s.vregs.regs 29#5 = keyV2 c) (h30 : s.vregs.regs 30#5 = ctrV c) :
    (∀ j, j < 4 → SlotOk c (runI iI5F s) j (1 + j)) ∧
      (runI iI5F s).vregs.regs 25#5 = v4 5#32 6#32 7#32 8#32 := by
  rw [sigmaV_eq] at h24
  rw [keyV1_eq c hk] at h28
  rw [keyV2_eq c hk] at h29
  rw [ctrV_eq c hn] at h30
  simp only [vlist, cols, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq] at hv
  obtain ⟨e0, e1, e2, e3, e5, e6, e7, e8, e10, e11, e12, e13, e15, e16, e17, e18, -⟩ := hv
  refine ⟨?_, ?_⟩
  · intro j hj
    apply slot_of_rows
    intro r hr
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero,
      I5FSeg.out_v0, I5FSeg.out_v1, I5FSeg.out_v2, I5FSeg.out_v3,
      I5FSeg.out_v5, I5FSeg.out_v6, I5FSeg.out_v7, I5FSeg.out_v8,
      I5FSeg.out_v10, I5FSeg.out_v11, I5FSeg.out_v12, I5FSeg.out_v13,
      I5FSeg.out_v15, I5FSeg.out_v16, I5FSeg.out_v17, I5FSeg.out_v18,
      e0, e1, e2, e3, e5, e6, e7, e8, e10, e11, e12, e13, e15, e16, e17, e18,
      h24, h25, h28, h29, h30, zip1s_v4, zip2s_v4, zip1d_v4, zip2d_v4, add4s_v4,
      stB_eq, List.getElem!_cons_succ, List.getElem!_cons_zero, BitVec.add_zero]
  · rw [I5FSeg.out_v25, h25, dup4, add4s_v4]
    rfl

/-- The Poly1305 key from the feed-forward. -/
theorem ff_key (c : Ctx) (s : State) (hk : c.g.key.length = 32)
    (hh : hrow s = rows (rounds 10 (stB c 0))) (h24 : s.vregs.regs 24#5 = sigmaV)
    (h27 : s.vregs.regs 27#5 = Q128.Mk) (h28 : s.vregs.regs 28#5 = keyV1 c) :
    keyR (runI iI5F s).regs.regs = c.rN ∧ ((runI iI5F s).regs.regs 16#5).toNat < 2 ^ 60 ∧
      ((runI iI5F s).regs.regs 17#5).toNat < 2 ^ 60 ∧
      (runI iI5F s).vregs.regs 27#5 = BitVec.ofNat 128 c.sN := by
  rw [sigmaV_eq] at h24
  rw [keyV1_eq c hk] at h28
  simp only [hrow, rows, Prod.mk.injEq] at hh
  obtain ⟨e4, e9, -, -⟩ := hh
  have hw : vbytes (add4s (s.vregs.regs 4#5) (s.vregs.regs 24#5)) = (c.kb 0).take 16 := by
    have := row_bytes c 0 0 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, List.drop_zero] at this
    rw [← this, e4, h24, add4s_v4]
    simp only [stB_eq, List.getElem!_cons_succ, List.getElem!_cons_zero]
  have hs : vbytes (add4s (s.vregs.regs 9#5) (s.vregs.regs 28#5)) = ((c.kb 0).drop 16).take 16 := by
    have := row_bytes c 0 1 (by omega)
    simp only [Nat.mul_one, Nat.reduceAdd] at this
    rw [← this, e9, h28, add4s_v4]
    simp only [stB_eq, List.getElem!_cons_succ, List.getElem!_cons_zero]
  obtain ⟨w, hwd⟩ : ∃ w, w = add4s (s.vregs.regs 4#5) (s.vregs.regs 24#5) := ⟨_, rfl⟩
  rw [← hwd] at hw
  have wv : w.toNat = leBytesToNum ((c.kb 0).take 16) := by rw [← TB.leBytesToNum_vbytes, hw]
  have hmk : (w &&& Q128.Mk).toNat = clamp w.toNat := by
    rw [BitVec.toNat_and, Q128.Mk_toNat]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold keyR
    rw [I5FSeg.out_x16, I5FSeg.out_x17, h27, ← hwd, umovL_val, hmk, wv]
    rfl
  · rw [I5FSeg.out_x16, h27, ← hwd, umovL_lane, hmk]
    unfold clamp
    simp only [Nat.zero_mul, pow_zero, Nat.div_one]
    rw [Q128.and_mod]
    have := Nat.and_le_right (n := w.toNat % 2 ^ 64) (m := 0x0ffffffc0ffffffc0ffffffc0fffffff % 2 ^ 64)
    have e : (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) % 2 ^ 64 = 0x0ffffffc0fffffff := by norm_num
    rw [e] at this ⊢
    omega
  · rw [I5FSeg.out_x17, h27, ← hwd, umovL_lane, hmk]
    unfold clamp
    simp only [Nat.one_mul]
    rw [Q128.and_div]
    have := Nat.and_le_right (n := w.toNat / 2 ^ 64) (m := 0x0ffffffc0ffffffc0ffffffc0fffffff / 2 ^ 64)
    have e : (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) / 2 ^ 64 = 0x0ffffffc0ffffffc := by norm_num
    rw [e] at this ⊢
    have := Nat.mod_le (w.toNat / 2 ^ 64 &&& 0x0ffffffc0ffffffc) (2 ^ 64)
    omega
  · rw [I5FSeg.out_v27]
    apply BitVec.eq_of_toNat_eq
    rw [← TB.leBytesToNum_vbytes, hs, BitVec.toNat_ofNat]
    unfold Ctx.sN
    have := AeadNoLeaksK9Kern.leBytesToNum_lt (((c.kb 0).drop 16).take 16)
    have hl : (((c.kb 0).drop 16).take 16).length = 16 := by
      simp [Ctx.kb, AeadNoLeaksK9S.chacha20Block_length]
    rw [hl] at this
    rw [Nat.mod_eq_of_lt (by simpa using this)]

end AeadNoLeaksK9S.I5
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Loop
/-! # The ≤128-byte path's rounds loop (`0xf8c–0x1128`, `b.hi 0xf8c`)

Ten passes of `Ks128R` (a double round on each of the three horizontal blocks and
`subs x6, x6, #1`), counted down in `x6` from 10. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK9S.Q128

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem pcq (b : BitVec 64) (a a' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 a + off = BitVec.ofNat 64 a') :
    b + BitVec.ofNat 64 a + off = b + BitVec.ofNat 64 a' := by rw [BitVec.add_assoc, h]

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.MainSetup
/-! # Seal main loop: the pass set-up (`0x434–0x480`)

`adrp x11, .rodata; add x11, x11, :lo12:.rodata`, the four `ld4r` (sigma words from the constants,
key words from `data`, counter-0 word and nonce words from `data + 32`), the moves `v4 = v24`,
`v9 = v28`, `v14 = v29`, the vertical counters `v15 += v25`, `v19 = v30 + (v25[3] + 1, 0, 0, 0)`,
`sub x5, x5, #32`: the loop head with the initial states of blocks `1 + k/64 … 5 + k/64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK9S.ML

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Word loads -/

theorem app4_assoc (b0 b1 b2 b3 : BitVec 8) : b3 ++ b2 ++ b1 ++ b0 = b3 ++ (b2 ++ (b1 ++ b0)) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append]
  interval_cases j <;> simp

theorem read32_eq {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (i : Nat)
    (hi : 4 * i + 4 ≤ bs.length) : m.read32 (a + BitVec.ofNat 64 (4 * i)) = leWord bs i := by
  unfold Memory.read32 leWord
  have r : ∀ j, j < 4 → m.read8 (a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) = bs[4 * i + j]! := by
    intro j hj
    rw [add_add_ofNat, (h (4 * i + j) (by omega)).1]
    simp [show 4 * i + j < bs.length by omega]
  have r0 := r 0 (by omega)
  have r1 := r 1 (by omega)
  have r2 := r 2 (by omega)
  have r3 := r 3 (by omega)
  simp only [Nat.add_zero] at r0
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl,
    r0, r1, r2, r3]
  simp only [BitVec.append_eq]
  exact app4_assoc _ _ _ _

theorem rep4s_eq {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (i : Nat)
    (hi : 4 * i + 4 ≤ bs.length) (b : BitVec 64) (hb : b = a + BitVec.ofNat 64 (4 * i)) :
    rep4s m b = v4 (leWord bs i) (leWord bs i) (leWord bs i) (leWord bs i) := by
  subst hb
  unfold rep4s
  simp only [Memory.readSized, Bool.false_eq_true, if_false, read32_eq h i hi]
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

theorem leWord_append_left (A B : List (BitVec 8)) (i : Nat) (h : 4 * i + 4 ≤ A.length) :
    leWord (A ++ B) i = leWord A i := by
  rw [← leWord_take (A ++ B) A.length i h, List.take_left]

theorem leWord_append_right (A B : List (BitVec 8)) (m i : Nat) (h : A.length = 4 * m) :
    leWord (A ++ B) (m + i) = leWord B i := by
  rw [← leWord_drop, ← h, List.drop_left]

theorem data_kw (c : Ctx) (hk : c.g.key.length = 32) (i : Nat) (hi : i < 8) : leWord c.dataBytes i = kw c i := by
  unfold Ctx.dataBytes kw
  simp only [List.append_assoc]
  rw [leWord_append_left _ _ _ (by omega)]

theorem data_8 (c : Ctx) (hk : c.g.key.length = 32) : leWord c.dataBytes 8 = 0#32 := by
  unfold Ctx.dataBytes
  simp only [List.append_assoc]
  have e := leWord_append_right c.g.key (zeros 4 ++ (c.g.nonce ++ (leN 8 c.g.exPtr.toNat ++
    leN 8 c.g.ex.length))) 8 0 (by omega)
  simp only [Nat.add_zero] at e
  rw [e]
  simp [leWord, zeros]

theorem data_nw (c : Ctx) (hk : c.g.key.length = 32) (hn : c.g.nonce.length = 12) (i : Nat) (hi : i < 3) :
    leWord c.dataBytes (9 + i) = nw c i := by
  unfold Ctx.dataBytes
  simp only [List.append_assoc]
  rw [show 9 + i = 8 + (1 + i) by omega, leWord_append_right _ _ 8 _ (by omega),
    ← List.append_assoc, leWord_append_left _ _ _ (by simp [zeros, hn]; omega),
    leWord_zeros_nonce]

theorem kc_word (i : Nat) (hi : i < 4) :
    leWord bsslAeadPlacedData13 i = [C0, C1, C2, C3][i]! := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide +kernel

/-! ## Steps -/

theorem ld4rV_regs (vf : VRegFile) (m : Memory) (a : BitVec 64) (vt : BitVec 5) :
    (ld4rV vf m a vt).regs = upd4 vf.regs m a vt := by
  funext i
  simp only [ld4rV, upd4, VRegFile.write, upd]

theorem sf_ld4r (c : Ctx) (hc : Hyp c) {s0 X : State} {off : Nat} {R : BitVec 5 → BitVec 64}
    {V : BitVec 5 → BitVec 128} {Q : State → Prop} (hX : SF c s0 X off R V) (post : Bool) (n vt : BitVec 5)
    (hn : n ≠ 31#5) {w : BitVec 32} (S : Slice off [w]) (hoff : off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : V2.decode V2.isa w = some (.ext (ld4rI post n vt)))
    (hrd : s0.mem.canRead (R n) 16 = true)
    (K : ∀ X', SF c s0 X' (off + 4) (if post then upd R n (R n + 16#64) else R) (upd4 V s0.mem (R n) vt) →
      Reach c.cpu c.p X' Q) :
    Reach c.cpu c.p X Q := by
  have hf := fetch_slice_v2 (TB.hP hc) hX.cl S 0 off (w := w) rfl ⟨by omega, hoff.1, hoff.2⟩ hr hd
  rw [← hX.pc] at hf
  have hrd' : X.mem.canRead (X.regs.read n) 16 = true := by
    show X.mem.canRead (X.regs.regs n) 16 = true
    rw [hX.mem, hX.r]; exact hrd
  have h := r_ld4r (cpu := c.cpu) (pl := c.env.pl) (ex := c.ex) (Q := Q) (s0 := X) (pc := X.pc) (m := X.mem)
    (ps := X.pstate) (rf := X.regs) (vf := X.vregs) post n vt hn hX.run hf (TB.hcpu hc) hrd'
    (K _ ⟨hX.run, hX.cl, by simp only [AeadNoLeaksK9Port.mkS_pc]; rw [hX.pc, add_add_ofNat], hX.sp, hX.mem, ?_, ?_⟩)
  · exact h
  · cases post
    · simp only [AeadNoLeaksK9Port.mkS_regs, Bool.false_eq_true, if_false]; exact hX.r
    · simp only [AeadNoLeaksK9Port.mkS_regs, if_true]
      funext i
      simp only [RegFile.write, RegFile.read, upd, hX.r]
  · simp only [AeadNoLeaksK9Port.mkS_vregs]
    rw [ld4rV_regs]
    show upd4 X.vregs.regs X.mem (X.regs.regs n) vt = _
    rw [hX.r, hX.mem, hX.v]

end AeadNoLeaksK9S.ML
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Init5Setup
/-! # The >128-byte set-up path: the initial states (`0x50–0x7c`)

The four `ld4r` (sigma words from the constants at `x11`, key words from `data`, counter-0 word and
nonce words from `data + 32`), the moves `v4 = v24`, `v9 = v28`, `v14 = v29`, the vertical counters
`v15 += v25` (blocks 1–4), `v19 = v30` (block 0, the Poly1305 key block), `sub x5, x5, #32`,
`mov x6, #10`: the rounds loop head `0x80`.

`PreInv` does not state `x11`; it is set at `0x18` (`adrp/add x11, .rodata`) and kept by
`0x1c–0x4c`. `setup` takes it as the hypothesis `hx11 : s.regs.regs 11#5 = c.env.pl.ρ kconstSym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK9S.I5

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)
open AeadNoLeaksK9S.ML (SF sf_ld4r upd4 vlist hrow stB stB_eq kw nw C0 C1 C2 C3 sigmaV_eq keyV1_eq keyV2_eq
  ctrV_eq rep4s_eq kc_word data_kw data_8 data_nw)

theorem sf_M1 (c : Ctx) (hc : Hyp c) {s0 X : State} {R : BitVec 5 → BitVec 64} {V : BitVec 5 → BitVec 128}
    {Q : State → Prop} (hX : SF c s0 X 12308 R V) (hal : X.spAligned = true)
    (K : ∀ X', SF c s0 X' 12312 R (upd V 4#5 (V 24#5)) → Reach c.cpu c.p X' Q) : Reach c.cpu c.p X Q := by
  refine reachI5M1 (TB.hP hc) X _ hX.run hX.cl hX.pc hal (fun hrun hpc hcl hsp _ => K _ ⟨hrun, hcl, hpc,
    by rw [hsp, hX.sp], by rw [I5M1Seg.out_mem, hX.mem], ?_, ?_⟩) (TB.hcpu hc)
  · funext i; rw [I5M1Seg.x_keep _ _ (by simp), hX.r]
  · funext i
    by_cases h : i = 4#5
    · subst h; rw [I5M1Seg.out_v4, hX.v]; simp [upd]
    · rw [I5M1Seg.v_keep _ _ (by simp [h]), hX.v]; simp [upd, h]

theorem sf_M2 (c : Ctx) (hc : Hyp c) {s0 X : State} {R : BitVec 5 → BitVec 64} {V : BitVec 5 → BitVec 128}
    {Q : State → Prop} (hX : SF c s0 X 12316 R V) (hal : X.spAligned = true)
    (K : ∀ X', SF c s0 X' 12320 R (upd V 9#5 (V 28#5)) → Reach c.cpu c.p X' Q) : Reach c.cpu c.p X Q := by
  refine reachI5M2 (TB.hP hc) X _ hX.run hX.cl hX.pc hal (fun hrun hpc hcl hsp _ => K _ ⟨hrun, hcl, hpc,
    by rw [hsp, hX.sp], by rw [I5M2Seg.out_mem, hX.mem], ?_, ?_⟩) (TB.hcpu hc)
  · funext i; rw [I5M2Seg.x_keep _ _ (by simp), hX.r]
  · funext i
    by_cases h : i = 9#5
    · subst h; rw [I5M2Seg.out_v9, hX.v]; simp [upd]
    · rw [I5M2Seg.v_keep _ _ (by simp [h]), hX.v]; simp [upd, h]

theorem sf_M3 (c : Ctx) (hc : Hyp c) {s0 X : State} {R : BitVec 5 → BitVec 64} {V : BitVec 5 → BitVec 128}
    {Q : State → Prop} (hX : SF c s0 X 12324 R V) (hal : X.spAligned = true)
    (K : ∀ X', SF c s0 X' 12328 R (upd V 14#5 (V 29#5)) → Reach c.cpu c.p X' Q) : Reach c.cpu c.p X Q := by
  refine reachI5M3 (TB.hP hc) X _ hX.run hX.cl hX.pc hal (fun hrun hpc hcl hsp _ => K _ ⟨hrun, hcl, hpc,
    by rw [hsp, hX.sp], by rw [I5M3Seg.out_mem, hX.mem], ?_, ?_⟩) (TB.hcpu hc)
  · funext i; rw [I5M3Seg.x_keep _ _ (by simp), hX.r]
  · funext i
    by_cases h : i = 14#5
    · subst h; rw [I5M3Seg.out_v14, hX.v]; simp [upd]
    · rw [I5M3Seg.v_keep _ _ (by simp [h]), hX.v]; simp [upd, h]

theorem sf_St (c : Ctx) (hc : Hyp c) {s0 X : State} {R : BitVec 5 → BitVec 64} {V : BitVec 5 → BitVec 128}
    {Q : State → Prop} (hX : SF c s0 X 12332 R V) (hal : X.spAligned = true)
    (K : ∀ X', SF c s0 X' 12352 (upd (upd R 5#5 (R 5#5 - (0x020#12).zeroExtend 64)) 6#5
        (((0x000a#16).zeroExtend 64) <<< 0))
      (upd (upd V 15#5 (add4s (V 15#5) (V 25#5))) 19#5 (V 30#5)) → Reach c.cpu c.p X' Q) :
    Reach c.cpu c.p X Q := by
  refine reachI5St (TB.hP hc) X _ hX.run hX.cl hX.pc hal (fun hrun hpc hcl hsp _ => K _ ⟨hrun, hcl, hpc,
    by rw [hsp, hX.sp], by rw [I5StSeg.out_mem, hX.mem], ?_, ?_⟩) (TB.hcpu hc)
  · funext i
    by_cases h6 : i = 6#5
    · subst h6; rw [I5StSeg.out_x6]; simp [upd]
    by_cases h5 : i = 5#5
    · subst h5; rw [I5StSeg.out_x5, hX.r]; simp [upd]
    · rw [I5StSeg.x_keep _ _ (by simp [h5, h6]), hX.r]; simp [upd, h5, h6]
  · funext i
    by_cases h15 : i = 15#5
    · subst h15; rw [I5StSeg.out_v15, hX.v]; simp [upd]
    by_cases h19 : i = 19#5
    · subst h19; rw [I5StSeg.out_v19, hX.v]; simp [upd]
    rw [I5StSeg.v_keep _ _ (by simp [h15, h19]), hX.v]; simp [upd, h15, h19]

theorem S50 : Slice 12304 [0x4d60e960#32] := by unfold Slice; decide +kernel
theorem S58 : Slice 12312 [0x4dffe8a5#32] := by unfold Slice; decide +kernel
theorem S60 : Slice 12320 [0x4dffe8aa#32] := by unfold Slice; decide +kernel
theorem S68 : Slice 12328 [0x4d60e8af#32] := by unfold Slice; decide +kernel

theorem x5_back (a : BitVec 64) : a + 16#64 + 16#64 - (0x020#12).zeroExtend 64 = a := by bv_omega

/-- The constants and `data` are readable before the AD call. -/
theorem pre_readable (c : Ctx) {m : Memory} (hm : m ⊨ c.memPre) :
    Readable m (c.env.pl.ρ kconstSym) bsslAeadPlacedData13 ∧ Readable m c.data c.dataBytes := by
  have h := W.unwithin hm
  refine ⟨kconst_readable (Satisfies.of_eq h (by ac_rfl) : m ⊨ Lent c.env.pl ∗
      (ioMid c.g.io c.ct 0 ∗ argPre c.g.adAt c.s0 c.g.outRegion c.adPtr c.g.ad ∗ (c.data ↦ₛ c.dataBytes) ∗
        bytesIn c.g.roE c.g.exPtr c.g.ex ∗ (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ c.R)), ?_⟩
  exact readable_of_rw (Satisfies.of_eq h (by ac_rfl) : m ⊨ (c.data ↦ₛ c.dataBytes) ∗
      (ioMid c.g.io c.ct 0 ∗ argPre c.g.adAt c.s0 c.g.outRegion c.adPtr c.g.ad ∗ Lent c.env.pl ∗
        bytesIn c.g.roE c.g.exPtr c.g.ex ∗ (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ c.R))

/-- From `0x50` to the rounds loop head `0x80`. -/
theorem setup (c : Ctx) (hc : Hyp c) (s : State) (hp : PreInv c 0x50 s)
    (hx11 : s.regs.regs 11#5 = c.env.pl.ρ kconstSym) {Q : State → Prop}
    (K : ∀ s1 : State, s1.status = .Running → c.p.CodeLoaded s1.mem → s1.pc = c.pcAt 0x80 →
      s1.sp = s.sp → s1.mem = s.mem → s1.regs.regs 6#5 = BitVec.ofNat 64 10 →
      (∀ i : BitVec 5, i ≠ 6#5 → s1.regs.regs i = s.regs.regs i) →
      (∀ i : BitVec 5, 20 ≤ i.toNat → s1.vregs.regs i = s.vregs.regs i) →
      vlist s1 = cols (rounds 0 (stB c 1)) (rounds 0 (stB c 2)) (rounds 0 (stB c 3)) (rounds 0 (stB c 4)) →
      hrow s1 = rows (rounds 0 (stB c 0)) → Reach c.cpu c.p s1 Q) :
    Reach c.cpu c.p s Q := by
  have hkey := (TB.pre hc).1.2.1
  have hnon := (TB.pre hc).1.2.2.1
  have hal : ∀ X : State, X.sp = s.sp → X.spAligned = true := fun X h => TB.al hc (by rw [h]; exact hp.sp)
  obtain ⟨hK, hD⟩ := pre_readable c hp.mem
  have hDl := TB.dataBytes_length hc
  have X0 : SF c s s 12304 s.regs.regs s.vregs.regs := ⟨hp.run, hp.cl, hp.pc, rfl, rfl, rfl, rfl⟩
  refine sf_ld4r c hc X0 false 11#5 0#5 (by decide) S50 ⟨by decide, by decide⟩ (by decide +kernel)
    decode_4d60e960 ?_ fun X2 h2 => ?_
  · have := canRead_slice hK 0 16 (by decide)
    simpa [hx11] using this
  simp only [Bool.false_eq_true, if_false] at h2
  refine sf_M1 c hc h2 (hal _ h2.sp) fun X3 h3 => ?_
  refine sf_ld4r c hc h3 true 5#5 5#5 (by decide) S58 ⟨by decide, by decide⟩ (by decide +kernel)
    decode_4dffe8a5 ?_ fun X4 h4 => ?_
  · have := canRead_slice hD 0 16 (by omega)
    simpa [hp.x5] using this
  simp only [if_true] at h4
  refine sf_M2 c hc h4 (hal _ h4.sp) fun X5 h5 => ?_
  refine sf_ld4r c hc h5 true 5#5 10#5 (by decide) S60 ⟨by decide, by decide⟩ (by decide +kernel)
    decode_4dffe8aa ?_ fun X6 h6 => ?_
  · have := canRead_slice hD 16 16 (by omega)
    simpa [upd, hp.x5] using this
  simp only [if_true] at h6
  refine sf_M3 c hc h6 (hal _ h6.sp) fun X7 h7 => ?_
  refine sf_ld4r c hc h7 false 5#5 15#5 (by decide) S68 ⟨by decide, by decide⟩ (by decide +kernel)
    decode_4d60e8af ?_ fun X8 h8 => ?_
  · have := canRead_slice hD 32 16 (by omega)
    simp only [upd, hp.x5]
    simpa [BitVec.add_assoc] using this
  simp only [Bool.false_eq_true, if_false] at h8
  refine sf_St c hc h8 (hal _ h8.sp) fun X9 h9 => ?_
  have kq : ∀ i, i < 4 → ∀ b, b = c.env.pl.ρ kconstSym + BitVec.ofNat 64 (4 * i) →
      rep4s s.mem b = v4 [C0, C1, C2, C3][i]! [C0, C1, C2, C3][i]! [C0, C1, C2, C3][i]! [C0, C1, C2, C3][i]! :=
    fun i hi b hb => by rw [rep4s_eq hK i (by simp [bsslAeadPlacedData13]; omega) b hb, kc_word i hi]
  have dq : ∀ i, i < 16 → ∀ b, b = c.data + BitVec.ofNat 64 (4 * i) →
      rep4s s.mem b = v4 (leWord c.dataBytes i) (leWord c.dataBytes i) (leWord c.dataBytes i)
        (leWord c.dataBytes i) := fun i hi b hb => rep4s_eq hD i (by omega) b hb
  have vl : vlist X9 = cols (rounds 0 (stB c 1)) (rounds 0 (stB c 2)) (rounds 0 (stB c 3))
      (rounds 0 (stB c 4)) := by
    simp only [rounds, Function.iterate_zero, id]
    simp only [vlist, h9.v, cols, stB_eq, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.getElem!_cons_succ, List.getElem!_cons_zero, upd4, upd_apply, hp.x5, hx11]
    simp only [BitVec.reduceAdd, BitVec.reduceEq, if_true, if_false]
    rw [kq 0 (by omega) _ (by simp), kq 1 (by omega) _ rfl, kq 2 (by omega) _ rfl, kq 3 (by omega) _ rfl,
      dq 0 (by omega) _ (by simp), dq 1 (by omega) _ rfl, dq 2 (by omega) _ rfl, dq 3 (by omega) _ rfl,
      dq 4 (by omega) _ rfl, dq 5 (by omega) _ (by rw [BitVec.add_assoc]; rfl),
      dq 6 (by omega) _ (by rw [BitVec.add_assoc]; rfl), dq 7 (by omega) _ (by rw [BitVec.add_assoc]; rfl),
      dq 8 (by omega) _ (by rw [BitVec.add_assoc]; rfl),
      dq 9 (by omega) _ (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl),
      dq 10 (by omega) _ (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl),
      dq 11 (by omega) _ (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl), hp.v25, data_8 c hkey,
      data_kw c hkey 0 (by omega), data_kw c hkey 1 (by omega), data_kw c hkey 2 (by omega),
      data_kw c hkey 3 (by omega), data_kw c hkey 4 (by omega), data_kw c hkey 5 (by omega),
      data_kw c hkey 6 (by omega), data_kw c hkey 7 (by omega), show (9 : Nat) = 9 + 0 from rfl,
      data_nw c hkey hnon 0 (by omega), show (10 : Nat) = 9 + 1 from rfl, data_nw c hkey hnon 1 (by omega),
      show (11 : Nat) = 9 + 2 from rfl, data_nw c hkey hnon 2 (by omega), add4s_v4]
    simp only [BitVec.zero_add, List.getElem!_cons_succ, List.getElem!_cons_zero]
  have hr : hrow X9 = rows (rounds 0 (stB c 0)) := by
    simp only [rounds, Function.iterate_zero, id]
    simp only [hrow, h9.v, rows, stB_eq, List.getElem!_cons_succ, List.getElem!_cons_zero, upd4,
      upd_apply]
    simp only [BitVec.reduceAdd, BitVec.reduceEq, if_true, if_false]
    rw [hp.v24, hp.v28, hp.v29, hp.v30, sigmaV_eq, keyV1_eq c hkey, keyV2_eq c hkey, ctrV_eq c hnon]
  have rk : ∀ i : BitVec 5, i ≠ 6#5 → X9.regs.regs i = s.regs.regs i := fun i h6 => by
    rw [h9.r]
    by_cases h5 : i = 5#5
    · subst h5; simp only [upd_apply, BitVec.reduceEq, if_true, if_false, hp.x5]; exact x5_back _
    · simp [upd, h5, h6]
  have vk : ∀ i : BitVec 5, 20 ≤ i.toNat → X9.vregs.regs i = s.vregs.regs i := fun i hi => by
    have hn : ∀ j : BitVec 5, 20 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧
        j ≠ 6#5 ∧ j ≠ 7#5 ∧ j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 10#5 ∧ j ≠ 11#5 ∧ j ≠ 12#5 ∧ j ≠ 13#5 ∧ j ≠ 14#5 ∧
        j ≠ 15#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 ∧ j ≠ 18#5 ∧ j ≠ 19#5 := by decide
    obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19⟩ :=
      hn i hi
    rw [h9.v]
    simp only [upd4, upd_apply, BitVec.reduceAdd, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13,
      n14, n15, n16, n17, n18, n19, if_false]
  refine K X9 h9.run h9.cl (by rw [h9.pc]; rfl) h9.sp h9.mem ?_ rk vk vl hr
  rw [h9.r]; simp [upd]

end AeadNoLeaksK9S.I5
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.S128Call
/-! # The memory before the AD call of the ≤128-byte path

From `memPre` (the AD as on entry, on its own or inside the output region) to the form
`hashAd_call` takes: the AD as bytes `bytesIn ro adPtr ad` beside `Lent`, both below `2^48`, and a
frame `F` that gives `memK 0` back. Inside the output region the AD is carved out of the buffers
(`C.carve`); its bytes in the current memory are those of the entry memory because both own the
output region with the same contents (`C.same_read`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK9S.Q128

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern AeadNoLeaksK9Kern.W
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- Copied from `ChachaPolyGlueOpen.bnd_lent`. -/
theorem bnd_lent {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (Lent pl) ∗ F) : Bnd (Lent pl) := by
  unfold Lent at h ⊢
  obtain ⟨F1, h1⟩ := wl h
  obtain ⟨F2, h2⟩ := wr h
  refine Bnd_sep (bnd_roData h1) ?_
  unfold weakGot at h2 ⊢
  obtain ⟨F3, h3⟩ := wl h2
  obtain ⟨F4, h4⟩ := wr h2
  exact Bnd_sep (Bnd_bytesRO _ _ (rng_bytesRO h3 (by simp [zeros])))
    (Bnd_bytesRO _ _ (rng_bytesRO h4 (by simp [zeros])))

/-- Copied from `ChachaPolyXGlue.readBytes_congr`. -/
theorem readBytes_congr {m0 m1 : Memory} : ∀ (a : BitVec 64) (n : Nat),
    (∀ i < n, m0.read8 (a + BitVec.ofNat 64 i) = m1.read8 (a + BitVec.ofNat 64 i)) →
    m0.readBytes a n = m1.readBytes a n
  | _, 0, _ => rfl
  | a, n + 1, h => by
    simp only [Memory.readBytes]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have ih := readBytes_congr (m0 := m0) (m1 := m1) (a + 1#64) n fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this
    rw [h0, ih]

theorem io_out (b : IoBuf) (y : List (BitVec 8)) (hna : b.NoAlias) :
    ∃ A : SepProp, ioMid b y 0 = (b.out ↦ₛ b.o) ∗ A := by
  unfold IoBuf.NoAlias at hna
  unfold ioMid
  cases hm : b.mode with
  | inPlace => exact ⟨emp, by simp [sepConj_emp]⟩
  | separate ro =>
    refine ⟨bytesIn ro b.inp b.x, ?_⟩
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    ac_rfl
  | overlap => exact absurd hm hna

theorem io_pre (b : IoBuf) (hna : b.NoAlias) :
    ∃ A : SepProp, b.pre = (b.out ↦ₛ b.o) ∗ A := by
  unfold IoBuf.NoAlias at hna
  unfold IoBuf.pre
  cases hm : b.mode with
  | inPlace => exact ⟨⌜b.Ok⌝, by ac_rfl⟩
  | separate ro => exact ⟨⌜b.Ok⌝ ∗ bytesIn ro b.inp b.x, by ac_rfl⟩
  | overlap => exact absurd hm hna

theorem addr_of_inRegion {b y : BitVec 64} {l : Nat} (hR : UserSpace.Range b l) (hy : InRegion b l y) :
    UserSpace.Addr y := by
  unfold UserSpace.Range at hR
  unfold InRegion at hy
  unfold UserSpace.Addr
  have e : y = b + (y - b) := by bv_omega
  rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem range_of_addrs {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, UserSpace.Addr (a + BitVec.ofNat 64 i)) : UserSpace.Range a n := by
  unfold UserSpace.Range
  have h0 : a.toNat < 2 ^ 48 := by
    have := h 0 hn; unfold UserSpace.Addr at this; simpa using this
  by_contra hc
  have hi : 2 ^ 48 - a.toNat < n := by omega
  have := h _ hi
  unfold UserSpace.Addr at this
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have : (a.toNat + (2 ^ 48 - a.toNat) % 2 ^ 64) % 2 ^ 64 = 2 ^ 48 := by
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 48 - a.toNat < 2 ^ 64)]; omega
  omega

/-- The output region reads the same in a memory satisfying `memPre` as on entry. -/
theorem out_same (c : Ctx) (hc : Hyp c) {m : Memory} (hm : m ⊨ c.memPre) (y : BitVec 64)
    (hy : InRegion c.g.io.out c.g.io.o.length y) : m.read8 y = c.s0.mem.read8 y := by
  have hna : c.g.io.NoAlias := (TB.pre hc).1.1
  obtain ⟨A, hA⟩ := io_out c.g.io c.ct hna
  obtain ⟨B, hB⟩ := io_pre c.g.io hna
  have h1 := unwithin hm
  unfold Ctx.memPre at h1
  rw [hA, sepConj_assoc, sepConj_assoc] at h1
  have h0 := unwithin hc.within
  simp only [kernelSealSpec] at h0
  rw [hB, sepConj_assoc, sepConj_assoc] at h0
  have h0b := (sat_pure_sep.mp h0).2
  rw [sepConj_assoc, sepConj_assoc] at h0b
  exact C.same_read (C.det_bytes hy) h1 h0b

/-- The AD and the lent data in the form of `hashAd_call`, and the way back to `memK 0`. -/
theorem pre_call (c : Ctx) (hc : Hyp c) {m : Memory} (hm : m ⊨ c.memPre) :
    ∃ (ro : Bool) (F : SepProp), Bnd (bytesIn ro c.adPtr c.g.ad ∗ Lent c.env.pl) ∧
      (m ⊨ (bytesIn ro c.adPtr c.g.ad ∗ Lent c.env.pl) ∗ F) ∧
      ∀ m' : Memory, (m' ⊨ (bytesIn ro c.adPtr c.g.ad ∗ Lent c.env.pl) ∗ F) → m' ⊨ c.memK 0 := by
  have hp := TB.pre hc
  have hna : c.g.io.NoAlias := hp.1.1
  have hadl : c.g.ad.length < 2 ^ 64 := by
    rw [← hp.1.2.2.2.2.2.1]; exact BitVec.isLt _
  have hsame := out_same c hc hm
  have hm' := hm
  unfold Ctx.memPre at hm'
  have hL : Bnd (Lent c.env.pl) := by
    obtain ⟨F1, h1⟩ := wr hm'
    obtain ⟨F2, h2⟩ := wr h1
    obtain ⟨F3, h3⟩ := wr h2
    obtain ⟨F4, h4⟩ := wr h3
    obtain ⟨F5, h5⟩ := wr h4
    exact bnd_lent h5
  obtain ⟨A, hA⟩ := io_out c.g.io c.ct hna
  have hRo : 0 < c.g.io.o.length → UserSpace.Range c.g.io.out c.g.io.o.length := by
    intro hn
    obtain ⟨F1, h1⟩ := wl hm'
    rw [hA] at h1
    obtain ⟨F2, h2⟩ := wl h1
    exact rng_bytes h2 hn
  obtain ⟨G1, g1⟩ := wr hm'
  obtain ⟨G2, g2⟩ := wl g1
  have hu := unwithin hm'
  unfold Ctx.memK Ctx.rest
  revert g2 hu
  cases c.g.adAt with
  | own ro =>
    intro g2 hu
    simp only [argPre, argPost] at g2 hu ⊢
    refine ⟨ro, ioMid c.g.io c.ct 0 ∗ (c.data ↦ₛ c.dataBytes) ∗ bytesIn c.g.roE c.g.exPtr c.g.ex ∗
      (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ c.R, ?_, ?_, ?_⟩
    · exact Bnd_sep (Bnd_bytesIn' ro _ _ (fun hn => rng_bytesIn g2 hn)) hL
    · exact Satisfies.of_eq hu (by ac_rfl)
    · intro m' h'
      exact Satisfies.of_eq h' (by ac_rfl)
  | inside =>
    intro _ hu
    simp only [argPre, argPost] at hu ⊢
    have hu2 : m ⊨ ⌜ReadInside c.s0 c.adPtr c.g.ad c.g.outRegion⌝ ∗ (ioMid c.g.io c.ct 0 ∗
        ((c.data ↦ₛ c.dataBytes) ∗ bytesIn c.g.roE c.g.exPtr c.g.ex ∗
          (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R)) :=
      Satisfies.of_eq hu (by ac_rfl)
    obtain ⟨hri, h2⟩ := sat_pure_sep.mp hu2
    have hin : ∀ i < c.g.ad.length,
        InRegion c.g.io.out c.g.io.o.length (c.adPtr + BitVec.ofNat 64 i) := by
      intro i hi
      obtain ⟨r, hr, hr2⟩ := hri.2 i hi
      simp only [KernelG.outRegion, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact hr2
    have hfix : ∀ y, InRegion c.adPtr c.g.ad.length y → C.Det (ioMid c.g.io c.ct 0) y := by
      intro y hy
      have := hin _ hy
      rw [C.add_sub_toNat] at this
      rw [hA]
      exact C.det_sepL (C.det_bytes this)
    have hcv := C.carve hadl hfix h2
    have hrd : m.readBytes c.adPtr c.g.ad.length = c.g.ad := by
      exact (readBytes_congr _ _ fun i hi => hsame _ (hin i hi)).trans hri.1
    rw [hrd] at hcv
    refine ⟨false, C.Sub (ioMid c.g.io c.ct 0) c.adPtr c.g.ad ∗ (c.data ↦ₛ c.dataBytes) ∗
      bytesIn c.g.roE c.g.exPtr c.g.ex ∗ (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ c.R,
      ?_, ?_, ?_⟩
    · refine Bnd_sep (Bnd_bytesIn' false _ _ fun hn => ?_) hL
      have ho : 0 < c.g.io.o.length := by
        have := hin 0 hn
        unfold InRegion at this
        omega
      exact range_of_addrs hn fun i hi => addr_of_inRegion (hRo ho) (hin i hi)
    · rw [C.bytesIn_false]
      exact Satisfies.of_eq hcv (by ac_rfl)
    · intro m' h'
      rw [C.bytesIn_false] at h'
      have h3 : m' ⊨ ((c.adPtr ↦ₛ c.g.ad) ∗ C.Sub (ioMid c.g.io c.ct 0) c.adPtr c.g.ad) ∗
          ((c.data ↦ₛ c.dataBytes) ∗ bytesIn c.g.roE c.g.exPtr c.g.ex ∗
            (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R) :=
        Satisfies.of_eq h' (by ac_rfl)
      have h4 := sat_sep_mono h3 (C.uncarve _ _ _)
      rw [emp_sepConj]
      exact h4

end AeadNoLeaksK9S.Q128
end

section
-- module Solutions.ChachaPoly2KsealC.Kseal.Init5Ok
/-! # More than 128 bytes (`0x50–0x430`)

The initial states of blocks 1–4 (vertical) and 0 (horizontal) (`Init5Setup`), ten double rounds
(`Init5Loop`), the feed-forward and the Poly1305 key (`I5F`, `Init5FF`), `bl .Lpoly_hash_ad_internal`
(`hashAd_call`, memory plumbing `Q128.pre_call`), `mov x3, x0; cmp x2, #256` (`I5C`); then
`Init5End`: `b.le 0x94c` goes to the 64-byte loop with `TailInv c 0 4`; otherwise four 64-byte
writes, `sub x2, #256; mov x6, #4; mov x7, #6` and the fall-through into `0x434` give
`MainInv c 256 true`.

`PreInv` does not state `x11` (the constants' address, set at `0x18` and kept by `0x1c–0x4c`);
the theorem takes it as `extra_x11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK9S.I5

open Arm64 Arm64.Obj AeadNoLeaksK9Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sCall : Slice 13176 [0x97fffec2#32] := by unfold Slice; decide +kernel

theorem notin_sub {i : BitVec 5} {l l' : List (BitVec 5)} (hs : ∀ x ∈ l', x ∈ l) (h : i ∉ l) : i ∉ l' :=
  fun h' => h (hs _ h')

theorem acc0 : acc3 0#64 0#64 0#64 = 0 := by decide

theorem init5_ok_x11 (c : Ctx) (hc : Hyp c) (ht : KTail c) (hm : KMain c) (s0 : State) (hp : PreInv c 0x50 s0)
    (hx11 : s0.regs.regs 11#5 = c.env.pl.ρ kconstSym) (hn : 128 < c.n) : Reach c.cpu c.p s0 c.Q := by
  have hP := TB.hP hc
  have hcpu := TB.hcpu hc
  have hpre := (TB.pre hc).1
  have hk : c.g.key.length = 32 := hpre.2.1
  have hnl : c.g.nonce.length = 12 := hpre.2.2.1
  have hadl : c.g.ad.length < 2 ^ 64 := by
    rw [← hpre.2.2.2.2.2.1]; exact BitVec.isLt _
  have hnlt := TB.n_lt hc
  refine setup c hc s0 hp hx11 ?_
  intro s1 r1 cl1 pc1 sp1 m1 x61 xk1 vk1 vl1 hr1
  have s1sp : s1.sp = c.sp1 := by rw [sp1]; exact hp.sp
  refine _root_.AeadNoLeaksBoringssl.kseal_I5_loop c hc s1 (by rw [vk1 _ (by decide)]; exact hp.v26) (TB.al hc s1sp) _ ?_ s1
    ⟨r1, cl1, pc1, rfl, by rw [x61], fun _ _ => rfl, fun _ _ => rfl, rfl, vl1, hr1⟩
  intro s hl
  have sx : ∀ i : BitVec 5, i ≠ 6#5 → s.regs.regs i = s0.regs.regs i := fun i h => by
    rw [hl.xk i h, xk1 i h]
  have sv : ∀ i : BitVec 5, 21 ≤ i.toNat → s.vregs.regs i = s0.vregs.regs i := fun i h => by
    rw [hl.vk i h, vk1 i (by omega)]
  have ssp : s.sp = c.sp1 := by rw [hl.sp, s1sp]
  have smem : s.mem = s0.mem := by rw [hl.mem, m1]
  have h24 : s.vregs.regs 24#5 = sigmaV := by rw [sv _ (by decide)]; exact hp.v24
  have h25 : s.vregs.regs 25#5 = v4 1#32 2#32 3#32 4#32 := by rw [sv _ (by decide)]; exact hp.v25
  have h27 : s.vregs.regs 27#5 = Q128.Mk := by rw [sv _ (by decide)]; exact hp.v27
  have h28 : s.vregs.regs 28#5 = keyV1 c := by rw [sv _ (by decide)]; exact hp.v28
  have h29 : s.vregs.regs 29#5 = keyV2 c := by rw [sv _ (by decide)]; exact hp.v29
  have h30 : s.vregs.regs 30#5 = ctrV c := by rw [sv _ (by decide)]; exact hp.v30
  have sl := ff_slots c hk hnl s hl.vl h24 h25 h28 h29 h30
  have fk := ff_key c s hk hl.hr h24 h27 h28
  -- feed-forward
  refine reachI5F hP s _ hl.run hl.cl (by rw [hl.pc]; rfl) (TB.al hc ssp) ?_
  intro hrunF hpcF hclF hspF _
  have fx : ∀ i : BitVec 5, i ∉ ([6#5, 11#5, 16#5, 17#5] : List (BitVec 5)) →
      (runI iI5F s).regs.regs i = s0.regs.regs i := fun i h => by
    rw [I5FSeg.x_keep s i (notin_sub (by decide) h), sx i (by intro e; subst e; exact h (by decide))]
  have fv : ∀ i : BitVec 5, 24 ≤ i.toNat → i ≠ 25#5 → i ≠ 27#5 →
      (runI iI5F s).vregs.regs i = s0.vregs.regs i := fun i h h1 h2 => by
    rw [I5FSeg.v_keep s i (ML.notin_P (fun x => x.toNat < 24 ∨ x = 25#5 ∨ x = 27#5)
      (fun hh => by rcases hh with hh | hh | hh <;> [omega; exact h1 hh; exact h2 hh]) _ (by decide)),
      sv i (by omega)]
  have fm : (runI iI5F s).mem = s0.mem := by rw [I5FSeg.out_mem, smem]
  have fsp : (runI iI5F s).sp = c.sp1 := by rw [hspF, ssp]
  have hal : (runI iI5F s).sp &&& 0b1111#64 = 0#64 := by
    have := TB.al hc fsp; simpa [State.spAligned] using this
  have h3 : (runI iI5F s).regs.regs 3#5 = c.adPtr := by rw [fx _ (by decide), hp.x3]
  obtain ⟨ro, F, hB, hmF, hback⟩ := Q128.pre_call c hc hp.mem
  generalize ht' : runI iI5F s = t at *
  refine Reach.congr (mkS_self t) ?_
  rw [hpcF]
  refine hashAd_call hc.entry.1 sCall (off := 0xfffffffffffffb08#64) (by decide +kernel)
    ⟨by decide, by decide⟩ (by decide) (by decide) hrunF hclF hal (ro := ro) (ad := c.g.ad) (F := F)
    (by rw [fx _ (by decide), hp.x4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadl])
    (by rw [← keyR, fk.1]; exact Q128.clamp_clamp _)
    (by rw [fx _ (by decide)]; exact hp.x15) (by rw [fx _ (by decide), hp.x10]; decide)
    (by rw [h3]; exact hB) (by rw [h3, fm]; exact hmF) ?_
  intro sb r' ps' m' v' hrun' hcl' h10' hacc' hkeep hv' hm'
  have rk : ∀ i : BitVec 5, i.toNat ∉ hashAdWrites → i ≠ 30#5 → r' i = t.regs.regs i :=
    fun i h1 h2 => by rw [hkeep i h1, upd_ne _ _ h2]
  have r16 : r' 16#5 = t.regs.regs 16#5 := rk _ (by decide) (by decide)
  have r17 : r' 17#5 = t.regs.regs 17#5 := rk _ (by decide) (by decide)
  have ek : keyR r' = c.rN := by unfold keyR; rw [r16, r17]; exact fk.1
  have rK : ∀ i : BitVec 5, KP i → r' i = s0.regs.regs i := by
    intro i hi
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hi
    rw [rk i a1 (ne_of_toNat (by simpa using a2))]
    refine fx i ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (e | e | e | e) <;> subst e <;> simp at a3 a4 a5 a6
  rw [h3] at hm'
  have hacc0 : accR r' % p1305 = accumulate c.rN 0 (c.adP ++ []) % p1305 := by
    have e8 : t.regs.regs 8#5 = 0#64 := by rw [fx _ (by decide)]; exact hp.x8
    have e9 : t.regs.regs 9#5 = 0#64 := by rw [fx _ (by decide)]; exact hp.x9
    have e10 : t.regs.regs 10#5 = 0#64 := by rw [fx _ (by decide)]; exact hp.x10
    rw [e8, e9, e10, acc0, show (t.regs.regs 16#5).toNat + 2 ^ 64 * (t.regs.regs 17#5).toNat = c.rN
      from fk.1] at hacc'
    unfold accR
    rw [List.append_nil]
    exact hacc'
  -- mov x3, x0; cmp x2, #256
  rw [Q128.pcq _ 13176 13180 4#64 (by decide)]
  generalize hX : mkS sb (c.env.pl.base + BitVec.ofNat 64 13180) r' t.sp ps' m' v' = X
  have Xr : X.regs.regs = r' := by rw [← hX]; rfl
  have Xv : X.vregs.regs = v' := by rw [← hX]; rfl
  have Xm : X.mem = m' := by rw [← hX]; rfl
  have Xsp : X.sp = c.sp1 := by rw [← hX]; exact fsp
  have Xrun : X.status = .Running := by rw [← hX]; exact hrun'
  have Xpc : X.pc = c.env.pl.base + BitVec.ofNat 64 13180 := by rw [← hX]; rfl
  rw [← Xm] at hcl' hm'
  refine reachI5C hP X _ Xrun hcl' Xpc (TB.al hc Xsp) ?_
  intro hrunY hpcY hclY hspY _
  have Y3 : (runI iI5C X).regs.regs 3#5 = c.g.io.out := by
    rw [I5CSeg.out_x3, Xr, rK _ (kp_of _ (by decide)), hp.x0]
  have Yr : ∀ i : BitVec 5, KP i → (runI iI5C X).regs.regs i = s0.regs.regs i := fun i hi => by
    rw [I5CSeg.x_keep _ _ ?_, Xr, rK i hi]
    intro e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e
    subst e; exact hi.1 (by decide)
  have Yv : ∀ i, (runI iI5C X).vregs.regs i = v' i := fun i => by
    rw [I5CSeg.v_keep _ _ (by simp), Xv]
  have Ym : (runI iI5C X).mem = m' := by rw [I5CSeg.out_mem, Xm]
  have Ysp : (runI iI5C X).sp = c.sp1 := by rw [hspY, Xsp]
  have hcond : ConditionHolds .LE (runI iI5C X).pstate = decide (c.n ≤ 256) := by
    rw [I5CSeg.out_flags, Xr, rK _ (kp_of _ (by decide)), hp.x2, le256_cond _ hnlt]
  have Yslots : ∀ j, j < 4 → SlotOk c (runI iI5C X) j (1 + 0 / 64 + j) := by
    intro j hj
    rw [Nat.zero_div, Nat.add_zero]
    exact slot_tr (by omega) (fun i h => by rw [Yv, hv' i h]) (sl.1 j hj)
  have Ypoly : Poly c (c.ct.take 0) (runI iI5C X) := by
    have e16 : (runI iI5C X).regs.regs 16#5 = r' 16#5 := by rw [I5CSeg.x_keep _ _ (by decide), Xr]
    have e17 : (runI iI5C X).regs.regs 17#5 = r' 17#5 := by rw [I5CSeg.x_keep _ _ (by decide), Xr]
    have e8 : (runI iI5C X).regs.regs 8#5 = r' 8#5 := by rw [I5CSeg.x_keep _ _ (by decide), Xr]
    have e9 : (runI iI5C X).regs.regs 9#5 = r' 9#5 := by rw [I5CSeg.x_keep _ _ (by decide), Xr]
    have e10 : (runI iI5C X).regs.regs 10#5 = r' 10#5 := by rw [I5CSeg.x_keep _ _ (by decide), Xr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold keyR; rw [e16, e17]; exact ek
    · rw [e16, r16]; exact fk.2.1
    · rw [e17, r17]; exact fk.2.2.1
    · rw [Yv, hv' _ (by decide)]; exact fk.2.2.2
    · rw [e10]; exact h10'
    · unfold accR; rw [e8, e9, e10, List.take_zero]; exact hacc0
  have Yv31 : (runI iI5C X).vregs.regs 31#5 = s0.vregs.regs 31#5 := by
    rw [Yv, hv' _ (by decide), fv _ (by decide) (by decide) (by decide)]
  have Yvk : ∀ i : BitVec 5, 24 ≤ i.toNat → i ≠ 25#5 → i ≠ 27#5 →
      (runI iI5C X).vregs.regs i = s0.vregs.regs i := fun i h h1 h2 => by
    rw [Yv, hv' _ (fun e => by subst e; simp at h), fv _ h h1 h2]
  have Y25 : (runI iI5C X).vregs.regs 25#5 = v4 5#32 6#32 7#32 8#32 := by
    rw [Yv, hv' _ (by decide)]; exact sl.2
  exact i5_end c hc ht hm s0 hp _ hrunY hclY hpcY Ysp Yr Y3 hcond Yslots Ypoly Yv31 Yvk Y25
    (by rw [Ym, ← Xm]; exact hback _ hm') hn

end AeadNoLeaksK9S.I5

namespace AeadNoLeaksK9S

open Arm64 AeadNoLeaksK9Fw ChachaPolyBoringssl AeadNoLeaksK9Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `init5_ok` with the clause `PreInv` lacks: `x11` holds the constants' address at `0x50`. -/
theorem init5_ok_oai (c : Ctx) (hc : Hyp c) (ht : KTail c) (hm : KMain c) : KInit5 c :=
  fun s hp hx11 hn => I5.init5_ok_x11 c hc ht hm s hp hx11 hn

end AeadNoLeaksK9S
end

theorem solution : type_of% @AeadNoLeaksK9S.init5_ok_oai := @AeadNoLeaksK9S.init5_ok_oai
