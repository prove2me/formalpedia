-- Prove2me | solution 1 for AeadNoLeaksBoringssl.kopen_ML_pass_end
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T03:18:41.145971+00:00
-- url     : https://prove2.me/submissions/f06810b4-5b04-4adb-b925-1920a893a594

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_dd.hex_7c.Def_AeadNoLeaksBoringssl_KopenCarve
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.SepCore
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Pieces
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Region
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

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Mem64
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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
-- module Solutions.ChachaPoly2KopenC.Err.Fw.MkS
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Exec
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw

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

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2,
    htr.trans (AeadNoLeaksK10Tr.trace_exec _ _ _ hg.2.2), hq⟩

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

/-! ## Loops -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Int
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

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

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Mem
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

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

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Program
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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

namespace AeadNoLeaksK10Fw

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

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Run
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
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
  rw [AeadNoLeaksK10Fw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AeadNoLeaksK10Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AeadNoLeaksK10Fw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AeadNoLeaksK10Fw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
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
    rw [AeadNoLeaksK10Fw.readGpr_eq _ n h31, AeadNoLeaksK10Fw.readGpr_eq _ n h31, this]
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

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Run2
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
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

/-- An unconditional branch. -/
theorem reach_b {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.b off))
    (k : Reach cpu p { s with pc := s.pc + off } Q) : Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_b]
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

theorem cond_lt (a b : BitVec 64) :
    ConditionHolds .LT (AddWithCarry64 a (~~~b) true).2 = decide (a.toInt < b.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .LT ps = !(ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, ← decide_not, decide_eq_decide]
  omega

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainFFChain
/-! Generated by `gen.py`: segment `MainFF`, function offsets 0x4c8 to 0x5bc of
`chacha20_poly1305_open` (text offsets 0x4608 to 0x46fc). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainFF : Slice 17928 wMainFF := by unfold Slice wMainFF; decide +kernel
theorem dMainFF : wMainFF.map decode = iMainFF.map some := by decide +kernel
theorem gMainFF : ∀ i ∈ iMainFF, Good i := by
  unfold iMainFF
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainFF (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainFF s) → Q (runI iMainFF s)) :
    chain Q iMainFF s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainFF (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainFF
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
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainFF {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 17928) (hal : s.spAligned = true)
    (h : (runI iMainFF s).status = .Running →
      (runI iMainFF s).pc = pl.base + BitVec.ofNat 64 18172 →
      (P pl ex).CodeLoaded (runI iMainFF s).mem → (runI iMainFF s).sp = s.sp →
      Mono s.mem (runI iMainFF s).mem → Reach cpu (P pl ex) (runI iMainFF s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainFF dMainFF gMainFF (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainFF s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Sym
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

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw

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
      rw [AeadNoLeaksK10Fw.readGpr_eq s n hn]; exact h.x n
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
        have := AeadNoLeaksK10Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
        rw [AeadNoLeaksK10Fw.mkS_self, if_neg hn] at this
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
end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainFFRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainFF`
(function offsets 0x4c8 to 0x5bc of `chacha20_poly1305_open`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK10Kern.MainFFSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainFF T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainFF) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainFF s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iMainFF s).vregs.regs 0#5 =
    (add4s (zip1d (zip1s (s.vregs.regs 0#5) (s.vregs.regs 1#5)) (zip1s (s.vregs.regs 2#5) (s.vregs.regs 3#5))) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 false (.v 0#5) (.v 1#5)) (.zip 32 false (.v 2#5) (.v 3#5))) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v1 (s : State) : (runI iMainFF s).vregs.regs 1#5 =
    (add4s (zip2d (zip1s (s.vregs.regs 0#5) (s.vregs.regs 1#5)) (zip1s (s.vregs.regs 2#5) (s.vregs.regs 3#5))) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 1 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 false (.v 0#5) (.v 1#5)) (.zip 32 false (.v 2#5) (.v 3#5))) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v2 (s : State) : (runI iMainFF s).vregs.regs 2#5 =
    (add4s (zip1d (zip2s (s.vregs.regs 0#5) (s.vregs.regs 1#5)) (zip2s (s.vregs.regs 2#5) (s.vregs.regs 3#5))) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 2 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 true (.v 0#5) (.v 1#5)) (.zip 32 true (.v 2#5) (.v 3#5))) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v3 (s : State) : (runI iMainFF s).vregs.regs 3#5 =
    (add4s (zip2d (zip2s (s.vregs.regs 0#5) (s.vregs.regs 1#5)) (zip2s (s.vregs.regs 2#5) (s.vregs.regs 3#5))) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 3 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 true (.v 0#5) (.v 1#5)) (.zip 32 true (.v 2#5) (.v 3#5))) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v4 (s : State) : (runI iMainFF s).vregs.regs 4#5 =
    (add4s (s.vregs.regs 4#5) (s.vregs.regs 24#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 4 (by decide)]
  show T.E.den s (.add4s (.v 4#5) (.v 24#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iMainFF s).vregs.regs 5#5 =
    (add4s (zip1d (zip1s (s.vregs.regs 5#5) (s.vregs.regs 6#5)) (zip1s (s.vregs.regs 7#5) (s.vregs.regs 8#5))) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 false (.v 5#5) (.v 6#5)) (.zip 32 false (.v 7#5) (.v 8#5))) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v6 (s : State) : (runI iMainFF s).vregs.regs 6#5 =
    (add4s (zip2d (zip1s (s.vregs.regs 5#5) (s.vregs.regs 6#5)) (zip1s (s.vregs.regs 7#5) (s.vregs.regs 8#5))) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 6 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 false (.v 5#5) (.v 6#5)) (.zip 32 false (.v 7#5) (.v 8#5))) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v7 (s : State) : (runI iMainFF s).vregs.regs 7#5 =
    (add4s (zip1d (zip2s (s.vregs.regs 5#5) (s.vregs.regs 6#5)) (zip2s (s.vregs.regs 7#5) (s.vregs.regs 8#5))) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 7 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 true (.v 5#5) (.v 6#5)) (.zip 32 true (.v 7#5) (.v 8#5))) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v8 (s : State) : (runI iMainFF s).vregs.regs 8#5 =
    (add4s (zip2d (zip2s (s.vregs.regs 5#5) (s.vregs.regs 6#5)) (zip2s (s.vregs.regs 7#5) (s.vregs.regs 8#5))) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 8 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 true (.v 5#5) (.v 6#5)) (.zip 32 true (.v 7#5) (.v 8#5))) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v9 (s : State) : (runI iMainFF s).vregs.regs 9#5 =
    (add4s (s.vregs.regs 9#5) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 9 (by decide)]
  show T.E.den s (.add4s (.v 9#5) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iMainFF s).vregs.regs 10#5 =
    (add4s (zip1d (zip1s (s.vregs.regs 10#5) (s.vregs.regs 11#5)) (zip1s (s.vregs.regs 12#5) (s.vregs.regs 13#5))) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 false (.v 10#5) (.v 11#5)) (.zip 32 false (.v 12#5) (.v 13#5))) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v11 (s : State) : (runI iMainFF s).vregs.regs 11#5 =
    (add4s (zip2d (zip1s (s.vregs.regs 10#5) (s.vregs.regs 11#5)) (zip1s (s.vregs.regs 12#5) (s.vregs.regs 13#5))) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 11 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 false (.v 10#5) (.v 11#5)) (.zip 32 false (.v 12#5) (.v 13#5))) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v12 (s : State) : (runI iMainFF s).vregs.regs 12#5 =
    (add4s (zip1d (zip2s (s.vregs.regs 10#5) (s.vregs.regs 11#5)) (zip2s (s.vregs.regs 12#5) (s.vregs.regs 13#5))) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 12 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 true (.v 10#5) (.v 11#5)) (.zip 32 true (.v 12#5) (.v 13#5))) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v13 (s : State) : (runI iMainFF s).vregs.regs 13#5 =
    (add4s (zip2d (zip2s (s.vregs.regs 10#5) (s.vregs.regs 11#5)) (zip2s (s.vregs.regs 12#5) (s.vregs.regs 13#5))) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 13 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 true (.v 10#5) (.v 11#5)) (.zip 32 true (.v 12#5) (.v 13#5))) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v14 (s : State) : (runI iMainFF s).vregs.regs 14#5 =
    (add4s (s.vregs.regs 14#5) (s.vregs.regs 29#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 14 (by decide)]
  show T.E.den s (.add4s (.v 14#5) (.v 29#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iMainFF s).vregs.regs 15#5 =
    (add4s (zip1d (zip1s (add4s (s.vregs.regs 15#5) (s.vregs.regs 25#5)) (s.vregs.regs 16#5)) (zip1s (s.vregs.regs 17#5) (s.vregs.regs 18#5))) (s.vregs.regs 30#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 false (.v 17#5) (.v 18#5))) (.v 30#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v16 (s : State) : (runI iMainFF s).vregs.regs 16#5 =
    (add4s (zip2d (zip1s (add4s (s.vregs.regs 15#5) (s.vregs.regs 25#5)) (s.vregs.regs 16#5)) (zip1s (s.vregs.regs 17#5) (s.vregs.regs 18#5))) (s.vregs.regs 30#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 16 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 false (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 false (.v 17#5) (.v 18#5))) (.v 30#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v17 (s : State) : (runI iMainFF s).vregs.regs 17#5 =
    (add4s (zip1d (zip2s (add4s (s.vregs.regs 15#5) (s.vregs.regs 25#5)) (s.vregs.regs 16#5)) (zip2s (s.vregs.regs 17#5) (s.vregs.regs 18#5))) (s.vregs.regs 30#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 17 (by decide)]
  show T.E.den s (.add4s (.zip 64 false (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 true (.v 17#5) (.v 18#5))) (.v 30#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v18 (s : State) : (runI iMainFF s).vregs.regs 18#5 =
    (add4s (zip2d (zip2s (add4s (s.vregs.regs 15#5) (s.vregs.regs 25#5)) (s.vregs.regs 16#5)) (zip2s (s.vregs.regs 17#5) (s.vregs.regs 18#5))) (s.vregs.regs 30#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 18 (by decide)]
  show T.E.den s (.add4s (.zip 64 true (.zip 32 true (.add4s (.v 15#5) (.v 25#5)) (.v 16#5)) (.zip 32 true (.v 17#5) (.v 18#5))) (.v 30#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v19 (s : State) : (runI iMainFF s).vregs.regs 19#5 =
    (add4s (add4s (s.vregs.regs 19#5) (ext16 (sub4s (s.vregs.regs 25#5) (~~~0#128)) 0#128 12)) (s.vregs.regs 30#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 19 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 19#5) (.ext16 (.sub4s (.v 25#5) (.not (.lit 0#128))) (.lit 0#128) 12)) (.v 30#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v25 (s : State) : (runI iMainFF s).vregs.regs 25#5 =
    (add4s (s.vregs.regs 25#5) (dup4s (((0x0005#16).zeroExtend 64) <<< 0))) := by
  rw [(agree s).v, T.snap_v run_eq.2 25 (by decide)]
  show T.E.den s (.add4s (.v 25#5) (.dup4s (.lit (((0x0005#16).zeroExtend 64) <<< 0)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[11#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([11#5] : List (BitVec 5))) :
    (runI iMainFF s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([11#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 25#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 25#5] : List (BitVec 5))) :
    (runI iMainFF s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 25#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainFF s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainFFSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainMv3Chain
/-! Generated by `gen.py`: segment `MainMv3`, function offsets 0x604 to 0x61c of
`chacha20_poly1305_open` (text offsets 0x4744 to 0x475c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainMv3 : Slice 18244 wMainMv3 := by unfold Slice wMainMv3; decide +kernel
theorem dMainMv3 : wMainMv3.map decode = iMainMv3.map some := by decide +kernel
theorem gMainMv3 : ∀ i ∈ iMainMv3, Good i := by
  unfold iMainMv3
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainMv3 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainMv3 s) → Q (runI iMainMv3 s)) :
    chain Q iMainMv3 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainMv3 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainMv3
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainMv3 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18244) (hal : s.spAligned = true)
    (h : (runI iMainMv3 s).status = .Running →
      (runI iMainMv3 s).pc = pl.base + BitVec.ofNat 64 18268 →
      (P pl ex).CodeLoaded (runI iMainMv3 s).mem → (runI iMainMv3 s).sp = s.sp →
      Mono s.mem (runI iMainMv3 s).mem → Reach cpu (P pl ex) (runI iMainMv3 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainMv3 dMainMv3 gMainMv3 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainMv3 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainMv3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainMv3`
(function offsets 0x604 to 0x61c of `chacha20_poly1305_open`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK10Kern.MainMv3Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainMv3 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainMv3) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainMv3 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iMainMv3 s).vregs.regs 0#5 =
    (s.vregs.regs 3#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.v 3#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iMainMv3 s).vregs.regs 5#5 =
    (s.vregs.regs 8#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.v 8#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iMainMv3 s).vregs.regs 10#5 =
    (s.vregs.regs 13#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.v 13#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iMainMv3 s).vregs.regs 15#5 =
    (s.vregs.regs 18#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.v 18#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x2 (s : State) : (runI iMainMv3 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) - ((0x0c0#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 2 (by decide)]
  show T.A.den s (.sub (.reg 2#5) (.lit ((0x0c0#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[2#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([2#5] : List (BitVec 5))) :
    (runI iMainMv3 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([2#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 5#5, 10#5, 15#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 5#5, 10#5, 15#5] : List (BitVec 5))) :
    (runI iMainMv3 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 5#5, 10#5, 15#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainMv3 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iMainMv3 s).pstate =
    (AddWithCarry64 ((s.regs.regs 2#5) - ((0x0c0#12).zeroExtend 64)) (~~~((0x040#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.sub (.reg 2#5) (.lit ((0x0c0#12).zeroExtend 64))), (.not (.lit ((0x040#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainMv3Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainMv4Chain
/-! Generated by `gen.py`: segment `MainMv4`, function offsets 0x638 to 0x650 of
`chacha20_poly1305_open` (text offsets 0x4778 to 0x4790). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainMv4 : Slice 18296 wMainMv4 := by unfold Slice wMainMv4; decide +kernel
theorem dMainMv4 : wMainMv4.map decode = iMainMv4.map some := by decide +kernel
theorem gMainMv4 : ∀ i ∈ iMainMv4, Good i := by
  unfold iMainMv4
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainMv4 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainMv4 s) → Q (runI iMainMv4 s)) :
    chain Q iMainMv4 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainMv4 (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainMv4
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainMv4 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18296) (hal : s.spAligned = true)
    (h : (runI iMainMv4 s).status = .Running →
      (runI iMainMv4 s).pc = pl.base + BitVec.ofNat 64 18320 →
      (P pl ex).CodeLoaded (runI iMainMv4 s).mem → (runI iMainMv4 s).sp = s.sp →
      Mono s.mem (runI iMainMv4 s).mem → Reach cpu (P pl ex) (runI iMainMv4 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainMv4 dMainMv4 gMainMv4 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainMv4 s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainMv4Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainMv4`
(function offsets 0x638 to 0x650 of `chacha20_poly1305_open`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK10Kern.MainMv4Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainMv4 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainMv4) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainMv4 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iMainMv4 s).vregs.regs 0#5 =
    (s.vregs.regs 4#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.v 4#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iMainMv4 s).vregs.regs 5#5 =
    (s.vregs.regs 9#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.v 9#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iMainMv4 s).vregs.regs 10#5 =
    (s.vregs.regs 14#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.v 14#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iMainMv4 s).vregs.regs 15#5 =
    (s.vregs.regs 19#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.v 19#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x2 (s : State) : (runI iMainMv4 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) - ((0x040#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 2 (by decide)]
  show T.A.den s (.sub (.reg 2#5) (.lit ((0x040#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[2#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([2#5] : List (BitVec 5))) :
    (runI iMainMv4 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([2#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 5#5, 10#5, 15#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 5#5, 10#5, 15#5] : List (BitVec 5))) :
    (runI iMainMv4 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 5#5, 10#5, 15#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainMv4 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iMainMv4 s).pstate =
    (AddWithCarry64 ((s.regs.regs 2#5) - ((0x040#12).zeroExtend 64)) (~~~((0x040#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.sub (.reg 2#5) (.lit ((0x040#12).zeroExtend 64))), (.not (.lit ((0x040#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainMv4Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainSubChain
/-! Generated by `gen.py`: segment `MainSub`, function offsets 0x66c to 0x670 of
`chacha20_poly1305_open` (text offsets 0x47ac to 0x47b0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainSub : Slice 18348 wMainSub := by unfold Slice wMainSub; decide +kernel
theorem dMainSub : wMainSub.map decode = iMainSub.map some := by decide +kernel
theorem gMainSub : ∀ i ∈ iMainSub, Good i := by
  unfold iMainSub
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainSub (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainSub s) → Q (runI iMainSub s)) :
    chain Q iMainSub s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainSub (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainSub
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

theorem reachMainSub {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18348) (hal : s.spAligned = true)
    (h : (runI iMainSub s).status = .Running →
      (runI iMainSub s).pc = pl.base + BitVec.ofNat 64 18352 →
      (P pl ex).CodeLoaded (runI iMainSub s).mem → (runI iMainSub s).sp = s.sp →
      Mono s.mem (runI iMainSub s).mem → Reach cpu (P pl ex) (runI iMainSub s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainSub dMainSub gMainSub (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainSub s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainSubRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainSub`
(function offsets 0x66c to 0x670 of `chacha20_poly1305_open`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK10Kern.MainSubSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainSub T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainSub) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainSub s) sym := T.run_agree run_eq.1 s

theorem out_x2 (s : State) : (runI iMainSub s).regs.regs 2#5 =
    ((s.regs.regs 2#5) - ((0x040#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 2 (by decide)]
  show T.A.den s (.sub (.reg 2#5) (.lit ((0x040#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[2#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([2#5] : List (BitVec 5))) :
    (runI iMainSub s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([2#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainSub s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainSub s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainSubSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW0Chain
/-! Generated by `gen.py`: segment `MainW0`, function offsets 0x5bc to 0x5d4 of
`chacha20_poly1305_open` (text offsets 0x46fc to 0x4714). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainW0 : Slice 18172 wMainW0 := by unfold Slice wMainW0; decide +kernel
theorem dMainW0 : wMainW0.map decode = iMainW0.map some := by decide +kernel
theorem gMainW0 : ∀ i ∈ iMainW0, Good i := by
  unfold iMainW0
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainW0 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iMainW0 s) → d 0#5 = 64 → d 1#5 = 64 → Q (runI iMainW0 s)) :
    chain Q iMainW0 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iMainW0 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 1#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainW0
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

theorem reachMainW0 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18172) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iMainW0 s).status = .Running →
      (runI iMainW0 s).pc = pl.base + BitVec.ofNat 64 18196 →
      (P pl ex).CodeLoaded (runI iMainW0 s).mem → (runI iMainW0 s).sp = s.sp →
      Mono s.mem (runI iMainW0 s).mem → Reach cpu (P pl ex) (runI iMainW0 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainW0 dMainW0 gMainW0 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainW0 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW0Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW0`
(function offsets 0x5bc to 0x5d4 of `chacha20_poly1305_open`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK10Kern.MainW0Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainW0 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainW0) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainW0 s) sym := T.run_agree run_eq.1 s

theorem out_x0 (s : State) : (runI iMainW0 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iMainW0 s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5] : List (BitVec 5))) :
    (runI iMainW0 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5, 21#5, 22#5, 23#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5))) :
    (runI iMainW0 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainW0 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 0#5))) ((s.regs.regs 0#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 16#64)) ^^^ (s.vregs.regs 5#5))) ((s.regs.regs 0#5) + 32#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 32#64)) ^^^ (s.vregs.regs 10#5))) ((s.regs.regs 0#5) + 48#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 48#64)) ^^^ (s.vregs.regs 15#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 0#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 5#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 10#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 15#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainW0Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW1Chain
/-! Generated by `gen.py`: segment `MainW1`, function offsets 0x5d4 to 0x5ec of
`chacha20_poly1305_open` (text offsets 0x4714 to 0x472c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainW1 : Slice 18196 wMainW1 := by unfold Slice wMainW1; decide +kernel
theorem dMainW1 : wMainW1.map decode = iMainW1.map some := by decide +kernel
theorem gMainW1 : ∀ i ∈ iMainW1, Good i := by
  unfold iMainW1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainW1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iMainW1 s) → d 0#5 = 64 → d 1#5 = 64 → Q (runI iMainW1 s)) :
    chain Q iMainW1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iMainW1 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 1#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainW1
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

theorem reachMainW1 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18196) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iMainW1 s).status = .Running →
      (runI iMainW1 s).pc = pl.base + BitVec.ofNat 64 18220 →
      (P pl ex).CodeLoaded (runI iMainW1 s).mem → (runI iMainW1 s).sp = s.sp →
      Mono s.mem (runI iMainW1 s).mem → Reach cpu (P pl ex) (runI iMainW1 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainW1 dMainW1 gMainW1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainW1 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW1Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW1`
(function offsets 0x5d4 to 0x5ec of `chacha20_poly1305_open`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK10Kern.MainW1Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainW1 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainW1) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainW1 s) sym := T.run_agree run_eq.1 s

theorem out_x0 (s : State) : (runI iMainW1 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iMainW1 s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5] : List (BitVec 5))) :
    (runI iMainW1 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5, 21#5, 22#5, 23#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5))) :
    (runI iMainW1 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainW1 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 1#5))) ((s.regs.regs 0#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 16#64)) ^^^ (s.vregs.regs 6#5))) ((s.regs.regs 0#5) + 32#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 32#64)) ^^^ (s.vregs.regs 11#5))) ((s.regs.regs 0#5) + 48#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 48#64)) ^^^ (s.vregs.regs 16#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 1#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 6#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 11#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 16#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainW1Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW2Chain
/-! Generated by `gen.py`: segment `MainW2`, function offsets 0x5ec to 0x604 of
`chacha20_poly1305_open` (text offsets 0x472c to 0x4744). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainW2 : Slice 18220 wMainW2 := by unfold Slice wMainW2; decide +kernel
theorem dMainW2 : wMainW2.map decode = iMainW2.map some := by decide +kernel
theorem gMainW2 : ∀ i ∈ iMainW2, Good i := by
  unfold iMainW2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainW2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iMainW2 s) → d 0#5 = 64 → d 1#5 = 64 → Q (runI iMainW2 s)) :
    chain Q iMainW2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iMainW2 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 1#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainW2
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

theorem reachMainW2 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18220) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iMainW2 s).status = .Running →
      (runI iMainW2 s).pc = pl.base + BitVec.ofNat 64 18244 →
      (P pl ex).CodeLoaded (runI iMainW2 s).mem → (runI iMainW2 s).sp = s.sp →
      Mono s.mem (runI iMainW2 s).mem → Reach cpu (P pl ex) (runI iMainW2 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainW2 dMainW2 gMainW2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainW2 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW2Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW2`
(function offsets 0x5ec to 0x604 of `chacha20_poly1305_open`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK10Kern.MainW2Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainW2 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainW2) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainW2 s) sym := T.run_agree run_eq.1 s

theorem out_x0 (s : State) : (runI iMainW2 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iMainW2 s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5] : List (BitVec 5))) :
    (runI iMainW2 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5, 21#5, 22#5, 23#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5))) :
    (runI iMainW2 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainW2 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 2#5))) ((s.regs.regs 0#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 16#64)) ^^^ (s.vregs.regs 7#5))) ((s.regs.regs 0#5) + 32#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 32#64)) ^^^ (s.vregs.regs 12#5))) ((s.regs.regs 0#5) + 48#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 48#64)) ^^^ (s.vregs.regs 17#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 2#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 7#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 12#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 17#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainW2Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW3Chain
/-! Generated by `gen.py`: segment `MainW3`, function offsets 0x620 to 0x638 of
`chacha20_poly1305_open` (text offsets 0x4760 to 0x4778). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainW3 : Slice 18272 wMainW3 := by unfold Slice wMainW3; decide +kernel
theorem dMainW3 : wMainW3.map decode = iMainW3.map some := by decide +kernel
theorem gMainW3 : ∀ i ∈ iMainW3, Good i := by
  unfold iMainW3
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainW3 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iMainW3 s) → d 0#5 = 64 → d 1#5 = 64 → Q (runI iMainW3 s)) :
    chain Q iMainW3 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iMainW3 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 1#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainW3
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

theorem reachMainW3 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18272) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iMainW3 s).status = .Running →
      (runI iMainW3 s).pc = pl.base + BitVec.ofNat 64 18296 →
      (P pl ex).CodeLoaded (runI iMainW3 s).mem → (runI iMainW3 s).sp = s.sp →
      Mono s.mem (runI iMainW3 s).mem → Reach cpu (P pl ex) (runI iMainW3 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainW3 dMainW3 gMainW3 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainW3 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW3Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW3`
(function offsets 0x620 to 0x638 of `chacha20_poly1305_open`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK10Kern.MainW3Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainW3 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainW3) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainW3 s) sym := T.run_agree run_eq.1 s

theorem out_x0 (s : State) : (runI iMainW3 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iMainW3 s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5] : List (BitVec 5))) :
    (runI iMainW3 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5, 21#5, 22#5, 23#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5))) :
    (runI iMainW3 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainW3 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 3#5))) ((s.regs.regs 0#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 16#64)) ^^^ (s.vregs.regs 8#5))) ((s.regs.regs 0#5) + 32#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 32#64)) ^^^ (s.vregs.regs 13#5))) ((s.regs.regs 0#5) + 48#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 48#64)) ^^^ (s.vregs.regs 18#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 3#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 8#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 13#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 18#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainW3Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW4Chain
/-! Generated by `gen.py`: segment `MainW4`, function offsets 0x654 to 0x66c of
`chacha20_poly1305_open` (text offsets 0x4794 to 0x47ac). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainW4 : Slice 18324 wMainW4 := by unfold Slice wMainW4; decide +kernel
theorem dMainW4 : wMainW4.map decode = iMainW4.map some := by decide +kernel
theorem gMainW4 : ∀ i ∈ iMainW4, Good i := by
  unfold iMainW4
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainW4 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iMainW4 s) → d 0#5 = 64 → d 1#5 = 64 → Q (runI iMainW4 s)) :
    chain Q iMainW4 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iMainW4 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 1#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainW4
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

theorem reachMainW4 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 18324) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 64)
    (hO : Wr s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iMainW4 s).status = .Running →
      (runI iMainW4 s).pc = pl.base + BitVec.ofNat 64 18348 →
      (P pl ex).CodeLoaded (runI iMainW4 s).mem → (runI iMainW4 s).sp = s.sp →
      Mono s.mem (runI iMainW4 s).mem → Reach cpu (P pl ex) (runI iMainW4 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainW4 dMainW4 gMainW4 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainW4 s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainW4Regs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainW4`
(function offsets 0x654 to 0x66c of `chacha20_poly1305_open`) in terms of the entry state `s`:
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

namespace AeadNoLeaksK10Kern.MainW4Seg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainW4 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainW4) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainW4 s) sym := T.run_agree run_eq.1 s

theorem out_x0 (s : State) : (runI iMainW4 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iMainW4 s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 64#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 64#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5] : List (BitVec 5))) :
    (runI iMainW4 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[20#5, 21#5, 22#5, 23#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5))) :
    (runI iMainW4 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainW4 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 4#5))) ((s.regs.regs 0#5) + 16#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 16#64)) ^^^ (s.vregs.regs 9#5))) ((s.regs.regs 0#5) + 32#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 32#64)) ^^^ (s.vregs.regs 14#5))) ((s.regs.regs 0#5) + 48#64) ((Memory.read128 s.mem ((s.regs.regs 1#5) + 48#64)) ^^^ (s.vregs.regs 19#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 (.w128 (.w128 (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 4#5))) (.add (.reg 0#5) 16#64) (.xor (.q .init (.add (.reg 1#5) 16#64)) (.v 9#5))) (.add (.reg 0#5) 32#64) (.xor (.q .init (.add (.reg 1#5) 32#64)) (.v 14#5))) (.add (.reg 0#5) 48#64) (.xor (.q .init (.add (.reg 1#5) 48#64)) (.v 19#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainW4Seg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Lanes
/-! # Four 32-bit lanes of a 128-bit vector register

`v4 a b c d` is the vector whose lane 0 (bits 0-31) is `a`, lane 1 `b`, lane 2 `c`, lane 3 `d`.
Each lemma below computes one of the semantics' AdvSIMD expressions (as written in
`Arm64.execInstWithSvc`) on `v4` arguments, lane by lane. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern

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

theorem v4_xor (a b c d e f g h : BitVec 32) :
    v4 a b c d ^^^ v4 e f g h = v4 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, getLsbD_v4]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp

theorem v4_not (a b c d : BitVec 32) : ~~~(v4 a b c d) = v4 (~~~a) (~~~b) (~~~c) (~~~d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_not, getLsbD_v4, hi, decide_true, Bool.true_and]
  by_cases h1 : i < 32
  · simp [h1]
  by_cases h2 : i < 64
  · simp [h1, h2, show i - 32 < 32 by omega]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show i - 64 < 32 by omega]
  · simp [h1, h2, h3, show i - 96 < 32 by omega]

theorem v4_zero : (0#128 : BitVec 128) = v4 0#32 0#32 0#32 0#32 := by decide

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

theorem sw_sub (a b : BitVec 32) : (a.setWidth 128 - b.setWidth 128).setWidth 32 = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 128)]
  omega

/-- `ADD Vd.4S, Vn.4S, Vm.4S`. -/
theorem add4s_v4 (a b c d e f g h : BitVec 32) :
    add4s (v4 a b c d) (v4 e f g h) = v4 (a + e) (b + f) (c + g) (d + h) := by
  unfold add4s; rw [zip32_eq]; simp [sw_add]

/-- `SUB Vd.4S, Vn.4S, Vm.4S`. -/
theorem sub4s_v4 (a b c d e f g h : BitVec 32) :
    sub4s (v4 a b c d) (v4 e f g h) = v4 (a - e) (b - f) (c - g) (d - h) := by
  unfold sub4s; rw [zip32_eq]; simp [sw_sub]

/-! ## Rotations: `REV32 .8H`, `USHR`+`SLI`, `TBL` with `.Lrol8` -/

theorem rotl16_eq (w : BitVec 32) :
    ((w &&& 65535#32) <<< 16 ||| w >>> 16 &&& 65535#32) = w.rotateLeft 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (65535#32) = BitVec.ofNat 32 (2^16-1) by decide]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_rotateLeft, hi]
  by_cases h : i < 16
  · simp [h, show (16 % 32) = 16 by rfl]
  · simp [h, show (16 % 32) = 16 by rfl, show i - 16 < 16 by omega]
    intro _; omega

theorem rev32h_eq (v : BitVec 128) :
    rev32h v = v4 ((lane32 0 v).rotateLeft 16) ((lane32 1 v).rotateLeft 16)
      ((lane32 2 v).rotateLeft 16) ((lane32 3 v).rotateLeft 16) := by
  simp [rev32h, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    rotl16_eq]
  rfl

theorem rev32h_v4 (a b c d : BitVec 32) :
    rev32h (v4 a b c d) = v4 (a.rotateLeft 16) (b.rotateLeft 16) (c.rotateLeft 16) (d.rotateLeft 16) := by
  rw [rev32h_eq]; simp

theorem tbl_rol8 (v : BitVec 128) :
    tbl1 v rol8C = v4 ((lane32 0 v).rotateLeft 8) ((lane32 1 v).rotateLeft 8)
      ((lane32 2 v).rotateLeft 8) ((lane32 3 v).rotateLeft 8) := by
  simp [tbl1, rol8C, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range']
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_v4, lane32, BitVec.getLsbD_rotateLeft,
    BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem tbl_rol8_v4 (a b c d : BitVec 32) :
    tbl1 (v4 a b c d) rol8C = v4 (a.rotateLeft 8) (b.rotateLeft 8) (c.rotateLeft 8) (d.rotateLeft 8) := by
  rw [tbl_rol8]; simp

theorem sw_ushr (a : BitVec 32) (k : Nat) : (a.setWidth 128 >>> k).setWidth 32 = a >>> k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : k + i < 32
  · simp [h, show k + i < 128 by omega]
  · rw [BitVec.getLsbD_of_ge a _ (by omega)]; simp

theorem ushr4s_v4 (k : Nat) (a b c d : BitVec 32) :
    ushr4s k (v4 a b c d) = v4 (a >>> k) (b >>> k) (c >>> k) (d >>> k) := by
  unfold ushr4s; rw [map32_eq]; simp [sw_ushr]

/-- The lane function of `SLI #k` at 32 bits. -/
theorem sw_sli (a e : BitVec 32) (k : Nat) (hk : k < 32) :
    ((e.setWidth 128 &&& ~~~((((1#128 <<< 32) - 1#128) <<< k) &&& ((1#128 <<< 32) - 1#128))) |||
      ((a.setWidth 128 <<< k &&& ((1#128 <<< 32) - 1#128)) &&&
        ((((1#128 <<< 32) - 1#128) <<< k) &&& ((1#128 <<< 32) - 1#128)))).setWidth 32 =
      (e &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k) := by
  rw [show ((1#128 <<< 32) - 1#128 : BitVec 128) = 4294967295#128 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (4294967295#128) = BitVec.ofNat 128 (2^32-1) by decide]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, show i < 128 by omega]
  by_cases h : i < k
  · simp [h]
  · simp [h, show i - k < 32 by omega, show i - k < 128 by omega]

theorem sli4s_v4 (k : Nat) (hk : k < 32) (a b c d e f g h : BitVec 32) :
    sli4s k (v4 a b c d) (v4 e f g h) =
      v4 ((e &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k))
        ((f &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (b <<< k))
        ((g &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (c <<< k))
        ((h &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (d <<< k)) := by
  unfold sli4s; rw [zip32_eq]; simp only [lane32_v4_0, lane32_v4_1, lane32_v4_2, lane32_v4_3]
  rw [sw_sli _ _ _ hk, sw_sli _ _ _ hk, sw_sli _ _ _ hk, sw_sli _ _ _ hk]

/-- `USHR t, x, #(32-k)` then `SLI t, x, #k` rotates each lane left by `k`. -/
theorem rot_of_sli (a : BitVec 32) (k : Nat) (hk : 0 < k ∧ k < 32) :
    ((a >>> (32 - k)) &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k) = a.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, BitVec.getLsbD_rotateLeft, hi,
    decide_true, Bool.true_and, Nat.mod_eq_of_lt hk.2]
  by_cases h : i < k
  · simp [h]
  · simp [h, show i - k < 32 by omega]

theorem rot12_v4 (a b c d : BitVec 32) :
    sli4s 12 (v4 a b c d) (ushr4s 20 (v4 a b c d)) =
      v4 (a.rotateLeft 12) (b.rotateLeft 12) (c.rotateLeft 12) (d.rotateLeft 12) := by
  rw [ushr4s_v4, sli4s_v4 12 (by omega)]
  simp only [show (20 : Nat) = 32 - 12 from rfl, rot_of_sli _ 12 ⟨by omega, by omega⟩]

theorem rot7_v4 (a b c d : BitVec 32) :
    sli4s 7 (v4 a b c d) (ushr4s 25 (v4 a b c d)) =
      v4 (a.rotateLeft 7) (b.rotateLeft 7) (c.rotateLeft 7) (d.rotateLeft 7) := by
  rw [ushr4s_v4, sli4s_v4 7 (by omega)]
  simp only [show (25 : Nat) = 32 - 7 from rfl, rot_of_sli _ 7 ⟨by omega, by omega⟩]

/-! ## `EXT` of a register with itself: lane rotations -/

theorem ext16_4 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 4 = v4 b c d a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem ext16_8 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 8 = v4 c d a b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem ext16_12 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 12 = v4 d a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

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

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.ChachaMath
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## The double round -/

/-- `inner_block` on sixteen named words: the four column rounds, then the four diagonal rounds. -/
theorem innerBlock_16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 32) :
    innerBlock [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] =
     (let c0 := quarterRound x0 x4 x8 x12
      let c1 := quarterRound x1 x5 x9 x13
      let c2 := quarterRound x2 x6 x10 x14
      let c3 := quarterRound x3 x7 x11 x15
      let d0 := quarterRound c0.1 c1.2.1 c2.2.2.1 c3.2.2.2
      let d1 := quarterRound c1.1 c2.2.1 c3.2.2.1 c0.2.2.2
      let d2 := quarterRound c2.1 c3.2.1 c0.2.2.1 c1.2.2.2
      let d3 := quarterRound c3.1 c0.2.1 c1.2.2.1 c2.2.2.2
      [d0.1, d1.1, d2.1, d3.1, d3.2.1, d0.2.1, d1.2.1, d2.2.1, d2.2.2.1, d3.2.2.1, d0.2.2.1,
       d1.2.2.1, d1.2.2.2, d2.2.2.2, d3.2.2.2, d0.2.2.2]) := by
  simp only [innerBlock, qround, List.getElem!_cons_succ, List.getElem!_cons_zero, List.set_cons_succ,
    List.set_cons_zero]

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

theorem qrH_v4 (sb sd : Nat) (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : BitVec 32) :
    qrH sb sd (v4 a0 a1 a2 a3) (v4 b0 b1 b2 b3) (v4 c0 c1 c2 c3) (v4 d0 d1 d2 d3) =
      (let q0 := quarterRound a0 b0 c0 d0
       let q1 := quarterRound a1 b1 c1 d1
       let q2 := quarterRound a2 b2 c2 d2
       let q3 := quarterRound a3 b3 c3 d3
       let B := v4 q0.2.1 q1.2.1 q2.2.1 q3.2.1
       let C := v4 q0.2.2.1 q1.2.2.1 q2.2.2.1 q3.2.2.1
       let D := v4 q0.2.2.2 q1.2.2.2 q2.2.2.2 q3.2.2.2
       (v4 q0.1 q1.1 q2.1 q3.1, ext16 B B sb, ext16 C C 8, ext16 D D sd)) := by
  simp only [qrH, quarterRound, add4s_v4, v4_xor, rev32h_v4, rot12_v4, rot7_v4, tbl_rol8_v4]

theorem dbl_h (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 32) :
    (let r := qrH 4 12 (v4 x0 x1 x2 x3) (v4 x4 x5 x6 x7) (v4 x8 x9 x10 x11) (v4 x12 x13 x14 x15)
     qrH 12 4 r.1 r.2.1 r.2.2.1 r.2.2.2) =
    (let y := innerBlock [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15]
     (v4 y[0]! y[1]! y[2]! y[3]!, v4 y[4]! y[5]! y[6]! y[7]!, v4 y[8]! y[9]! y[10]! y[11]!,
      v4 y[12]! y[13]! y[14]! y[15]!)) := by
  simp only [qrH_v4, ext16_4, ext16_8, ext16_12]
  simp only [innerBlock, qround, List.getElem!_cons_succ, List.getElem!_cons_zero, List.set_cons_succ,
    List.set_cons_zero]

theorem vdbl_ok (x0_0 x0_1 x0_2 x0_3 x0_4 x0_5 x0_6 x0_7 x0_8 x0_9 x0_10 x0_11 x0_12 x0_13 x0_14 x0_15 x1_0 x1_1 x1_2 x1_3 x1_4 x1_5 x1_6 x1_7 x1_8 x1_9 x1_10 x1_11 x1_12 x1_13 x1_14 x1_15 x2_0 x2_1 x2_2 x2_3 x2_4 x2_5 x2_6 x2_7 x2_8 x2_9 x2_10 x2_11 x2_12 x2_13 x2_14 x2_15 x3_0 x3_1 x3_2 x3_3 x3_4 x3_5 x3_6 x3_7 x3_8 x3_9 x3_10 x3_11 x3_12 x3_13 x3_14 x3_15 : BitVec 32) :
   vdbl [v4 x0_0 x1_0 x2_0 x3_0, v4 x0_1 x1_1 x2_1 x3_1, v4 x0_2 x1_2 x2_2 x3_2, v4 x0_3 x1_3 x2_3 x3_3, v4 x0_4 x1_4 x2_4 x3_4, v4 x0_5 x1_5 x2_5 x3_5, v4 x0_6 x1_6 x2_6 x3_6, v4 x0_7 x1_7 x2_7 x3_7, v4 x0_8 x1_8 x2_8 x3_8, v4 x0_9 x1_9 x2_9 x3_9, v4 x0_10 x1_10 x2_10 x3_10, v4 x0_11 x1_11 x2_11 x3_11, v4 x0_12 x1_12 x2_12 x3_12, v4 x0_13 x1_13 x2_13 x3_13, v4 x0_14 x1_14 x2_14 x3_14, v4 x0_15 x1_15 x2_15 x3_15] =
     (List.range 16).map (fun i => v4 (innerBlock [x0_0, x0_1, x0_2, x0_3, x0_4, x0_5, x0_6, x0_7, x0_8, x0_9, x0_10, x0_11, x0_12, x0_13, x0_14, x0_15])[i]! (innerBlock [x1_0, x1_1, x1_2, x1_3, x1_4, x1_5, x1_6, x1_7, x1_8, x1_9, x1_10, x1_11, x1_12, x1_13, x1_14, x1_15])[i]! (innerBlock [x2_0, x2_1, x2_2, x2_3, x2_4, x2_5, x2_6, x2_7, x2_8, x2_9, x2_10, x2_11, x2_12, x2_13, x2_14, x2_15])[i]! (innerBlock [x3_0, x3_1, x3_2, x3_3, x3_4, x3_5, x3_6, x3_7, x3_8, x3_9, x3_10, x3_11, x3_12, x3_13, x3_14, x3_15])[i]!) := by
  simp only [innerBlock_16]
  simp [vdbl, qr4, quarterRound, add4s_v4, v4_xor, rev32h_v4, rot12_v4, rot7_v4, tbl_rol8_v4, List.range, List.range.loop]

theorem dblH_rows (st : List (BitVec 32)) (h : st.length = 16) : dblH (rows st) = rows (innerBlock st) := by
  rw [list16_eta st h]
  exact dbl_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem dblH_iter (st : List (BitVec 32)) (h : st.length = 16) (k : Nat) :
    Nat.iterate dblH k (rows st) = rows (rounds k st) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rounds_succ, dblH_rows _ (by rw [rounds_length, h])]

theorem vdbl_cols (s0 s1 s2 s3 : List (BitVec 32)) (h0 : s0.length = 16) (h1 : s1.length = 16)
    (h2 : s2.length = 16) (h3 : s3.length = 16) :
    vdbl (cols s0 s1 s2 s3) = cols (innerBlock s0) (innerBlock s1) (innerBlock s2) (innerBlock s3) := by
  rw [list16_eta s0 h0, list16_eta s1 h1, list16_eta s2 h2, list16_eta s3 h3]
  simp only [cols, List.range, List.range.loop, List.map_cons, List.map_nil, List.getElem!_cons_succ,
    List.getElem!_cons_zero]
  have := vdbl_ok s0[0]! s0[1]! s0[2]! s0[3]! s0[4]! s0[5]! s0[6]! s0[7]! s0[8]! s0[9]! s0[10]! s0[11]!
    s0[12]! s0[13]! s0[14]! s0[15]! s1[0]! s1[1]! s1[2]! s1[3]! s1[4]! s1[5]! s1[6]! s1[7]! s1[8]! s1[9]!
    s1[10]! s1[11]! s1[12]! s1[13]! s1[14]! s1[15]! s2[0]! s2[1]! s2[2]! s2[3]! s2[4]! s2[5]! s2[6]!
    s2[7]! s2[8]! s2[9]! s2[10]! s2[11]! s2[12]! s2[13]! s2[14]! s2[15]! s3[0]! s3[1]! s3[2]! s3[3]!
    s3[4]! s3[5]! s3[6]! s3[7]! s3[8]! s3[9]! s3[10]! s3[11]! s3[12]! s3[13]! s3[14]! s3[15]!
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil] at this
  exact this

theorem vdbl_iter (s0 s1 s2 s3 : List (BitVec 32)) (h0 : s0.length = 16) (h1 : s1.length = 16)
    (h2 : s2.length = 16) (h3 : s3.length = 16) (k : Nat) :
    Nat.iterate vdbl k (cols s0 s1 s2 s3) = cols (rounds k s0) (rounds k s1) (rounds k s2) (rounds k s3) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rounds_succ, rounds_succ, rounds_succ, rounds_succ,
      vdbl_cols _ _ _ _ (by rw [rounds_length, h0]) (by rw [rounds_length, h1]) (by rw [rounds_length, h2])
        (by rw [rounds_length, h3])]

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.IoMem
/-! # The input and output buffers of the AEAD kernels mid-run

`ioMid b y j`: the buffers of `b` (in place or separate) after the kernel has written the first `j`
bytes of its output `y`. From `IoBuf.pre` (`j = 0`) to `IoBuf.post` (`j = n`), with the input still
readable from offset `j` (in place, the unwritten output bytes are the input's), and one 16-byte or
one 1-byte store advancing `j`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl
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

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.PolyMath
/-! # Poly1305 message accounting for the AEAD kernels

`accumulate` (RFC 8439's loop) over a message cut into 16-byte blocks, the AEAD's padded message,
and the final reduction modulo `2^130 - 5`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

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

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Within
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern.W

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK10Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1


theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (within_elim X)

end AeadNoLeaksK10Kern.W
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Frozen
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
set_option autoImplicit false
namespace AeadNoLeaksK10Kern.Frozen
open Arm64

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


/-! ## The other extension groups write no memory -/


/-! ## One v2 step keeps the code loaded -/

end AeadNoLeaksK10Kern.Frozen
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.SealMath
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-!
# Pure-math facts about the RFC 8439 reference functions, for the seal kernel

Lengths, the block structure of `chacha20Encrypt`, the Poly1305 loop `accumulate` on 16-aligned
pieces, the AEAD message `macData`, and the order in which the seal kernel hashes
`ct ++ ex ++ pad16 (ct ++ ex)`. `List.replicate n 0#8` plays the role of `zeros n`.
-/

namespace AeadNoLeaksK10OS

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

end AeadNoLeaksK10OS
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Lib
/-! # Shared pieces of the 64-byte and 16-byte tail loops of the open kernel (copied from q724's seal TailLib)

Facts from `Hyp` (placement, CPU bits, `KernelPre`, the buffers' layout, `sp` alignment), memory
permissions in the form the generated segments take (`Rd`, `Wr`), the values of loaded blocks
(`vbytes`, `umovL`), the ciphertext 16 bytes at a time, one Poly1305 block on the registers, and
the fetch of `poly_mul` at a text offset. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.L

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern AeadNoLeaksK10OS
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
  simp only [kernelOpenSpec] at h
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h
  refine ⟨h.1.1, ?_⟩
  have h2 := h.2
  unfold IoBuf.pre at h2
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h2
  exact h2.1

theorem n_le_o (hc : Hyp c) : c.n ≤ c.g.io.o.length := (pre hc).1.2.2.2.1

theorem n_lt (hc : Hyp c) : c.n < 2 ^ 38 := by
  have := (pre hc).1.2.2.2.2.2.2.1
  unfold Ctx.n; omega

theorem pt_length (c : Ctx) : c.pt.length = c.n := by
  unfold Ctx.pt Ctx.n; exact AeadNoLeaksK10OS.chacha20Encrypt_length _ _ _ _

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
theorem pt_chunk (c : Ctx) (k : Nat) (hk16 : k % 16 = 0) (hk : k + 16 ≤ c.n) :
    (c.pt.drop k).take 16 =
      xorBytes ((c.g.io.x.drop k).take 16) (((c.kb (1 + k / 64)).drop (k % 64)).take 16) := by
  have hb : k % 64 + 16 ≤ 64 := by omega
  have hk' : k = 64 * (k / 64) + k % 64 := by omega
  have h1 := AeadNoLeaksK10OS.chacha20Encrypt_block c.g.key 1#32 c.g.nonce c.g.io.x (k / 64)
    (by unfold Ctx.n at hk; omega)
  rw [kb_succ] at h1
  have e1 : (c.pt.drop k).take 16 = (((c.pt.drop (64 * (k / 64))).take 64).drop (k % 64)).take 16 := by
    rw [take16_of_take64 _ _ _ hb, ← hk']
  have e2 : (c.g.io.x.drop k).take 16 =
      (((c.g.io.x.drop (64 * (k / 64))).take 64).drop (k % 64)).take 16 := by
    rw [take16_of_take64 _ _ _ hb, ← hk']
  rw [e1, e2]
  unfold Ctx.pt
  rw [h1, AeadNoLeaksK10OS.xorBytes_chunk]

/-! ## One Poly1305 block on the registers -/

theorem accR_eq (r : BitVec 5 → BitVec 64) : accR r = acc3 (r 8#5) (r 9#5) (r 10#5) := rfl

/-! ## `poly_mul` fetched at a text offset -/

/-! ## Memory at the labels -/

section memk
variable {c : Ctx}

/-- The input from byte `k` on. -/
theorem inp_readable (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) :
    Readable m (c.g.io.inp + BitVec.ofNat 64 k) (c.g.io.x.drop k) :=
  ioMid_readable (pre hc).2 (by rw [pt_length]; exact hk) hm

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
    (w : BitVec 128) (hw : vbytes w = (c.pt.drop k).take 16) :
    m.canWrite (c.g.io.out + BitVec.ofNat 64 k) 16 = true ∧
      (m.write128 (c.g.io.out + BitVec.ofNat 64 k) w ⊨ c.memK (k + 16)) :=
  ioMid_write128 (by rw [pt_length]; exact hk) (by have := n_le_o hc; omega) hm w hw

end memk

end AeadNoLeaksK10O.L
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Hash
/-! # Shared steps: one `poly_mul` block at any text offset, 64-byte stores -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.H

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem ioMid_canWrite {b : IoBuf} {y : List (BitVec 8)} {j : Nat} {m : Memory} {F : SepProp}
    (hj : j ≤ y.length) (hjo : j ≤ b.o.length) (hs : m ⊨ ioMid b y j ∗ F) (i : Nat)
    (hi : i + 16 ≤ b.o.length) : m.canWrite (b.out + BitVec.ofNat 64 i) 16 = true := by
  have hl := ioMid_len b y j hj hjo
  unfold ioMid at hs
  cases hm : b.mode with
  | overlap => rw [hm] at hs; exact (sat_pure_sep.mp hs).1.elim
  | inPlace =>
    rw [hm] at hs
    exact (sat_write128 hs i (by omega) 0#128).1
  | separate ro =>
    rw [hm] at hs
    exact (sat_write128 (Satisfies.of_eq hs (by ac_rfl) :
      m ⊨ (b.out ↦ₛ (y.take j ++ b.o.drop j)) ∗ (bytesIn ro b.inp b.x ∗ F)) i (by omega) 0#128).1

section
variable {c : Ctx}

theorem memK_canWrite (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) (i : Nat)
    (hi : i + 16 ≤ c.n) : m.canWrite (c.g.io.out + BitVec.ofNat 64 i) 16 = true := by
  have ho := L.n_le_o hc
  exact ioMid_canWrite (by rw [L.pt_length]; exact hk) (by omega) hm i (by omega)

end

end AeadNoLeaksK10O.H
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.KMath
/-! # Open kernel: ChaCha20 initial states, row vectors, keystream rows (from q724's seal `MainMath`)

`stB c b`: the initial state of block `b`. The constant rows `sigmaV`, `keyV1`, `keyV2`, `ctrV` as
four lanes; a slot whose rows are `v4` of the words of `rounds 10 st + st` holds block `b`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.KM

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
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
  rw [← L.leBytesToNum_vbytes (v4 _ _ _ _), vbytes_v4, ser16 bs h]
  unfold ofLe
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := AeadNoLeaksK10Kern.leBytesToNum_lt bs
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

end AeadNoLeaksK10O.KM
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainMath
/-! # Open main loop: keystream slots and the feed-forward (`0x4c8–0x5bc`; q724's seal `MainFFOk`)

The feed-forward code is word for word the seal's (`0x7c8–0x8bc` there). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.ML

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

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

theorem ext16_v4z (a b c d : BitVec 32) :
    ext16 (v4 a b c d) (v4 0#32 0#32 0#32 0#32) 12 = v4 d 0#32 0#32 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem sub_not0 (x : BitVec 32) : x - ~~~0#32 = x + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ofNat_succ32 (a : Nat) : BitVec.ofNat 32 a + 1#32 = BitVec.ofNat 32 (a + 1) := by
  rw [BitVec.ofNat_add]

theorem dup5 : dup4s (((0x0005#16).zeroExtend 64) <<< 0) = v4 5#32 5#32 5#32 5#32 := by
  rw [dup4s_eq]; rfl

theorem ofNat_add5 (a : Nat) : BitVec.ofNat 32 a + 5#32 = BitVec.ofNat 32 (a + 5) := by
  rw [BitVec.ofNat_add]

theorem ff_ok (c : Ctx) (hk : c.g.key.length = 32) (hn : c.g.nonce.length = 12) (K : Nat) (s : State)
    (hv : vlist s = cols (rounds 10 (stB c (1 + K))) (rounds 10 (stB c (2 + K))) (rounds 10 (stB c (3 + K)))
      (rounds 10 (stB c (4 + K))))
    (hh : hrow s = rows (rounds 10 (stB c (5 + K))))
    (h24 : s.vregs.regs 24#5 = sigmaV)
    (h25 : s.vregs.regs 25#5 = v4 (BitVec.ofNat 32 (1 + K)) (BitVec.ofNat 32 (2 + K)) (BitVec.ofNat 32 (3 + K))
      (BitVec.ofNat 32 (4 + K)))
    (h28 : s.vregs.regs 28#5 = keyV1 c) (h29 : s.vregs.regs 29#5 = keyV2 c) (h30 : s.vregs.regs 30#5 = ctrV c) :
    (∀ j, j < 5 → SlotOk c (runI iMainFF s) j (1 + K + j)) ∧
      (runI iMainFF s).vregs.regs 25#5 = v4 (BitVec.ofNat 32 (1 + (K + 5))) (BitVec.ofNat 32 (2 + (K + 5)))
        (BitVec.ofNat 32 (3 + (K + 5))) (BitVec.ofNat 32 (4 + (K + 5))) := by
  rw [sigmaV_eq] at h24
  rw [keyV1_eq c hk] at h28
  rw [keyV2_eq c hk] at h29
  rw [ctrV_eq c hn] at h30
  simp only [vlist, cols, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq] at hv
  obtain ⟨e0, e1, e2, e3, e5, e6, e7, e8, e10, e11, e12, e13, e15, e16, e17, e18, -⟩ := hv
  simp only [hrow, rows, Prod.mk.injEq] at hh
  obtain ⟨e4, e9, e14, e19⟩ := hh
  refine ⟨?_, ?_⟩
  · intro j hj
    apply slot_of_rows
    intro r hr
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, show 1 + K + 1 = 2 + K by omega,
      show 1 + K + 2 = 3 + K by omega, show 1 + K + 3 = 4 + K by omega, show 1 + K + 4 = 5 + K by omega,
      MainFFSeg.out_v0, MainFFSeg.out_v1, MainFFSeg.out_v2, MainFFSeg.out_v3, MainFFSeg.out_v4,
      MainFFSeg.out_v5, MainFFSeg.out_v6, MainFFSeg.out_v7, MainFFSeg.out_v8, MainFFSeg.out_v9,
      MainFFSeg.out_v10, MainFFSeg.out_v11, MainFFSeg.out_v12, MainFFSeg.out_v13, MainFFSeg.out_v14,
      MainFFSeg.out_v15, MainFFSeg.out_v16, MainFFSeg.out_v17, MainFFSeg.out_v18, MainFFSeg.out_v19,
      e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
      h24, h25, h28, h29, h30, zip1s_v4, zip2s_v4, zip1d_v4, zip2d_v4, add4s_v4, v4_zero, v4_not, sub4s_v4,
      ext16_v4z, sub_not0, ofNat_succ32, stB_eq, List.getElem!_cons_succ, List.getElem!_cons_zero,
      BitVec.add_zero, show 4 + K + 1 = 5 + K by omega]
  · rw [MainFFSeg.out_v25, h25, dup5, add4s_v4, ofNat_add5, ofNat_add5, ofNat_add5, ofNat_add5]
    simp only [show 1 + K + 5 = 1 + (K + 5) by omega, show 2 + K + 5 = 2 + (K + 5) by omega,
      show 3 + K + 5 = 3 + (K + 5) by omega, show 4 + K + 5 = 4 + (K + 5) by omega]

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.O128Hash
/-! # At most 128 bytes: the whole 16-byte blocks of the rest of the input (`0x138c–0x140c`)

`cbz x4, 0xd80`; `ldp x11, x12, [x3], #16`, `poly_add`, `poly_mul`, `sub x4, x4, #1`, `b 0x138c`.
On entry `k ∈ {0, 64}` bytes are written and hashed; the loop hashes the `⌊(n - k)/16⌋` whole blocks
after them, then goes to the 16-byte store loop with all whole blocks of `x` hashed. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O.O128

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem pcq (b : BitVec 64) (a a' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 (0x4140 + a) + off = BitVec.ofNat 64 (0x4140 + a')) :
    b + BitVec.ofNat 64 (0x4140 + a) + off = b + BitVec.ofNat 64 (0x4140 + a') := by
  rw [BitVec.add_assoc, h]

theorem notin_sub {i : BitVec 5} {l l' : List (BitVec 5)} (hs : ∀ x ∈ l', x ∈ l) (h : i ∉ l) : i ∉ l' :=
  fun h' => h (hs _ h')

end AeadNoLeaksK10O.O128
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainInvs
/-! # Open main loop: the states inside one pass (after q724's seal `MainInvs`, `MainBlk`)

`Core c k s`: what a pass from `0x110` keeps. `Mid c k p s`: `x3` at input byte `p`, the first `p`
input bytes hashed. The rounds loop has two entries: `0x180` hashes one block and falls into
`0x1f8`, whose body (`MainA` with a block's `poly_add`, `poly_mul`, `MainB` with `subs x7`) returns to
`0x180` on `b.gt`, else `subs x6; b.ge 0x1f8`, else exits at `0x4c8`. `AInv` is the state at `0x1f8`
after `d` double rounds and `h` blocks of the pass; `Bod e6 e7` the double rounds left. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem poly_keep {c : Ctx} {msg : List (BitVec 8)} {s s' : State} (h : Poly c msg s)
    (hx : ∀ i : BitVec 5, (8 ≤ i.toNat ∧ i.toNat ≤ 10) ∨ i = 16#5 ∨ i = 17#5 → s'.regs.regs i = s.regs.regs i)
    (hv : s'.vregs.regs 27#5 = s.vregs.regs 27#5) : Poly c msg s' := by
  have e8 := hx 8#5 (by decide)
  have e9 := hx 9#5 (by decide)
  have e10 := hx 10#5 (by decide)
  have e16 := hx 16#5 (by decide)
  have e17 := hx 17#5 (by decide)
  refine ⟨?_, by rw [e16]; exact h.k16, by rw [e17]; exact h.k17, by rw [hv]; exact h.v27,
    by rw [e10]; exact h.a10, ?_⟩
  · unfold keyR; rw [e16, e17]; exact h.key
  · rw [L.accR_eq, e8, e9, e10, ← L.accR_eq]; exact h.acc

/-! ## The rounds loop -/

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainWrite
/-! # Open main loop: one 64-byte write (q724's seal `MainWrite`) (`ld1 {v20-v23}, [x1], #64`; xor with slot `j`;
`st1 {v20-v23}, [x0], #64`)

`WInv c k j r s`: before the `j`-th write of the pass at `k` (reference state `r` after `b.le`):
`x0, x1` at byte `k + 64 j`, the plaintext written up to there, the other registers as in `r`,
`v0–v19` as in `r`. `wstep` takes one write segment (given by its generated equations) to `j + 1`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem wr_out64 {c : Ctx} (hc : Hyp c) {m : Memory} {k : Nat} (hk : k + 64 ≤ c.n) (hm : m ⊨ c.memK k) :
    Wr m (c.g.io.out + BitVec.ofNat 64 k) 64 :=
  L.wr64 fun j hj => by rw [add_add_ofNat]; exact H.memK_canWrite hc (by omega) hm _ (by omega)

/-- Row `i` of a slot holding block `1 + q / 64`, xored with input bytes `[q + 16 i, q + 16 i + 16)`. -/
theorem chunkJ {c : Ctx} (hc : Hyp c) {m : Memory} {q : Nat} (V : Nat → BitVec 128) (hq64 : q % 64 = 0)
    (hq : q + 64 ≤ c.n) (hm : m ⊨ c.memK q)
    (hV : ∀ i, i < 4 → vbytes (V i) = ((c.kb (1 + q / 64)).drop (16 * i)).take 16) (i : Nat) (hi : i < 4) :
    vbytes (m.read128 (c.g.io.inp + BitVec.ofNat 64 q + BitVec.ofNat 64 (16 * i)) ^^^ V i) =
      (c.pt.drop (q + 16 * i)).take 16 := by
  rw [vbytes_xor, L.read_inp hc (by omega) hm _ (by omega), hV i hi,
    L.pt_chunk c _ (by omega) (by omega)]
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
  have hst0 := L.store16 hc (k := q) (by omega) hm _ w0
  have hst1 := L.store16 hc (k := q + 16) (by omega) hst0.2 _ w1
  have hst2 := L.store16 hc (k := q + 16 + 16) (by omega) hst1.2 _ (by
    rw [show q + 16 + 16 = q + 16 * 2 by omega]; exact w2)
  have hst3 := L.store16 hc (k := q + 16 + 16 + 16) (by omega) hst2.2 _ (by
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
  · simp only [baseVal]; rw [hW.x1]; exact L.rd_inp hc (by omega) hW.mem 64 hq
  · simp only [baseVal]; rw [hW.x0]; exact wr_out64 hc hq hW.mem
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

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainEnd
/-! # Open main loop: the end of a pass (`0x4c8–0x670`)

From the loop exit `XInv c k H`: the feed-forward (`MainFF`) puts blocks `1 + k/64 … 5 + k/64` in the
slots; three 64-byte writes (`MainW0`–`MainW2`); `sub x2, #192`, slot 3 moved to slot 0, `cmp x2, #64`
(`MainMv3`), `b.lt 0xd80` (the 64-byte loop at `k + 192`); the fourth write, `sub x2, #64`, slot 4 to
slot 0, `cmp x2, #64` (`MainMv4`), `b.lt 0xd80` (at `k + 256`); the fifth write, `sub x2, #64`
(`MainSub`) and `b 0x110` with `MainInv c (k + 320) false`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sBrLT3 : Slice 18268 [0x54003b2b#32] := by unfold Slice; decide +kernel
theorem sBrLT4 : Slice 18320 [0x5400398b#32] := by unfold Slice; decide +kernel
theorem sBrB : Slice 18352 [0x17fffea8#32] := by unfold Slice; decide +kernel

theorem fBrLT3 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 18268) = some (.bCond .LT 0x0000000000000764#64) :=
  fetch1 hP sBrLT3 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem fBrLT4 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 18320) = some (.bCond .LT 0x0000000000000730#64) :=
  fetch1 hP sBrLT4 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem fBrB {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 18352) = some (.b 0xfffffffffffffaa0#64) :=
  fetch1 hP sBrB (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem sub_c0 (a : Nat) (ha : a < 2 ^ 38) (h : 192 ≤ a) :
    BitVec.ofNat 64 a - (0x0c0#12).zeroExtend 64 = BitVec.ofNat 64 (a - 192) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [show ((0x0c0#12 : BitVec 12).zeroExtend 64).toNat = 192 by decide]
  omega

theorem sub_40 (a : Nat) (ha : a < 2 ^ 38) (h : 64 ≤ a) :
    BitVec.ofNat 64 a - (0x040#12).zeroExtend 64 = BitVec.ofNat 64 (a - 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [show ((0x040#12 : BitVec 12).zeroExtend 64).toNat = 64 by decide]
  omega

theorem lt64_cond (a : Nat) (ha : a < 2 ^ 38) :
    ConditionHolds .LT (AddWithCarry64 (BitVec.ofNat 64 a) (~~~((0x040#12).zeroExtend 64)) true).2 =
      decide (a < 64) := by
  rw [cond_lt, toInt_small _ (by simp only [BitVec.toNat_ofNat]; omega), toInt_small _ (by decide)]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega), show ((0x040#12 : BitVec 12).zeroExtend 64).toNat = 64 by decide]
  simp only [decide_eq_decide]
  omega

theorem notin_P {i : BitVec 5} (P : BitVec 5 → Prop) (hi : ¬ P i) (l : List (BitVec 5))
    (hl : ∀ x ∈ l, P x) : i ∉ l := fun hm => hi (hl i hm)

theorem fix_keepE {c : Ctx} {s s' : State} (F : Fix c s) (hrun : s'.status = .Running)
    (hcl : c.p.CodeLoaded s'.mem) (hsp : s'.sp = c.sp1)
    (hx : ∀ i : BitVec 5, KE i → s'.regs.regs i = s.regs.regs i)
    (h31 : s'.vregs.regs 31#5 = s.vregs.regs 31#5) : Fix c s' :=
  ⟨hrun, hcl, hsp, by rw [hx _ (by unfold KE; decide)]; exact F.x5,
    by rw [hx _ (by unfold KE; decide)]; exact F.x15,
    fun j h1 h2 => by rw [hx _ (by unfold KE; omega)]; exact F.cs j h1 h2, by rw [h31]; exact F.v31⟩

theorem poly_keepE {c : Ctx} {msg : List (BitVec 8)} {s s' : State} (h : Poly c msg s)
    (hx : ∀ i : BitVec 5, KE i → s'.regs.regs i = s.regs.regs i)
    (hv : s'.vregs.regs 27#5 = s.vregs.regs 27#5) : Poly c msg s' :=
  poly_keep h (fun i hi => hx i (by
    unfold KE; rcases hi with hi | rfl | rfl
    · omega
    · decide
    · decide)) hv

theorem ke_ne {i : BitVec 5} (h : KE i) (j : BitVec 5) (hj : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨
    j.toNat = 11) : i ≠ j := by
  rintro rfl; unfold KE at h; omega

/-- The end of a pass. -/
theorem pass_end_oai (c : Ctx) (hc : Hyp c) (h64 : KT64 c) {k H : Nat} (hk : k % 320 = 0)
    (hge : 192 ≤ c.n - k) (hkn : k ≤ c.n) (hH : H = min ((c.n - k) / 16) 20)
    (ih : ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
    (s : State) (hx : XInv c k H s) : Reach c.cpu c.p s c.Q := by
  have F := hx.core.fix
  have C := hx.core
  have hkey := (L.pre hc).1.2.1
  have hnon := (L.pre hc).1.2.2.1
  have hP := L.hP hc
  have hcpu := L.hcpu hc
  have hnl := L.n_lt hc
  have hk64 : k % 64 = 0 := by omega
  -- feed-forward
  have hvl : vlist s = cols (rounds 10 (stB c (1 + k / 64))) (rounds 10 (stB c (2 + k / 64)))
      (rounds 10 (stB c (3 + k / 64))) (rounds 10 (stB c (4 + k / 64))) := by
    rw [hx.vl]
    exact vdbl_iter _ _ _ _ (stB_length _ _) (stB_length _ _) (stB_length _ _) (stB_length _ _) 10
  have hhr : hrow s = rows (rounds 10 (stB c (5 + k / 64))) := by
    rw [hx.hr]; exact dblH_iter _ (stB_length _ _) 10
  have hff := ff_ok c hkey hnon (k / 64) s hvl hhr C.v24 C.v25 C.v28 C.v29 C.v30
  refine reachMainFF hP s _ F.run F.cl (by rw [hx.pc]; rfl) (L.al hc F.sp) ?_
  intro hrun1 hpc1 hcl1 hsp1 _
  have k1 : ∀ i : BitVec 5, KE i → (runI iMainFF s).regs.regs i = s.regs.regs i := fun i h =>
    MainFFSeg.x_keep s i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ke_ne h _ (by decide))
  have v1 : ∀ i : BitVec 5, 24 ≤ i.toNat → i ≠ 25#5 → (runI iMainFF s).vregs.regs i = s.vregs.regs i :=
    fun i h h' => MainFFSeg.v_keep s i (notin_P (fun x => x.toNat < 24 ∨ x = 25#5)
      (fun hh => hh.elim (fun a => by omega) h') _ (by decide))
  have m1 : (runI iMainFF s).mem = s.mem := MainFFSeg.out_mem s
  have x01 : ∀ i : BitVec 5, i ≠ 11#5 → (runI iMainFF s).regs.regs i = s.regs.regs i := fun i h =>
    MainFFSeg.x_keep s i (by simpa using h)
  generalize hs1 : runI iMainFF s = s1 at hrun1 hpc1 hcl1 hsp1 hff k1 v1 m1 x01
  have sp1 : s1.sp = c.sp1 := hsp1.trans F.sp
  have hW0 : WInv c k 0 s1 s1 :=
    ⟨hrun1, hcl1, sp1, fun _ _ _ => rfl, fun _ _ => rfl,
      by rw [x01 _ (by decide)]; exact C.x0, by rw [x01 _ (by decide)]; exact C.x1,
      by rw [m1]; exact C.mem⟩
  refine wstep hc (F := 18172) hk64 (by omega) (by omega) (hff.1 0 (by omega)) hW0
    (fun hI hO h => reachMainW0 hP s1 _ hW0.run hW0.cl hpc1 (L.al hc hW0.sp) hI hO
      (fun a b c' d _ => h a b c' d))
    (MainW0Seg.out_x0 s1) (MainW0Seg.out_x1 s1) (MainW0Seg.x_keep s1) (MainW0Seg.v_keep s1)
    (MainW0Seg.out_mem s1) ?_
  intro t1 hW1 hp1
  refine wstep hc (F := 18196) hk64 (by omega) (by omega) (hff.1 1 (by omega)) hW1
    (fun hI hO h => reachMainW1 hP t1 _ hW1.run hW1.cl hp1 (L.al hc hW1.sp) hI hO
      (fun a b c' d _ => h a b c' d))
    (MainW1Seg.out_x0 t1) (MainW1Seg.out_x1 t1) (MainW1Seg.x_keep t1) (MainW1Seg.v_keep t1)
    (MainW1Seg.out_mem t1) ?_
  intro t2 hW2 hp2
  refine wstep hc (F := 18220) hk64 (by omega) (by omega) (hff.1 2 (by omega)) hW2
    (fun hI hO h => reachMainW2 hP t2 _ hW2.run hW2.cl hp2 (L.al hc hW2.sp) hI hO
      (fun a b c' d _ => h a b c' d))
    (MainW2Seg.out_x0 t2) (MainW2Seg.out_x1 t2) (MainW2Seg.x_keep t2) (MainW2Seg.v_keep t2)
    (MainW2Seg.out_mem t2) ?_
  intro t3 hW3 hp3
  -- `sub x2, #192`, slot 3 to slot 0, `cmp x2, #64`
  refine reachMainMv3 hP t3 _ hW3.run hW3.cl hp3 (L.al hc hW3.sp) ?_
  intro hrun4 hpc4 hcl4 hsp4 _
  have x24 : (runI iMainMv3 t3).regs.regs 2#5 = BitVec.ofNat 64 (c.n - k - 192) := by
    rw [MainMv3Seg.out_x2, hW3.xk _ (by decide) (by decide), x01 _ (by decide), C.x2, sub_c0 _ (by omega) hge]
  have fl4 : ConditionHolds .LT (runI iMainMv3 t3).pstate = decide (c.n - k - 192 < 64) := by
    rw [MainMv3Seg.out_flags, hW3.xk _ (by decide) (by decide), x01 _ (by decide), C.x2, sub_c0 _ (by omega) hge,
      lt64_cond _ (by omega)]
  have k4 : ∀ i : BitVec 5, KE i → (runI iMainMv3 t3).regs.regs i = s.regs.regs i := fun i h => by
    rw [MainMv3Seg.x_keep _ _ (by simpa using ke_ne h 2#5 (by decide)),
      hW3.xk i (ke_ne h _ (by decide)) (ke_ne h _ (by decide)), k1 i h]
  have k4' : ∀ i : BitVec 5, i ≠ 2#5 → (runI iMainMv3 t3).regs.regs i = t3.regs.regs i := fun i h =>
    MainMv3Seg.x_keep _ _ (by simpa using h)
  have v4k : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5, 15#5, 20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      (runI iMainMv3 t3).vregs.regs i = s1.vregs.regs i := fun i h => by
    rw [MainMv3Seg.v_keep _ _ (O128.notin_sub (by decide) h), hW3.vk _ (O128.notin_sub (by decide) h)]
  have m4 : (runI iMainMv3 t3).mem = t3.mem := MainMv3Seg.out_mem t3
  have r4 : ∀ r, r < 4 → (runI iMainMv3 t3).vregs.regs (BitVec.ofNat 5 (5 * r)) =
      s1.vregs.regs (BitVec.ofNat 5 (5 * r + 3)) := by
    intro r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [show BitVec.ofNat 5 (5 * 0) = 0#5 from rfl, MainMv3Seg.out_v0, hW3.vk _ (by decide)]
    · rw [show BitVec.ofNat 5 (5 * 1) = 5#5 from rfl, MainMv3Seg.out_v5, hW3.vk _ (by decide)]
    · rw [show BitVec.ofNat 5 (5 * 2) = 10#5 from rfl, MainMv3Seg.out_v10, hW3.vk _ (by decide)]
    · rw [show BitVec.ofNat 5 (5 * 3) = 15#5 from rfl, MainMv3Seg.out_v15, hW3.vk _ (by decide)]
  generalize hs4 : runI iMainMv3 t3 = s4 at hrun4 hpc4 hcl4 hsp4 x24 fl4 k4 k4' v4k m4 r4
  have sp4 : s4.sp = c.sp1 := hsp4.trans hW3.sp
  have v31_4 : s4.vregs.regs 31#5 = s.vregs.regs 31#5 := by
    rw [v4k _ (by decide), v1 _ (by decide) (by decide)]
  have v27_4 : s4.vregs.regs 27#5 = s.vregs.regs 27#5 := by
    rw [v4k _ (by decide), v1 _ (by decide) (by decide)]
  have hpoly : ∀ s' : State, (∀ i : BitVec 5, KE i → s'.regs.regs i = s.regs.regs i) →
      s'.vregs.regs 27#5 = s.vregs.regs 27#5 → (c.n - k < 320 → Poly c c.xw s') := by
    intro s' hk' hv' hlt
    have e : k + 16 * H = 16 * (c.n / 16) := by
      have : (c.n - k) / 16 < 20 := by omega
      rw [hH, Nat.min_eq_left (by omega)]; omega
    have := poly_keepE hx.poly hk' hv'
    unfold Ctx.xw; rw [← e]; exact this
  refine reach_bcond hrun4 (by rw [hpc4]; exact fBrLT3 hP hcl4) ?_
  rw [fl4]
  by_cases hl3 : c.n - k - 192 < 64
  · -- the 64-byte loop at `k + 192`
    rw [decide_eq_true hl3, if_pos rfl]
    refine h64 (k + 192) _ ⟨fix_keepE F hrun4 hcl4 sp4 k4 v31_4, ?_, by omega, by omega, by omega, ?_, ?_, ?_,
      fun _ r hr => ?_, ?_, ?_⟩
    · show s4.pc + _ = _
      rw [hpc4]; unfold Ctx.pcAt; exact O128.pcq c.env.pl.base 0x61c 0xd80 _ (by decide)
    · show s4.regs.regs 0#5 = _
      rw [k4' _ (by decide), hW3.x0]
    · show s4.regs.regs 1#5 = _
      rw [k4' _ (by decide), hW3.x1]
    · show s4.regs.regs 2#5 = _
      rw [x24]; congr 1
    · show vbytes (s4.vregs.regs _) = _
      have hr' : r < 4 := by omega
      rw [r4 r hr', show (k + 192) % 64 = 0 by omega, show 1 + (k + 192) / 64 = 1 + k / 64 + 3 by omega,
        Nat.zero_add]
      exact hff.1 3 (by omega) r hr'
    · exact hpoly _ k4 v27_4 (by omega)
    · show s4.mem ⊨ _
      rw [m4]; exact hW3.mem
  rw [decide_eq_false hl3]
  simp only [Bool.false_eq_true, if_false]
  generalize hs5 : { s4 with pc := s4.pc + 4#64 } = s5
  have s5r : s5.regs.regs = s4.regs.regs := by rw [← hs5]
  have s5v : s5.vregs.regs = s4.vregs.regs := by rw [← hs5]
  have hW5 : WInv c k 3 s5 s5 :=
    ⟨by rw [← hs5]; exact hrun4, by rw [← hs5]; exact hcl4, by rw [← hs5]; exact sp4,
      fun _ _ _ => rfl, fun _ _ => rfl,
      by rw [s5r, k4' _ (by decide)]; exact hW3.x0, by rw [s5r, k4' _ (by decide)]; exact hW3.x1,
      by rw [← hs5]; show s4.mem ⊨ _; rw [m4]; exact hW3.mem⟩
  have hp5 : s5.pc = c.env.pl.base + BitVec.ofNat 64 18272 := by
    rw [← hs5]; show s4.pc + 4#64 = _; rw [hpc4, BitVec.add_assoc]; rfl
  have sl5 : ∀ j, 3 ≤ j → j < 5 → SlotOk c s5 j (1 + k / 64 + j) := fun j h3 h5 r hr => by
    rw [s5v, v4k _ (by
      intro hm
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;>
        rcases (show j = 3 ∨ j = 4 by omega) with rfl | rfl <;> revert hm <;> decide)]
    exact hff.1 j h5 r hr
  refine wstep hc (F := 18272) hk64 (by omega) (by omega) (sl5 3 le_rfl (by omega)) hW5
    (fun hI hO h => reachMainW3 hP s5 _ hW5.run hW5.cl hp5 (L.al hc hW5.sp) hI hO
      (fun a b c' d _ => h a b c' d))
    (MainW3Seg.out_x0 s5) (MainW3Seg.out_x1 s5) (MainW3Seg.x_keep s5) (MainW3Seg.v_keep s5)
    (MainW3Seg.out_mem s5) ?_
  intro t4 hW4 hp4
  -- `sub x2, #64`, slot 4 to slot 0, `cmp x2, #64`
  refine reachMainMv4 hP t4 _ hW4.run hW4.cl hp4 (L.al hc hW4.sp) ?_
  intro hrun6 hpc6 hcl6 hsp6 _
  have x26 : (runI iMainMv4 t4).regs.regs 2#5 = BitVec.ofNat 64 (c.n - k - 256) := by
    rw [MainMv4Seg.out_x2, hW4.xk _ (by decide) (by decide), s5r, x24, sub_40 _ (by omega) (by omega)]
    congr 1
  have fl6 : ConditionHolds .LT (runI iMainMv4 t4).pstate = decide (c.n - k - 256 < 64) := by
    rw [MainMv4Seg.out_flags, hW4.xk _ (by decide) (by decide), s5r, x24, sub_40 _ (by omega) (by omega),
      lt64_cond _ (by omega)]
    simp only [decide_eq_decide]; omega
  have k6 : ∀ i : BitVec 5, KE i → (runI iMainMv4 t4).regs.regs i = s.regs.regs i := fun i h => by
    rw [MainMv4Seg.x_keep _ _ (by simpa using ke_ne h 2#5 (by decide)),
      hW4.xk i (ke_ne h _ (by decide)) (ke_ne h _ (by decide)), s5r, k4 i h]
  have k6' : ∀ i : BitVec 5, i ≠ 2#5 → (runI iMainMv4 t4).regs.regs i = t4.regs.regs i := fun i h =>
    MainMv4Seg.x_keep _ _ (by simpa using h)
  have v6k : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5, 15#5, 20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) →
      (runI iMainMv4 t4).vregs.regs i = s5.vregs.regs i := fun i h => by
    rw [MainMv4Seg.v_keep _ _ (O128.notin_sub (by decide) h), hW4.vk _ (O128.notin_sub (by decide) h)]
  have m6 : (runI iMainMv4 t4).mem = t4.mem := MainMv4Seg.out_mem t4
  have r6 : ∀ r, r < 4 → (runI iMainMv4 t4).vregs.regs (BitVec.ofNat 5 (5 * r)) =
      s5.vregs.regs (BitVec.ofNat 5 (5 * r + 4)) := by
    intro r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [show BitVec.ofNat 5 (5 * 0) = 0#5 from rfl, MainMv4Seg.out_v0, hW4.vk _ (by decide)]
    · rw [show BitVec.ofNat 5 (5 * 1) = 5#5 from rfl, MainMv4Seg.out_v5, hW4.vk _ (by decide)]
    · rw [show BitVec.ofNat 5 (5 * 2) = 10#5 from rfl, MainMv4Seg.out_v10, hW4.vk _ (by decide)]
    · rw [show BitVec.ofNat 5 (5 * 3) = 15#5 from rfl, MainMv4Seg.out_v15, hW4.vk _ (by decide)]
  generalize hs6 : runI iMainMv4 t4 = s6 at hrun6 hpc6 hcl6 hsp6 x26 fl6 k6 k6' v6k m6 r6
  have sp6 : s6.sp = c.sp1 := hsp6.trans hW4.sp
  have v31_6 : s6.vregs.regs 31#5 = s.vregs.regs 31#5 := by
    rw [v6k _ (by decide), s5v, v4k _ (by decide), v1 _ (by decide) (by decide)]
  have v27_6 : s6.vregs.regs 27#5 = s.vregs.regs 27#5 := by
    rw [v6k _ (by decide), s5v, v4k _ (by decide), v1 _ (by decide) (by decide)]
  refine reach_bcond hrun6 (by rw [hpc6]; exact fBrLT4 hP hcl6) ?_
  rw [fl6]
  by_cases hl4 : c.n - k - 256 < 64
  · -- the 64-byte loop at `k + 256`
    rw [decide_eq_true hl4, if_pos rfl]
    refine h64 (k + 256) _ ⟨fix_keepE F hrun6 hcl6 sp6 k6 v31_6, ?_, by omega, by omega, by omega, ?_, ?_, ?_,
      fun _ r hr => ?_, ?_, ?_⟩
    · show s6.pc + _ = _
      rw [hpc6]; unfold Ctx.pcAt; exact O128.pcq c.env.pl.base 0x650 0xd80 _ (by decide)
    · show s6.regs.regs 0#5 = _
      rw [k6' _ (by decide), hW4.x0]
    · show s6.regs.regs 1#5 = _
      rw [k6' _ (by decide), hW4.x1]
    · show s6.regs.regs 2#5 = _
      rw [x26]; congr 1
    · show vbytes (s6.vregs.regs _) = _
      have hr' : r < 4 := by omega
      rw [r6 r hr', show (k + 256) % 64 = 0 by omega, show 1 + (k + 256) / 64 = 1 + k / 64 + 4 by omega,
        Nat.zero_add]
      exact sl5 4 (by omega) (by omega) r hr'
    · exact hpoly _ k6 v27_6 (by omega)
    · show s6.mem ⊨ _
      rw [m6]; exact hW4.mem
  rw [decide_eq_false hl4]
  simp only [Bool.false_eq_true, if_false]
  generalize hs7 : { s6 with pc := s6.pc + 4#64 } = s7
  have s7r : s7.regs.regs = s6.regs.regs := by rw [← hs7]
  have s7v : s7.vregs.regs = s6.vregs.regs := by rw [← hs7]
  have hW7 : WInv c k 4 s7 s7 :=
    ⟨by rw [← hs7]; exact hrun6, by rw [← hs7]; exact hcl6, by rw [← hs7]; exact sp6,
      fun _ _ _ => rfl, fun _ _ => rfl,
      by rw [s7r, k6' _ (by decide)]; exact hW4.x0, by rw [s7r, k6' _ (by decide)]; exact hW4.x1,
      by rw [← hs7]; show s6.mem ⊨ _; rw [m6]; exact hW4.mem⟩
  have hp7 : s7.pc = c.env.pl.base + BitVec.ofNat 64 18324 := by
    rw [← hs7]; show s6.pc + 4#64 = _; rw [hpc6, BitVec.add_assoc]; rfl
  have sl7 : SlotOk c s7 4 (1 + k / 64 + 4) := fun r hr => by
    rw [s7v, v6k _ (by
      have : ∀ r : Nat, r < 4 → BitVec.ofNat 5 (5 * r + 4) ∉
          ([0#5, 5#5, 10#5, 15#5, 20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) := by decide
      exact this r hr)]
    exact sl5 4 (by omega) (by omega) r hr
  refine wstep hc (F := 18324) hk64 (by omega) (by omega) sl7 hW7
    (fun hI hO h => reachMainW4 hP s7 _ hW7.run hW7.cl hp7 (L.al hc hW7.sp) hI hO
      (fun a b c' d _ => h a b c' d))
    (MainW4Seg.out_x0 s7) (MainW4Seg.out_x1 s7) (MainW4Seg.x_keep s7) (MainW4Seg.v_keep s7)
    (MainW4Seg.out_mem s7) ?_
  intro t5 hW8 hp8
  -- `sub x2, #64`; `b 0x110`
  refine reachMainSub hP t5 _ hW8.run hW8.cl hp8 (L.al hc hW8.sp) ?_
  intro hrun9 hpc9 hcl9 hsp9 _
  refine reach_b hrun9 (by rw [hpc9]; exact fBrB hP hcl9) ?_
  have k9 : ∀ i : BitVec 5, KE i → (runI iMainSub t5).regs.regs i = s.regs.regs i := fun i h => by
    rw [MainSubSeg.x_keep _ _ (by simpa using ke_ne h 2#5 (by decide)),
      hW8.xk i (ke_ne h _ (by decide)) (ke_ne h _ (by decide)), s7r, k6 i h]
  have k9' : ∀ i : BitVec 5, i ≠ 2#5 → (runI iMainSub t5).regs.regs i = t5.regs.regs i := fun i h =>
    MainSubSeg.x_keep _ _ (by simpa using h)
  have v9 : ∀ i : BitVec 5, 24 ≤ i.toNat → (runI iMainSub t5).vregs.regs i = s1.vregs.regs i := by
    intro i h
    have n8 : i ∉ ([0#5, 5#5, 10#5, 15#5, 20#5, 21#5, 22#5, 23#5] : List (BitVec 5)) :=
      notin_P (fun x => x.toNat < 24) (by omega) _ (by decide)
    rw [MainSubSeg.v_keep _ _ (by simp), hW8.vk _ (O128.notin_sub (by decide) n8), s7v, v6k _ n8, s5v, v4k _ n8]
  have v9' : ∀ i : BitVec 5, 24 ≤ i.toNat → i ≠ 25#5 → (runI iMainSub t5).vregs.regs i = s.vregs.regs i :=
    fun i h h' => by rw [v9 i h, v1 i h h']
  generalize hs9 : runI iMainSub t5 = s9 at hrun9 hpc9 hcl9 hsp9 k9 k9' v9 v9'
  have hH20 : H = 20 := by rw [hH]; omega
  refine ih _ ⟨fix_keepE F hrun9 hcl9 (by rw [hsp9]; exact hW8.sp) k9 (v9' _ (by decide) (by decide)),
    ?_, by omega, by omega, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s9.pc + _ = _
    rw [hpc9]; simp only [Bool.false_eq_true, if_false]; unfold Ctx.pcAt
    exact O128.pcq c.env.pl.base 0x670 0x110 _ (by decide)
  · show s9.regs.regs 0#5 = _
    rw [k9' _ (by decide), hW8.x0, show k + 64 * 5 = k + 320 by omega]
  · show s9.regs.regs 1#5 = _
    rw [k9' _ (by decide), hW8.x1, show k + 64 * 5 = k + 320 by omega]
  · show s9.regs.regs 2#5 = _
    rw [← hs9, MainSubSeg.out_x2, hW8.xk _ (by decide) (by decide), s7r, x26, sub_40 _ (by omega) (by omega)]
    congr 1
  · show s9.regs.regs 3#5 = _
    rw [k9 _ (by unfold KE; decide), hx.x3, hH20]
  · show s9.vregs.regs 24#5 = _
    rw [v9' _ (by decide) (by decide)]; exact C.v24
  · show s9.vregs.regs 25#5 = _
    rw [v9 _ (by decide), hff.2, show (k + 320) / 64 = k / 64 + 5 by omega]
  · show s9.vregs.regs 26#5 = _
    rw [v9' _ (by decide) (by decide)]; exact C.v26
  · show s9.vregs.regs 28#5 = _
    rw [v9' _ (by decide) (by decide)]; exact C.v28
  · show s9.vregs.regs 29#5 = _
    rw [v9' _ (by decide) (by decide)]; exact C.v29
  · show s9.vregs.regs 30#5 = _
    rw [v9' _ (by decide) (by decide)]; exact C.v30
  · show Poly c _ { s9 with pc := _ }
    rw [show k + 320 = k + 16 * H by omega]
    exact poly_keep (poly_keepE hx.poly k9 (v9' _ (by decide) (by decide))) (fun _ _ => rfl) rfl
  · show s9.mem ⊨ _
    rw [← hs9, MainSubSeg.out_mem]
    have := hW8.mem
    rwa [show k + 64 * 5 = k + 320 by omega] at this

end AeadNoLeaksK10O.ML
end

theorem solution : type_of% @AeadNoLeaksK10O.ML.pass_end_oai := @AeadNoLeaksK10O.ML.pass_end_oai
