-- Prove2me | Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:10:07.452801+00:00
-- url     : https://prove2.me/theorems/1d234ffb-ae4e-5e9c-b752-d830a4fc9b4c
-- title:
--   Stabilizer Mass Quotient
-- statement:
--   Definitions and structural lemmas for Stabilizer Mass Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabilizerMassQuotient.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Formalism.L2.SG.Pf.StabilizerMassQuotient
variable (Γ : Type*) [Group Γ]
def mass (A : Type*) [MulAction Γ A] : ℝ≥0∞ :=
  ∑' o : Quotient (MulAction.orbitRel Γ A), ((Nat.card (MulAction.stabilizer Γ o.out) : ℝ≥0∞))⁻¹
variable {Γ}
section Fibre
variable {A B : Type*} [MulAction Γ A] [MulAction Γ B] (f : A → B)
  (hf : ∀ (g : Γ) (a : A), f (g • a) = g • f a)
include hf in

@[reducible] def fibAct (b : B) : MulAction (MulAction.stabilizer Γ b) {a : A // f a = b} where
  smul s a := ⟨(s : Γ) • a.1, by rw [hf, a.2]; exact s.2⟩
  one_smul a := Subtype.ext (one_smul Γ a.1)
  mul_smul s t a := Subtype.ext (mul_smul (s : Γ) (t : Γ) a.1)
include hf in

def qmap : Quotient (MulAction.orbitRel Γ A) → Quotient (MulAction.orbitRel Γ B) :=
  Quotient.map' f fun a a' ⟨g, hg⟩ => ⟨g, by
    have hg' : g • a' = a := hg
    show g • f a' = f a
    rw [← hf, hg']⟩
theorem qmap_mk (a : A) : qmap f hf (Quotient.mk _ a) = Quotient.mk (MulAction.orbitRel Γ B) (f a) := rfl
include hf in

def stabEquiv (b : B) (x : {a : A // f a = b}) :
    (letI := fibAct f hf b; MulAction.stabilizer (MulAction.stabilizer Γ b) x) ≃ MulAction.stabilizer Γ x.1 := by
  letI := fibAct f hf b
  exact
    { toFun := fun s => ⟨(s.1 : Γ), by
        have h := s.2
        rw [MulAction.mem_stabilizer_iff] at h ⊢
        exact congrArg Subtype.val h⟩
      invFun := fun g => ⟨⟨g.1, by
        rw [MulAction.mem_stabilizer_iff]
        have h := MulAction.mem_stabilizer_iff.1 g.2
        have h2 := congrArg f h
        rw [hf, x.2] at h2
        exact h2⟩, by
          rw [MulAction.mem_stabilizer_iff]
          apply Subtype.ext
          exact (MulAction.mem_stabilizer_iff.1 g.2)⟩
      left_inv := fun s => rfl
      right_inv := fun g => rfl }
include hf in

def orbEquiv (oB : Quotient (MulAction.orbitRel Γ B)) :
    (letI := fibAct f hf oB.out; Quotient (MulAction.orbitRel (MulAction.stabilizer Γ oB.out) {a : A // f a = oB.out})) ≃
      ↥(qmap f hf ⁻¹' {oB}) := by
  letI := fibAct f hf oB.out
  refine Equiv.ofBijective (Quotient.lift (fun x => ⟨Quotient.mk _ x.1, ?_⟩) ?_) ⟨?_, ?_⟩
  · show Quotient.mk _ (f x.1) = oB
    rw [x.2]; exact Quotient.out_eq oB
  · rintro x y ⟨s, hs⟩
    apply Subtype.ext
    exact Quotient.sound ⟨(s : Γ), congrArg Subtype.val hs⟩
  · intro X Y hXY
    induction X using Quotient.inductionOn with | h x => ?_
    induction Y using Quotient.inductionOn with | h y => ?_
    have h := congrArg Subtype.val hXY
    obtain ⟨g, hg⟩ := Quotient.exact h
    have hg' : g • y.1 = x.1 := hg
    have hgb : g • oB.out = oB.out := by
      have h2 := congrArg f hg'
      rw [hf, y.2, x.2] at h2
      exact h2
    exact Quotient.sound ⟨⟨g, hgb⟩, Subtype.ext hg'⟩
  · rintro ⟨oA, hoA⟩
    have hoA' : qmap f hf oA = oB := hoA
    have h1 : Quotient.mk (MulAction.orbitRel Γ B) (f oA.out) = Quotient.mk _ oB.out := by
      rw [← qmap_mk f hf, Quotient.out_eq, hoA', Quotient.out_eq]
    obtain ⟨g, hg⟩ := Quotient.exact h1
    have hg' : g • oB.out = f oA.out := hg
    refine ⟨Quotient.mk _ ⟨g⁻¹ • oA.out, by rw [hf, ← hg', inv_smul_smul]⟩, ?_⟩
    apply Subtype.ext
    show Quotient.mk _ (g⁻¹ • oA.out) = oA
    exact (Quotient.sound ⟨g⁻¹, rfl⟩ : Quotient.mk (MulAction.orbitRel Γ A) (g⁻¹ • oA.out) =
      Quotient.mk _ oA.out).trans (Quotient.out_eq oA)
end Fibre
section Sub
variable {Y : Type*} [MulAction Γ Y]
@[reducible] def subAct (X : Set Y) (hX : ∀ (g : Γ) y, y ∈ X → g • y ∈ X) : MulAction Γ X where
  smul g y := ⟨g • y.1, hX g y.1 y.2⟩
  one_smul y := Subtype.ext (one_smul Γ y.1)
  mul_smul g h y := Subtype.ext (mul_smul g h y.1)
def subStab (X : Set Y) (hX : ∀ (g : Γ) y, y ∈ X → g • y ∈ X) (y : X) :
    (letI := subAct X hX; MulAction.stabilizer Γ y) ≃ MulAction.stabilizer Γ y.1 := by
  letI := subAct X hX
  exact
    { toFun := fun g => ⟨g.1, by
        have h := MulAction.mem_stabilizer_iff.1 g.2
        exact MulAction.mem_stabilizer_iff.2 (congrArg Subtype.val h)⟩
      invFun := fun g => ⟨g.1, by
        rw [MulAction.mem_stabilizer_iff]
        exact Subtype.ext (MulAction.mem_stabilizer_iff.1 g.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
end Sub
section Pair
variable {Y : Type*} [MulAction Γ Y]
end Pair
section Local
variable {T : Type*} [MulAction Γ T]
end Local
end Formalism.L2.SG.Pf.StabilizerMassQuotient


