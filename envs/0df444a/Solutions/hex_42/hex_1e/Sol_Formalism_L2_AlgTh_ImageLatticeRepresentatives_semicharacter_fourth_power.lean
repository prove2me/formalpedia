-- Prove2me | solution 1 for Formalism.L2.AlgTh.ImageLatticeRepresentatives.semicharacter_fourth_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:47:48.475027+00:00
-- url     : https://prove2.me/submissions/5c3d75cd-6363-4487-9af6-1a7c2f2c9c5b

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_cb.hex_d5.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_alternating_form_fourth_block
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.AlgTh.ImageLatticeRepresentatives
theorem _root_.solution (h : Matrix n n ℂ) {Λ : AddSubgroup (n → ℂ)} {α : (n → ℂ) → ℂ}
    (hα : IsSemiChar (matH h) Λ α) :
    IsSemiChar (matH (blk4 h)) (pow4 Λ) (fun x => ∏ a, α (slice a x)) := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · refine Finset.prod_induction _ (fun z => z = 1 ∨ z = -1) ?_ (Or.inl rfl) (fun a _ => hα.1 _ (hx a))
    rintro u v (rfl | rfl) (rfl | rfl) <;> simp
  · have e1 : ∀ a, α (slice a (x + y)) = α (slice a x) * α (slice a y) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (altE (matH h) (slice a x) (slice a y) : ℂ)) :=
      fun a => hα.2 _ (hx a) _ (hy a)
    simp only [e1, Finset.prod_mul_distrib]
    rw [alternating_form_fourth_block]
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
end Formalism.L2.AlgTh.ImageLatticeRepresentatives
