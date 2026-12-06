-- Prove2me | solution 1 for GlobalTheory.ThetaSchurBdd.isTheta_star_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:44:08.605134+00:00
-- url     : https://prove2.me/submissions/1db67e45-cf40-4321-8539-2284957c84b6

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPair
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Theorems.hex_71.hex_95.Thm_GlobalTheory_ThetaSchur_mul_star_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaSchurBdd
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (hψ : IsStdChar D ψ (-1)) {g h f : WO S T → ℂ} (hg : IsThetaFunO ψ S T g)
    (hh : IsThetaFunO ψ S T h) (hf : IsThetaFunO ψ S T f) :
    IsThetaFunO ψ S T (fun x => star (g x) * h x * f x) := by
  exact {
    quasi γ w := by
      rw [hg.quasi, hh.quasi, hf.quasi, star_mul']
      linear_combination (star (g w) * h w * f w * ψ (-(symplOH S T (ratW T S γ) w))) *
        GlobalTheory.ThetaSchur.mul_star_psi hψ (-(symplOH S T (ratW T S γ) w))
    level := by
      obtain ⟨U1, o1, h1⟩ := hg.level
      obtain ⟨U2, o2, h2⟩ := hh.level
      obtain ⟨U3, o3, h3⟩ := hf.level
      refine ⟨U1 ⊓ U2 ⊓ U3, (o1.inter o2).inter o3, fun u hu hfin => ?_⟩
      funext x
      have e1 := congrFun (h1 u hu.1.1 hfin) x
      have e2 := congrFun (h2 u hu.1.2 hfin) x
      have e3 := congrFun (h3 u hu.2 hfin) x
      simp only [heisO] at e1 e2 e3 ⊢
      have hs := GlobalTheory.ThetaSchur.mul_star_psi hψ (symplOH S T x u)
      rw [← e1, ← e2, ← e3, star_mul']
      linear_combination (-(ψ (symplOH S T x u) * (star (g (x + u)) * h (x + u) * f (x + u)))) * hs
    cont := (hg.cont.star.mul hh.cont).mul hf.cont
    smooth k L hL hL0 w := by
      have hs : ContDiff ℝ ∞ (fun t => star (g (w + L t))) :=
        Complex.conjCLE.contDiff.comp (hg.smooth k L hL hL0 w)
      exact ContDiff.mul (ContDiff.mul hs (hh.smooth k L hL hL0 w)) (hf.smooth k L hL hL0 w) }
