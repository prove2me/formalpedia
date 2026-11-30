-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.tieFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:36:35.659585+00:00
-- url     : https://prove2.me/submissions/d950c57a-0150-4fc1-86d9-1fc52720febb

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_d1.hex_b1.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_applyAt0_eq_jet
import Theorems.hex_6f.hex_c9.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetPairPoly_map_rename
import Theorems.hex_06.hex_9f.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_minorProd_hom
import Theorems.hex_6d.hex_59.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetPairPoly_subst_CX
import Theorems.hex_31.hex_b7.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_frIdx_injective
import Theorems.hex_e2.hex_23.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_psi_Gxz
import Theorems.hex_eb.hex_b9.Thm_Formalism_DworkPowerSeriesWeights_OrbMul_norm_coeff_rename_le
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
namespace Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
theorem _root_.solution : TieFrame := by
  intro l _ d N0 N1 _ nu hp Th ep B hep hyp I m
  classical
  set Pop := ∏ s : ZMod d, minorProd
    (fun (i : Fin N0) (b : Fin N1) =>
      (∑ a : Fin N0, MvPolynomial.C (MvPolynomial.X (s, i, a)) * MvPolynomial.X (s, a, b) :
        MvPolynomial (ZV d N0 N1) (MvPolynomial (ZMod d × Fin N0 × Fin N0) ℂ_[l])))
    (fun c : Fin ((nu s).rowLen 0) => (nu s).colLen c) (hp s) (fun c => ⇑(I s c)) with hPop
  have hhom : Pop.IsHomogeneous (∑ s : ZMod d, ∑ c : Fin ((nu s).rowLen 0), (nu s).colLen c) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun s _ => minorProd_hom _ (fun i b =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => MvPolynomial.isHomogeneous_C_mul_X _ _) _ _ _
  have hbound : ∀ n, ‖MvPolynomial.coeff n (jetPairPoly Pop Th)‖ ≤ (l : ℝ) ^ (-B) := by
    intro n
    have h := hyp (fun s c => ⇑(I s c)) n
    unfold frameJet at h
    rw [← hPop, jetPairPoly_subst_CX Pop _ hhom, MvPolynomial.coeff_C_mul, norm_mul, norm_pow, hep,
      one_pow, one_mul] at h
    exact h
  have heq : product_zeroth_first_parts.applyAt0 N0 N1 l Th (product_zeroth_first_parts.Gxz N0 N1 nu I) = MvPolynomial.rename frIdx (jetPairPoly Pop Th) := by
    rw [applyAt0_eq_jet, psi_Gxz, jetPairPoly_map_rename]
  rw [heq]
  exact OrbMul.norm_coeff_rename_le frIdx frIdx_injective _ hbound m
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
