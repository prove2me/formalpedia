-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel.tieFrameOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:21.813037+00:00
-- url     : https://prove2.me/submissions/78efb214-e57a-4486-90a2-0f4440c8b033

import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_86.hex_84.Def_Formalism_GaussJetBounds_GaussJetProofs_OrbMul
import Definitions.hex_50.hex_5e.Def_Formalism_GaussJetBounds_GaussJetProofs_OneGauss
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_47.hex_d4.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_OneLetterJetKernel
import Theorems.hex_f9.hex_7a.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_hasSubst_CX
import Theorems.hex_04.hex_6d.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_hasSubst_pr
import Theorems.hex_6f.hex_c9.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetPairPoly_map_rename
import Theorems.hex_06.hex_9f.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_minorProd_hom
import Theorems.hex_6d.hex_59.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jetPairPoly_subst_CX
import Theorems.hex_c9.hex_5c.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_apply_at_zero_eq_jet_pair
import Theorems.hex_63.hex_c0.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_frIdx1_injective
import Theorems.hex_74.hex_63.Thm_Formalism_MainNotions_DIV_Bridge_OneLetterJetKernel_jet_map_minor_product
import Theorems.hex_eb.hex_b9.Thm_Formalism_DworkPowerSeriesWeights_OrbMul_norm_coeff_rename_le
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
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
theorem _root_.solution : TieFrameOne := by
  intro l _ N0 N1 nu hp Th ep0 B hep hyp I m
  classical
  set Pop := minorProd (fun (i : Fin N0) (b : Fin N1) =>
      (∑ a : Fin N0, MvPolynomial.C (MvPolynomial.X (i, a)) * MvPolynomial.X (a, b) :
        MvPolynomial (Fin N0 × Fin N1) (MvPolynomial (Fin N0 × Fin N0) ℂ_[l])))
    (fun c : Fin (nu.rowLen 0) => nu.colLen c) hp (fun c => ⇑(I default c)) with hPop
  have hhom : Pop.IsHomogeneous (∑ c : Fin (nu.rowLen 0), nu.colLen c) :=
    minorProd_hom _ (fun i b =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => MvPolynomial.isHomogeneous_C_mul_X _ _) _ _ _
  have hπ := hasSubst_pr N0 N1 (K := ℂ_[l])
  set ThF := MvPowerSeries.subst (fun w : V1 N0 N1 =>
    (MvPowerSeries.X w.2 : MvPowerSeries (Fin N0 × Fin N1) ℂ_[l])) Th with hThF
  have hcomp : MvPowerSeries.subst (fun v : ZMod 1 × Fin N0 × Fin N1 =>
      MvPowerSeries.C ep0 * (MvPowerSeries.X v.2 : MvPowerSeries (Fin N0 × Fin N1) ℂ_[l])) Th =
      MvPowerSeries.subst (fun x => MvPowerSeries.C ep0 *
        (MvPowerSeries.X x : MvPowerSeries (Fin N0 × Fin N1) ℂ_[l])) ThF := by
    rw [hThF, MvPowerSeries.subst_comp_subst_apply hπ (hasSubst_CX ep0)]
    congr 1
    funext v
    rw [MvPowerSeries.subst_X (hasSubst_CX ep0)]
  have hbound : ∀ n, ‖MvPolynomial.coeff n (jetPairPoly Pop ThF)‖ ≤ (l : ℝ) ^ (-B) := by
    intro n
    have h := hyp (fun c => ⇑(I default c)) n
    unfold frameJetOne at h
    rw [← hPop, hcomp, jetPairPoly_subst_CX Pop _ hhom, MvPolynomial.coeff_C_mul, norm_mul, norm_pow, hep,
      one_pow, one_mul] at h
    exact h
  have heq : product_zeroth_first_parts.applyAt0 N0 N1 l Th (product_zeroth_first_parts.Gxz N0 N1 (fun _ : ZMod 1 => nu) I) =
      MvPolynomial.rename (frIdx1 N0) (jetPairPoly Pop ThF) := by
    rw [apply_at_zero_eq_jet_pair, jet_map_minor_product, jetPairPoly_map_rename]
  rw [heq]
  exact OrbMul.norm_coeff_rename_le (frIdx1 N0) (frIdx1_injective N0) _ hbound m
end Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
