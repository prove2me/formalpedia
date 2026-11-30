-- Prove2me | solution 1 for Formalism.L2.SG.Pf.weil_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:43.35016+00:00
-- url     : https://prove2.me/submissions/88454462-3dad-40cd-aff3-6e004fe582ac

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Theorems.hex_af.hex_18.Thm_Formalism_L2_SG_Pf_sinf_mul
import Theorems.hex_bc.hex_b0.Thm_Formalism_L2_SG_Pf_ninf_sinf
import Theorems.hex_9a.hex_fb.Thm_Formalism_L2_SG_Pf_wt_ne_top
import Theorems.hex_85.hex_83.Thm_Formalism_L2_SG_Pf_wt_left
import Theorems.hex_c3.hex_f3.Thm_Formalism_L2_SG_Pf_wt_meas
import Theorems.hex_19.hex_49.Thm_Formalism_L2_SG_Pf_ae_NH
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hSG : SGroup X u) (hWI : WuNormInv X u) (hWM : WeightMeas X u)
    (a : X.B.I.Ginf → ℝ≥0∞) (ha : Measurable a) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hBint : ∀ x, ∫⁻ p, a (p.1 * p.2 * x) ∂((X.muN u).prod (X.muH u)) ≤ B) :
    ∫⁻ x, wt X u x * a x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) ≤ (∫⁻ x, wt X u x ∂(X.nuQ u)) * B := by
  have hweil := X.nuQ_weil u (fun x => wt X u x * a x) ((wt_meas X u hWM).mul ha)
  rw [hweil, ← lintegral_mul_const' _ _ hB]
  refine lintegral_mono fun x => ?_
  refine (lintegral_map_le (fun s => wt X u (s * x) * a (s * x)) (fun p : X.B.I.Ginf × X.B.I.Ginf => p.1 * p.2)).trans ?_
  have hae2 : ∀ᵐ p ∂((X.muN u).prod (X.muH u)),
      wt X u (p.1 * p.2 * x) * a (p.1 * p.2 * x) = wt X u x * a (p.1 * p.2 * x) := by
    filter_upwards [ae_NH X u] with p hp
    have hs : p.1 * p.2 ∈ X.SinfU u := sinf_mul X u hSG (ninf_sinf X u hp.1) (hinf_le_sinf X u p.2 hp.2)
    rw [wt_left X u hSG hWI hs]
  rw [lintegral_congr_ae hae2, lintegral_const_mul' _ _ (wt_ne_top X u x)]
  exact mul_le_mul' le_rfl (hBint x)
end Formalism.L2.SG.Pf
