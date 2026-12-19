-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.AdelicLift.sl_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T17:20:17.069779+00:00
-- url     : https://prove2.me/submissions/40a5800b-a527-4a8a-a2ca-2bc2d171ee4b

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_29.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashUnnormalizedConstMul
import Definitions.hex_47.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertSlashRationalMatrixProperties
import Definitions.hex_fb.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_RationalGL2InfiniteFiniteFactor
import Definitions.hex_ff.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsAdelicLiftOfHilbertSystem
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fc.hex_0d.Thm_GlobalTheory_HilbertThetaSeries_SlashCocycle_slash_cocycle
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_4e.hex_05.Thm_GlobalTheory_T_hilbert_slash_rational_matrix_properties
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_aa.Thm_UpperTheory_V_Lev_Cmp_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.AdelicLift
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace GlobalTheory.HilbertThetaSeries.AdelicLift
theorem _root_.solution {k : ℕ} {Ψ : GL (Fin 2) (Af F) → Hn F → ℂ} (hΨ : Sys k Ψ) (h : GL (Fin 2) (InfinitePlace F → ℝ))
    (g : GL (Fin 2) (Af F)) (τ τ' : GL (Fin 2) F) (hτ : Pos (toInf τ * h)) (hτ' : Pos (toInf τ' * h)) :
    sl k (toInf τ * h) (Ψ (toFin τ * g)) = sl k (toInf τ' * h) (Ψ (toFin τ' * g)) := by
  have hinv : Pos (toInf τ' * h)⁻¹ := (SlashCocycle.slash_cocycle F k _ _ 0 hτ' hτ').2.1
  have hγ : Pos (toInf (τ * τ'⁻¹)) := by
    have e : toInf (τ * τ'⁻¹) = (toInf τ * h) * (toInf τ' * h)⁻¹ := by
      rw [map_mul, map_inv]; group
    rw [e]
    exact (SlashCocycle.slash_cocycle F k _ _ 0 hτ hinv).1
  have hTP : TP (τ * τ'⁻¹).val.det := ((GlobalTheory.T.hilbert_slash_rational_matrix_properties F k 0).2.1 _).1.1 hγ
  have e1 : toInf τ * h = toInf (τ * τ'⁻¹) * (toInf τ' * h) := by
    rw [map_mul, map_inv]; group
  have e2 : toFin τ * g = toFin (τ * τ'⁻¹) * (toFin τ' * g) := by
    rw [map_mul, map_inv]; group
  rw [e1, e2, (SlashCocycle.slash_cocycle F k _ _ _ hγ hτ').2.2.2.1, hΨ.left _ hTP]
end GlobalTheory.HilbertThetaSeries.AdelicLift
