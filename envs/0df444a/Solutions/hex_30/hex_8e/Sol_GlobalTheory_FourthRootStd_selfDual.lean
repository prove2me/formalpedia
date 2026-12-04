-- Prove2me | solution 1 for GlobalTheory.FourthRootStd.selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:54:14.58762+00:00
-- url     : https://prove2.me/submissions/bbbc184a-5cc4-4ccc-ae56-45a954e34c89

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_05.hex_c9.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkChi
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Theorems.hex_4c.hex_b2.Thm_GlobalTheory_FourthRootStd_Adm_std
import Theorems.hex_56.hex_47.Thm_GlobalTheory_FourthRootStd_areaOK
import Theorems.hex_bb.hex_4e.Thm_GlobalTheory_FourthRootStd_Lat0
import Theorems.hex_48.hex_65.Thm_GlobalTheory_FourthRootStd_isomOK
import Theorems.hex_b5.hex_48.Thm_GlobalTheory_FourthRootStd_delta_ne_zero
import Theorems.hex_12.hex_5a.Thm_GlobalTheory_FourthRootStd_selfDual_La
import Theorems.hex_04.hex_7e.Thm_GlobalTheory_FourthRootStd_selfDual_image
import Theorems.hex_69.hex_29.Thm_GlobalTheory_FourthRootStd_reix_pow
import Theorems.hex_46.hex_95.Thm_GlobalTheory_FourthRootStd_reix_isom
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open GlobalTheory GlobalTheory.FourthRootStd
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (B : Base D cc δ)
namespace GlobalTheory.FourthRootStd
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    IsSelfDual (stdH B.L (Fin 4 × D.what₂.Tau))
      (imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM)) := by
  have h := selfDual_La hcc hδ (delta_ne_zero B) 2 2 _ _ (Adm_std D 2 2 even_two even_two)
  rw [show TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ) = _ from areaOK B, Lat0 D cc δ] at h
  have h2 := selfDual_image _ _ (reix D.what₂.Tau) (reix_isom B.L D.what₂.Tau) _ h
  rw [reix_pow] at h2
  exact selfDual_image _ _ B.gC (isomOK B) _ h2
end GlobalTheory.FourthRootStd
