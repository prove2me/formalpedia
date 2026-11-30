-- Prove2me | solution 1 for GlobalTheory.IdemModTwo.tmul_mul_cA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:59:52.432453+00:00
-- url     : https://prove2.me/submissions/f365b8b7-5a87-45c7-bb18-6f1cbdf0755b

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Theorems.hex_e2.hex_64.Thm_GlobalTheory_IdemModTwo_tmul_algebraMap_eq
import Theorems.hex_d4.hex_49.Thm_GlobalTheory_IdemModTwo_fj_eq
import Theorems.hex_1e.hex_f2.Thm_GlobalTheory_IdemModTwo_cA_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
namespace GlobalTheory.IdemModTwo
theorem _root_.solution (w : D.host.E) (t : D.host.F) (h : w * star w = algebraMap D.host.F D.host.E t) :
    (pairA D.host.F 0 1 ⊗ₜ[D.host.F] w : Formalism.L2.Theta.AE D) * cA D (pairA D.host.F 0 1 ⊗ₜ[D.host.F] w) =
      fj D (algebraMap D.host.F (Af D.host.F) t) := by
  rw [cA_tmul, Algebra.TensorProduct.tmul_mul_tmul, h, tmul_algebraMap_eq, fj_eq]
  congr 1
  exact Prod.ext (by show _ * ((0 : Ainf D.host.F) * 0) = 0; rw [mul_zero, mul_zero])
    (by show _ * ((1 : Af D.host.F) * 1) = _; rw [mul_one, mul_one]; rfl)
end GlobalTheory.IdemModTwo
