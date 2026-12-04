-- Prove2me | solution 1 for GlobalTheory.OffOp.finFn_update_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:02:43.784483+00:00
-- url     : https://prove2.me/submissions/6272fb3b-2c03-4210-9843-7dc55fb76b9e

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConvolutionFiniteAdelicPureTensorEqLocalConvolut
import Definitions.hex_82.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorOperatorEqOffPlaceMulAtPlace
import Theorems.hex_a3.hex_e1.Thm_GlobalTheory_OffOp_isFinFamily_update
import Theorems.hex_19.hex_a9.Thm_GlobalTheory_OffOp_finite_mulSupport
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6d.hex_6e.Thm_GlobalTheory_AutMult_IsRestrTensor_finite_mulSupport
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OffOp
variable {D : D7}
namespace GlobalTheory.OffOp
theorem _root_.solution {V : HSp D} {ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ}
    (hff : IsFinFamily D.sp.cm.sig V.gram (frameLat V) ff) (u : HeightOneSpectrum (𝓞 D.host.F))
    {f : GLoc D.sp.cm.sig V.gram u → ℂ} (hf : f ∈ CcLoc D.sp.cm.sig V.gram u) (h : GfC V) (a : Gv V u)
    (hh : finLoc V u h = 1) :
    finFn V (Function.update ff u f) (h * locFin V u a) =
      finFn V (Function.update ff u (unitLoc D.sp.cm.sig V.gram (frameLat V) u)) h * f a := by
  have hu : unitLoc D.sp.cm.sig V.gram (frameLat V) u ∈ CcLoc D.sp.cm.sig V.gram u := unitLoc_mem u
  have m1 := finite_mulSupport (isFinFamily_update hff u hf) (h * locFin V u a)
  have m2 := finite_mulSupport (isFinFamily_update hff u hu) h
  have hfin : ∀ (ff' : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ) (g : GfC V),
      finFn V ff' g = ∏ᶠ v, ff' v (finLoc V v g) := fun _ _ => rfl
  have hloc : ∀ v, finLoc V v (locFin V u a) = proj D.sp.cm.sig V.gram v (emb D.sp.cm.sig V.gram u a) :=
    fun _ => rfl
  rw [hfin, hfin, ← mul_finprod_cond_ne u m1, ← mul_finprod_cond_ne u m2]
  have hoff : (∏ᶠ (v) (_ : v ≠ u), Function.update ff u f v (finLoc V v (h * locFin V u a))) =
      ∏ᶠ (v) (_ : v ≠ u), Function.update ff u (unitLoc D.sp.cm.sig V.gram (frameLat V) u) v (finLoc V v h) := by
    refine finprod_congr fun v => finprod_congr fun hv => ?_
    rw [Function.update_of_ne hv, Function.update_of_ne hv, map_mul, hloc, proj_emb_ne D.sp.cm.sig V.gram hv, mul_one]
  rw [hoff, Function.update_self, Function.update_self, map_mul, hh, hloc, proj_emb_self, one_mul]
  have h1 : unitLoc D.sp.cm.sig V.gram (frameLat V) u 1 = 1 :=
    (Set.indicator_of_mem (one_mem _) 1).trans rfl
  rw [h1, one_mul, mul_comm]
end GlobalTheory.OffOp
