-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.cay_icay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:32:08.9626+00:00
-- url     : https://prove2.me/submissions/4d6a00ef-4e2b-4c3b-810f-af17e2c1e82a

import Mathlib
import Definitions.hex_ba.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseSteps
import Definitions.hex_be.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseRat
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_61.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictLat
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseFin
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB PIW.AdelClassFin
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [CommRing K] [StarRing K] [Invertible (2 : K)]
variable {J J' : Matrix ι ι K}
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution {N : ℕ} {M : Matrix ι ι K} (hT : ((⅟2 : K) • (M - 1)) ^ N = 0)
    (hZ : ((⅟2 : K) • icay N M) ^ N = 0) : cay N (icay N M) = M := by
  set A : Matrix ι ι K := (⅟2 : K) • (M - 1) with hA
  set G := geo N (-A) with hG
  have hAN : (-A) ^ N = 0 := by rw [neg_pow, hT, mul_zero]
  have hAG : (1 + A) * G = 1 := by
    have := mul_neg_geom_sum (-A) N
    rw [sub_neg_eq_add, hAN, sub_zero] at this
    exact this
  have hZ2 : (⅟2 : K) • icay N M = A * G := by rw [icay, Matrix.smul_mul]
  have h1 : 1 - A * G = G := by
    have e : (1 + A) * G = G + A * G := by rw [Matrix.add_mul, Matrix.one_mul]
    rw [e] at hAG
    rw [← hAG]; abel
  have hgeo : (1 - (⅟2 : K) • icay N M) * geo N ((⅟2 : K) • icay N M) = 1 := by
    rw [geo, mul_neg_geom_sum, hZ, sub_zero]
  rw [hZ2, h1] at hgeo
  have hg : geo N ((⅟2 : K) • icay N M) = 1 + A := by
    calc geo N ((⅟2 : K) • icay N M) = (1 + A) * G * geo N ((⅟2 : K) • icay N M) := by rw [hAG, Matrix.one_mul]
      _ = 1 + A := by rw [Matrix.mul_assoc, hZ2, hgeo, Matrix.mul_one]
  have hGA : G * (1 + A) = 1 := by
    have := geom_sum_mul_neg (-A) N
    rw [sub_neg_eq_add, hAN, sub_zero] at this
    exact this
  unfold cay
  rw [hg, icay, ← hG, Matrix.mul_assoc, hGA, Matrix.mul_one]
  abel
end Formalism.L2.SG.Pf.SlabNDensePf
