-- Prove2me | solution 1 for GroundTheory.Global.isElliptic_map_valuationSubringAtPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:06.364306+00:00
-- url     : https://prove2.me/submissions/4f1820b9-f7e9-491a-8bfc-38b7d5aaa095

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Theorems.hex_31.hex_7d.Thm_GroundTheory_Global_residue_algebraMap_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {F : Type*} [Field F] [Algebra R F]
  [IsFractionRing R F] (v : HeightOneSpectrum R)
namespace GroundTheory.Global
theorem _root_.solution (W : WeierstrassCurve R) (hΔ : W.Δ ∉ v.asIdeal) :
    (W.map (algebraMap R (v.valuationSubringAtPrime F))).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
  by_contra hu
  apply residue_algebraMap_ne_zero v (F := F) hΔ
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  exact hu
end GroundTheory.Global
