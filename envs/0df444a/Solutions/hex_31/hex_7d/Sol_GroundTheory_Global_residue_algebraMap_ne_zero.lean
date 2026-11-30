-- Prove2me | solution 1 for GroundTheory.Global.residue_algebraMap_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:07:11.699809+00:00
-- url     : https://prove2.me/submissions/a4aa0279-3ee6-4b33-8d45-1ac1b7f9db09

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction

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
theorem _root_.solution {a : R} (ha : a ∉ v.asIdeal) :
    residue (v.valuationSubringAtPrime F) (algebraMap R (v.valuationSubringAtPrime F) a) ≠ 0 := by
  rw [ne_eq, residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff _ v.asIdeal]
  exact ha
end GroundTheory.Global
