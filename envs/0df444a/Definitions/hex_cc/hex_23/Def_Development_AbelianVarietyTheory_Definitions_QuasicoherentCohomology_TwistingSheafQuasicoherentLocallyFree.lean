-- Prove2me | Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
-- name    : Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:59:49.090265+00:00
-- url     : https://prove2.me/theorems/cc235688-4f95-44e1-b039-79fcfce41d4c
-- title:
--   Twisting Sheaf Quasicoherent Locally Free
-- statement:
--   Definitions and structural lemmas for Twisting Sheaf Quasicoherent Locally Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/TwistingSheafQuasicoherentLocallyFree.lean

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.LB.SheafModel
variable {X : Scheme.{0}} {L : LB X}
section ProjectiveLine
open GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] [IsDomain R]
def genericPt : PSpace R 1 :=
  (⟨⊥, Ideal.isPrime_bot, fun h => by
    have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ∈ (⊥ : Ideal (MvPolynomial (Fin 2) R)) :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (X_mem R 1 0))
    exact X_ne_zero _ (Ideal.mem_bot.1 this)⟩ : ProjectiveSpectrum (grading R 1))
abbrev negOne : LB (PSpace R 1) :=
  twoChart (chart R 1 0) (chart R 1 1) ((O1 R 1).g (0 : Fin 2) (1 : Fin 2))⁻¹
end ProjectiveLine
end GlobalTheory.LB.SheafModel


