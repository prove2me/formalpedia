-- Prove2me | Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
-- name    : GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:51.859274+00:00
-- url     : https://prove2.me/theorems/314c1260-4419-5a13-81a3-f98be949a04f
-- title:
--   Hecke Theorem FE
-- statement:
--   Definitions and structural lemmas for Hecke Theorem FE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremFE.lean

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Theorems.hex_56.hex_de.Thm_GroundTheory_Global_HeckeCharacter_exists_ofFinite_toFractionalIdeal_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
def completedLFunction (s : ℂ) : ℂ :=
  ((π : ℂ) ^ nrComplexPlaces K)⁻¹ * (χ.discrNormConductor : ℂ) ^ (s / 2) *
    tateZeta χ.testFunction χ s
def conductorDifferentIdele : (FiniteAdeleRing (𝓞 K) K)ˣ :=
  χ.exists_ofFinite_toFractionalIdeal_eq.choose
def rootNumber : ℂ :=
  χ.fourierConst χ.conductorDifferentIdele * (χ.toIdele (ofFinite χ.conductorDifferentIdele) : ℂ) *
    (χ.discrNormConductor : ℂ) ^ (1 / 2 : ℂ)
end HeckeCharacter
end
end GroundTheory.Global


