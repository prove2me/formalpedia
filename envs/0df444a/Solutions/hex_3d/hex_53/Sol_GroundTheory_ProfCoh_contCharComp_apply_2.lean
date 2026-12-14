-- Prove2me | solution 2 for GroundTheory.ProfCoh.contCharComp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:31:26.257413+00:00
-- url     : https://prove2.me/submissions/6dd0564d-5a93-4a15-8822-d097615782ac

import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_c9.hex_94.Def_GroundTheory_ProfiniteCohomology_KummerBasic
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Mathlib
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_53.hex_a6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
theorem solution (χ : Additive G →ₜ+ QZ) (φ : H →* G) (hφ : Continuous φ) (x : H) :
    contCharComp χ φ hφ (Additive.ofMul x) = χ (Additive.ofMul (φ x)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold contCharComp; try unfold Additive.ofMul; first | fun_prop | continuity | measurability | simp_all | aesop)
