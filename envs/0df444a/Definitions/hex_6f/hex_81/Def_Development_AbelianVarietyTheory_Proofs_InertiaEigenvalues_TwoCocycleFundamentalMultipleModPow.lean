-- Prove2me | Definitions.hex_6f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoCocycleFundamentalMultipleModPow
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoCocycleFundamentalMultipleModPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:00:53.252674+00:00
-- url     : https://prove2.me/theorems/6f81060b-dcaa-570b-942f-15a615a4dc00
-- title:
--   Two Cocycle Fundamental Multiple Mod Pow
-- statement:
--   Definitions and structural lemmas for Two Cocycle Fundamental Multiple Mod Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwoCocycleFundamentalMultipleModPow.lean

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.LocDualInt
namespace GlobalTheory.UnifSpan
open GlobalTheory.TateTop
end GlobalTheory.UnifSpan


