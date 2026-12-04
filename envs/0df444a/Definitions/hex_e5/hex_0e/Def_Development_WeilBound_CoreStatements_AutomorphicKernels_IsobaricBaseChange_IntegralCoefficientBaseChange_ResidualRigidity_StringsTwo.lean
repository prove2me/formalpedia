-- Prove2me | Definitions.hex_e5.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_StringsTwo
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_StringsTwo
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T20:50:33.55115+00:00
-- url     : https://prove2.me/theorems/e50e2347-e65a-5e5e-b311-c77b087658fa
-- title:
--   Strings Two
-- statement:
--   Definitions and structural lemmas for Strings Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/ResidualRigidity/StringsTwo.lean

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.DiscSpec
namespace GlobalTheory.Rigid
def strings {X ι : Type} [Fintype ι] (p : ι → X) (d : ι → ℕ) : Multiset (X × ℝ) :=
  ∑ i, (Finset.univ : Finset (Fin (d i))).val.map fun k => (p i, spehExp (d i) k)
end GlobalTheory.Rigid


