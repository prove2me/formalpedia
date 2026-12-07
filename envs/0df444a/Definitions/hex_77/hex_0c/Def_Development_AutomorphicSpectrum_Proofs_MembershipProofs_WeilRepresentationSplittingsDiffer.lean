-- Prove2me | Definitions.hex_77.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationSplittingsDiffer
-- name    : Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationSplittingsDiffer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:30.795324+00:00
-- url     : https://prove2.me/theorems/770c3dad-ba26-5aa5-a5a9-5ce96753c43e
-- title:
--   Weil Representation Splittings Differ
-- statement:
--   Definitions and structural lemmas for Weil Representation Splittings Differ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/WeilRepresentationSplittingsDiffer.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_05.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivarianceStatement
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct SchwartzMap Classical
namespace GlobalTheory.CompanionTheory.SplitRatio
variable (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ]
end GlobalTheory.CompanionTheory.SplitRatio


