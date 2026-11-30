-- Prove2me | Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
-- name    : Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:52:44.157128+00:00
-- url     : https://prove2.me/theorems/5ea15fd8-abad-5426-a5c3-b0af6f91292e
-- title:
--   Incl Ad Injective
-- statement:
--   Definitions and structural lemmas for Incl Ad Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/InclAdInjective.lean

import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexNeZeroOfIsCompactOfRelOpen
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
section diag
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
end diag
end PositivityTheory.EqVol


