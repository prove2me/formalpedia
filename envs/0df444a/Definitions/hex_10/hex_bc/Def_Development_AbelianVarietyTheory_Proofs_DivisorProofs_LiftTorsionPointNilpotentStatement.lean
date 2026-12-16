-- Prove2me | Definitions.hex_10.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTorsionPointNilpotentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTorsionPointNilpotentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:50:54.878663+00:00
-- url     : https://prove2.me/theorems/10bc492c-5e0a-5792-ae83-4b9269cfb174
-- title:
--   Lift Torsion Point Nilpotent Statement
-- statement:
--   Definitions and structural lemmas for Lift Torsion Point Nilpotent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftTorsionPointNilpotentStatement.lean

import Mathlib
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftTorsionPointNilpotent
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_4b.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_FiniteLocalLifts_SmLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory


