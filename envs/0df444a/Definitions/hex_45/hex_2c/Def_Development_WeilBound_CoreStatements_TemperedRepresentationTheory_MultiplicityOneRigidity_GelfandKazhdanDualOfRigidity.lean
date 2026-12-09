-- Prove2me | Definitions.hex_45.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MultiplicityOneRigidity_GelfandKazhdanDualOfRigidity
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MultiplicityOneRigidity_GelfandKazhdanDualOfRigidity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T17:51:27.823518+00:00
-- url     : https://prove2.me/theorems/452c0982-70d7-5055-9f85-f218e0723991
-- title:
--   Gelfand Kazhdan Dual Of Rigidity
-- statement:
--   Definitions and structural lemmas for Gelfand Kazhdan Dual Of Rigidity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MultiplicityOneRigidity/GelfandKazhdanDualOfRigidity.lean

import Mathlib
import Definitions.hex_08.hex_bc.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_GelfandKazhdanDualOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC PositivityTheory.PRW.GKD
open scoped InnerProductSpace
namespace PositivityTheory.JMult1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end PositivityTheory.JMult1
end


