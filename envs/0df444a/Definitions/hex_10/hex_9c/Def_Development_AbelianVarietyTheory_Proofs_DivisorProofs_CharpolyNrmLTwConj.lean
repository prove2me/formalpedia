-- Prove2me | Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T02:48:09.32519+00:00
-- url     : https://prove2.me/theorems/109c0892-08de-59b8-8481-111bb8f084b8
-- title:
--   Charpoly Nrm LTw Conj
-- statement:
--   Definitions and structural lemmas for Charpoly Nrm LTw Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyNrmLTwConj.lean

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
noncomputable section
namespace GlobalTheory.BCT.StTw2Add
section Generic
variable {G : Type} [Group G]
variable [TopologicalSpace G]
variable {G₁ G₂ : Type} [Group G₁] [Group G₂]
end Generic
section Local
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end Local
end GlobalTheory.BCT.StTw2Add


