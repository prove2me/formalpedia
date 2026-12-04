-- Prove2me | Definitions.hex_72.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedNormalForms
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedNormalForms
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:32:34.822829+00:00
-- url     : https://prove2.me/theorems/7260b5c0-bd05-5bb6-8c76-e1639d4eb8ed
-- title:
--   Twisted Normal Forms
-- statement:
--   Definitions and structural lemmas for Twisted Normal Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistedNormalForms.lean

import Mathlib
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IdxMatNF
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ToLinNfMatEqSumNfGen
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeSandwichOfLatticeNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV
noncomputable section
namespace GlobalTheory.Proof.TwistedNormalForms
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm GlobalTheory.QNormal
section Lattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Lattice
end GlobalTheory.Proof.TwistedNormalForms


