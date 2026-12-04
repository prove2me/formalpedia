-- Prove2me | Definitions.hex_0a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAtTypeAndOrd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:16:42.025678+00:00
-- url     : https://prove2.me/theorems/0a91b243-4224-58c6-96e2-26a3fb846d98
-- title:
--   Exists At Type And Ord
-- statement:
--   Definitions and structural lemmas for Exists At Type And Ord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsAtTypeAndOrd.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAddChar
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.AtTypeExists
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
section Compl
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
end Compl
end GlobalTheory.AtTypeExists


