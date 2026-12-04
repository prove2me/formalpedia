-- Prove2me | Definitions.hex_7c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsComplIsUnif
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsComplIsUnif
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:00:48.067139+00:00
-- url     : https://prove2.me/theorems/7cfecffa-5b35-5475-a366-b25f5980155f
-- title:
--   Exists Is Compl Is Unif
-- statement:
--   Definitions and structural lemmas for Exists Is Compl Is Unif, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsComplIsUnif.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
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
namespace GlobalTheory.AdicComplMatch
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
section
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
end
end GlobalTheory.AdicComplMatch


