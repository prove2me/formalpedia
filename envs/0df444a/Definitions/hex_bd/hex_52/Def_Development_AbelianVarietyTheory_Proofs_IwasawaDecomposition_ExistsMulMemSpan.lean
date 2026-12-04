-- Prove2me | Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:46:58.54699+00:00
-- url     : https://prove2.me/theorems/bd5231ce-1027-5afa-87e6-01ecdd5b82e2
-- title:
--   Exists Mul Mem Span
-- statement:
--   Definitions and structural lemmas for Exists Mul Mem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMulMemSpan.lean

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
noncomputable section
namespace GlobalTheory.Mem.Col2.LevLaws
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Gen
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
end GlobalTheory.Mem.Col2.LevLaws


