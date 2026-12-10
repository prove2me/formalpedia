-- Prove2me | Definitions.hex_41.hex_5b.Def_Formalism_LocalToGlobal_Columns_ChainTopTilQ
-- name    : Formalism_LocalToGlobal_Columns_ChainTopTilQ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T10:00:51.778298+00:00
-- url     : https://prove2.me/theorems/415bba1c-84b9-506f-9ed9-086b03046fdb
-- title:
--   Chain Top Til Q
-- statement:
--   Definitions and structural lemmas for Chain Top Til Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopTilQ.lean

import Definitions.hex_a0.hex_84.Def_Formalism_LocalToGlobal_Columns_XiTopTilRefHolds
import Definitions.hex_8b.hex_e8.Def_Formalism_LocalToGlobal_Columns_ChainTwFrA
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Gen
section Fin
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end Fin
end Formalism.L2.Col


