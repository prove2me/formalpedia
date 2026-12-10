-- Prove2me | Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
-- name    : Formalism_LocalToGlobal_Columns_ChainTwTopQ
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:47:14.305481+00:00
-- url     : https://prove2.me/theorems/cc088a9c-42db-551d-847f-465614184118
-- title:
--   Chain Tw Top Q
-- statement:
--   Definitions and structural lemmas for Chain Tw Top Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwTopQ.lean

import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section TwTopQ
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def twInit {n : ℕ} (x : Sp E n) : Sp E (n - 1) := fun i => x ⟨i.1, by have := i.2; omega⟩
def twSnoc {n : ℕ} (x' : Sp E (n - 1)) (t : E) : Sp E n := fun l => if h : l.1 < n - 1 then x' ⟨l.1, h⟩ else t
variable (P : HeightOneSpectrum (𝓞 E))
def twLastI {n : ℕ} (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩
end TwTopQ
end Formalism.L2.Col


