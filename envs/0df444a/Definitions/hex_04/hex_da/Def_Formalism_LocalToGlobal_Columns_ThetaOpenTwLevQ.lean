-- Prove2me | Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
-- name    : Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T04:48:58.184684+00:00
-- url     : https://prove2.me/theorems/04daf641-43e6-55fc-b72b-d823c4c09118
-- title:
--   Theta Open Tw Lev Q
-- statement:
--   Definitions and structural lemmas for Theta Open Tw Lev Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ThetaOpenTwLevQ.lean

import Definitions.hex_81.hex_68.Def_Formalism_LocalToGlobal_Columns_QthConjClose
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Tw
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end Tw
end Formalism.L2.Col


