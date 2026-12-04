-- Prove2me | Definitions.hex_bf.hex_33.Def_Formalism_LocalToGlobal_Columns_XtLamGvSCongr
-- name    : Formalism_LocalToGlobal_Columns_XtLamGvSCongr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:39:32.737461+00:00
-- url     : https://prove2.me/theorems/bf33f9cf-2b5f-5b77-984d-f6d496953ad1
-- title:
--   Xt Lam Gv SCongr
-- statement:
--   Definitions and structural lemmas for Xt Lam Gv SCongr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XtLamGvSCongr.lean

import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_7d.hex_fd.Def_Formalism_LocalToGlobal_Columns_ChainInstS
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
section PhiS
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end PhiS
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Til
end Formalism.L2.Col


