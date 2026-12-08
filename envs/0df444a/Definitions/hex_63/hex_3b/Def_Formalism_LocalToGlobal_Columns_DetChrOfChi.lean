-- Prove2me | Definitions.hex_63.hex_3b.Def_Formalism_LocalToGlobal_Columns_DetChrOfChi
-- name    : Formalism_LocalToGlobal_Columns_DetChrOfChi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T00:13:33.998628+00:00
-- url     : https://prove2.me/theorems/633b9419-b0fb-5b7f-87b6-fbef2b4b250f
-- title:
--   Det Chr Of Chi
-- statement:
--   Definitions and structural lemmas for Det Chr Of Chi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DetChrOfChi.lean

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_01.hex_fe.Def_Formalism_LocalToGlobal_Columns_DetChrOf
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions
namespace Formalism.L2.Col
namespace DetChrOf
section Pull
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field K]
def chiPull (σ : E →ₐ[F] E) (c : Formalism.L2.DIV.Chr F E K) : Formalism.L2.DIV.Chr F E K := c.comp (Formalism.L2.DIV.h90 σ)
end Pull
section Comparison₂
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
end Comparison₂
section Amb
open Formalism.L2.Ker
variable {D : D7} {X : Fields} (s : Seam D X)
end Amb
end DetChrOf
end Formalism.L2.Col


