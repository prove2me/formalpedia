-- Prove2me | Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:28:05.207176+00:00
-- url     : https://prove2.me/theorems/2caaffcb-a3f8-5a4d-8d88-add62d426316
-- title:
--   PCls Tie Loc
-- statement:
--   Definitions and structural lemmas for PCls Tie Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieLoc.lean

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
section Tens
variable {F E : Type} [Field F] [CommRing E] [Algebra F E]
end Tens
def trT (F E R : Type) [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] : E ⊗[F] R →ₗ[F] R :=
  TensorProduct.lift ((LinearMap.mul F R).comp ((Algebra.linearMap F R).comp (Algebra.trace F E)))
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


