-- Prove2me | Definitions.hex_91.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplSPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplSPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:33:28.408329+00:00
-- url     : https://prove2.me/theorems/919f3d43-10c8-4404-b2b4-a89c40c5e476
-- title:
--   Nc SSpl SPf
-- statement:
--   Definitions and structural lemmas for Nc SSpl SPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplSPf.lean

import Mathlib
import Definitions.hex_7c.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Polynomial
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.NcS.LT
namespace LtSplSPf
section CM
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end CM
section Quad
variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero E]
end Quad
section Tens
variable {F E : Type} [Field F] [Field E] [Algebra F E] {K : Type} [Field K] [Algebra F K]
def ev (φ : E →ₐ[F] K) : K ⊗[F] E →+* K :=
  (Algebra.TensorProduct.lift (AlgHom.id K K) φ (fun _ _ => Commute.all _ _)).toRingHom
end Tens
end LtSplSPf
end Formalism.L2.SG.Pf.NcS.LT


