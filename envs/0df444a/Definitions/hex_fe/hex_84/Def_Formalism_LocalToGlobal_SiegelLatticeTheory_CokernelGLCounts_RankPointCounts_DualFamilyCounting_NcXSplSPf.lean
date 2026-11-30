-- Prove2me | Definitions.hex_fe.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplSPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplSPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:35:51.511847+00:00
-- url     : https://prove2.me/theorems/fe84611b-9e4a-4c87-9584-3d5faa861a8a
-- title:
--   Nc XSpl SPf
-- statement:
--   Definitions and structural lemmas for Nc XSpl SPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXSplSPf.lean

import Mathlib
import Definitions.hex_35.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXSplS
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
namespace Formalism.L2.SG.Pf.NcX.LT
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
end Formalism.L2.SG.Pf.NcX.LT


