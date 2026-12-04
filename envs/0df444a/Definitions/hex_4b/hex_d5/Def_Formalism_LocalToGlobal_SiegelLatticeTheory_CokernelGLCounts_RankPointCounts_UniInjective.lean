-- Prove2me | Definitions.hex_4b.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UniInjective
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UniInjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:52:33.378879+00:00
-- url     : https://prove2.me/theorems/4bd5ad99-65f9-54c4-8a0f-0785443d3722
-- title:
--   Uni Injective
-- statement:
--   Definitions and structural lemmas for Uni Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/UniInjective.lean

import Mathlib
import Definitions.hex_c2.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOneCOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.NGCut.SplitEmbedding
namespace Formalism.L2.SG.NGCut.StabilizerCovolume
section Uni
variable {P : Type} [Fintype P] (ht : P → ℕ)
def IsUni (A : (P → ℂ) →ₗ[ℂ] (P → ℂ)) : Prop :=
  ∀ (x x' : P → ℂ) p, (∀ q, ht q < ht p → x q = x' q) → A x p - x p = A x' p - x' p
end Uni
end Formalism.L2.SG.NGCut.StabilizerCovolume


