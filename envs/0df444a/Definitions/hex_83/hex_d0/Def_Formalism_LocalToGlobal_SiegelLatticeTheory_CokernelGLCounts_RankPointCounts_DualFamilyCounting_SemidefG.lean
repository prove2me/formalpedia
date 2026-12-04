-- Prove2me | Definitions.hex_83.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SemidefG
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SemidefG
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:17:44.979153+00:00
-- url     : https://prove2.me/theorems/83d0319e-a0dd-5837-8605-fbe7d3fa2cc7
-- title:
--   Semidef G
-- statement:
--   Definitions and structural lemmas for Semidef G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SemidefG.lean

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_2d.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_WeightPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S
open Classical
namespace Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E) {r : ℕ}
variable {S}
variable (e y : Fin r → S.V) (z : S.V) (N : ℕ)
structure Dual : Prop where
  ee : ∀ a b, S.hT (e a) (e b) = 0
  yy : ∀ a b, S.hT (y a) (y b) = 0
  ey : ∀ a b, S.hT (e a) (y b) = if a = b then 1 else 0
  ez : ∀ a, S.hT (e a) z = 0
  yz : ∀ a, S.hT (y a) z = 0
  zz : S.hT z z = -(N : E)
def IsW (w : S.V) : Prop := (∀ a, S.hT (e a) w = 0) ∧ (∀ a, S.hT (y a) w = 0) ∧ S.hT z w = 0
variable {e y z N}
end Gen
end Formalism.L2.SG.Pf.Cnt.R1


