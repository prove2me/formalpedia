-- Prove2me | Definitions.hex_f6.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_GammaOneEqProd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_GammaOneEqProd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:29:25.608152+00:00
-- url     : https://prove2.me/theorems/f611f48f-40e3-51c1-a104-219b603c8cd3
-- title:
--   Gamma One Eq Prod
-- statement:
--   Definitions and structural lemmas for Gamma One Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/GammaOneEqProd.lean

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.MainNotions.S.Cnt
namespace PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
variable {u : D.what₂.Word} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def fib (cs : ColSys X u what₂) (Λ : Submodule (𝓞 D.host.E) (VS D).V) : Finset cs.Cl :=
  Finset.univ.filter fun ρ => cs.lamOf ρ = Λ
def FibreBound : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), Formalism.L2.SG.RowsConc.ConcTie X Y →
    ∀ Λ ∈ Y.what₂ u, Gam1 Y.TR * wRow D (X.Fu u) Λ ≤ ((fib (Y.cs u) Λ).card : ℝ)
end PI.UnitaryDimensionFormula


