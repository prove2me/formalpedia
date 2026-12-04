-- Prove2me | Definitions.hex_10.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinS
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinS
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:48:20.736434+00:00
-- url     : https://prove2.me/theorems/103e3255-fcae-59d8-81ff-ddbd3714eb3e
-- title:
--   Rows Join S
-- statement:
--   Definitions and structural lemmas for Rows Join S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RowsJoinS.lean

import Mathlib
import Definitions.hex_e9.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicEvaluation
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.dupNamespace false
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation
open Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace
namespace Formalism.L2.SG.RowsJoinS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S : D.what₂.Tau → SPar}
def RowsJoinS (M : DSModel (D.sp.Y 0) S) (μ : Measure (GA D (D.sp.Y 0))) (𝓕 : Set (GA D (D.sp.Y 0)))
    (E : Submodule ℂ (MMap M)) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (G : GoodOp X)
    (ιG : GA D (D.sp.Y 0) ≃* X.B.I.GA) (c : ℝ) (ιH : D.s.HH ≃ₗᵢ[ℂ] HHX X) : Prop :=
  ∃ v₀ : M.Vec, (∀ τ, ‖(v₀ τ : M.H τ)‖ = 1) ∧ ∃ (j : E ≃ₗ[ℂ] EEC X G) (k : D.what₂.EE ≃ₗ[ℂ] E),
    (∀ T : E, ((j T : EEC X G) : L2X X) =ᵐ[muX X] (fun x => ev M v₀ (T : MMap M) (ιG.symm x)) ∧
      ‖((j T : EEC X G) : L2X X)‖ ^ 2 = c * (ipM M μ 𝓕 (T : MMap M) (T : MMap M)).re) ∧
    ∀ F : D.what₂.EE, ιH (D.sEE F) = conjHH X G (j (k F))
variable {M : DSModel (D.sp.Y 0) S} {μ : Measure (GA D (D.sp.Y 0))} {𝓕 : Set (GA D (D.sp.Y 0))}
  {E : Submodule ℂ (MMap M)} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {G : GoodOp X}
  {ιG : GA D (D.sp.Y 0) ≃* X.B.I.GA} {c : ℝ} {ιH : D.s.HH ≃ₗᵢ[ℂ] HHX X}
end Formalism.L2.SG.RowsJoinS


