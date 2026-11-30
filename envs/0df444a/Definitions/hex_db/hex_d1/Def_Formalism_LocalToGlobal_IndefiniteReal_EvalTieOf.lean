-- Prove2me | Definitions.hex_db.hex_d1.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieOf
-- name    : Formalism_LocalToGlobal_IndefiniteReal_EvalTieOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:26:58.785184+00:00
-- url     : https://prove2.me/theorems/dbd1d1c2-d9a9-5374-bc00-fed3c4551625
-- title:
--   Eval Tie Of
-- statement:
--   Definitions and structural lemmas for Eval Tie Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EvalTieOf.lean

import Definitions.hex_5c.hex_c3.Def_Formalism_LocalToGlobal_IndefiniteReal_SEEofApply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Formalism.L2.Theta Formalism.IndefR.Mult Formalism.L2.SG.RowDict
open scoped TensorProduct
namespace Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S : D.what₂.Tau → SPar}
section Halves
variable (M : DSModel (D.sp.Y 0) S) (μ : Measure (GA D (D.sp.Y 0))) (𝓕 : Set (GA D (D.sp.Y 0)))
  (E : Submodule ℂ (MMap M)) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (G : GoodOp X) (ι : GA D (D.sp.Y 0) ≃* X.B.I.GA)
  (c : ℝ) (v₀ : M.Vec)
def EvalInto : Prop :=
  ∀ T ∈ E, ∃ F : EEC X G, ((F : L2X X) =ᵐ[muX X] fun x => ev M v₀ T (ι.symm x)) ∧
    ‖(F : L2X X)‖ ^ 2 = c * (ipM M μ 𝓕 T T).re
def EvalOnto : Prop :=
  ∀ F : EEC X G, ∃ T ∈ E, (F : L2X X) =ᵐ[muX X] fun x => ev M v₀ T (ι.symm x)
def EvalInj : Prop :=
  ∀ T ∈ E, ((fun x => ev M v₀ T (ι.symm x)) =ᵐ[muX X] 0) → T = 0
end Halves
open Classical in

def sEEofT (M : DSModel (D.sp.Y 0) S) (μ : Measure (GA D (D.sp.Y 0))) (𝓕 : Set (GA D (D.sp.Y 0)))
    (E : Submodule ℂ (MMap M)) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (G : GoodOp X) (ι : GA D (D.sp.Y 0) ≃* X.B.I.GA)
    (c : ℝ) : E →ₗ⋆[ℂ] Formalism.L2.SG.PoincareInHH.PoincareSetting.HHX X :=
  if h : EvalTie M μ 𝓕 E X G ι c then sEEof h else 0
end Formalism.IndefR.AutomorphicEvaluation
end


