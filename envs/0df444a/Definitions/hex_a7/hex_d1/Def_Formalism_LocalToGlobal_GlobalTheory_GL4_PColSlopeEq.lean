-- Prove2me | Definitions.hex_a7.hex_d1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlopeEq
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlopeEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T16:04:38.488083+00:00
-- url     : https://prove2.me/theorems/a7d13e1f-7f6e-5270-9d5c-75a809a6b930
-- title:
--   PCol Slope Eq
-- statement:
--   Definitions and structural lemmas for PCol Slope Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PColSlopeEq.lean

import Mathlib
import Definitions.hex_54.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlope
import Definitions.hex_2f.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PNabla
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree
def TSpanEqVV : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n), TSpan K lam = VV K lam
def ZBasisStd : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n), ∃ (Z : ZBasis lam) (μs : ι → ℝ), Nonempty Z.J0 ∧
    (∀ τ, MuStd (lam τ).natW (μs τ)) ∧ -Real.log (gramZ lam Z).det / (Fintype.card Z.J0 : ℝ) = ∑ τ, μs τ
def QSlope (D : D7) : Prop :=
  ∀ u (CV : ColVal D u) c τ, (CV.Q c τ).mu = -Real.log (Tu D u) / D.R.k
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end


