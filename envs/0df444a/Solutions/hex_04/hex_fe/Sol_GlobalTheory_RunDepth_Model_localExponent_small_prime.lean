-- Prove2me | solution 1 for GlobalTheory.RunDepth.Model.localExponent_small_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:55:12.696193+00:00
-- url     : https://prove2.me/submissions/9ed00a89-8d07-4c79-8b16-6d747f1af40b

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunDepth GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
namespace GlobalTheory.RunDepth.Model
theorem _root_.solution (T : Core D) (EX : ErrX D) (Tp : ParamsT D L Pm) (hK : DV.KapDef D) {j : ℕ} (w : WeightFamilies.Wt D j)
    {p : ℕ} (hp : p ∈ D.host.small) :
    (depOf T EX Tp hK).Q.cP (WeightAlgebra.DF w) p = padicValNat p D.host.QS * c2 D w := by
  unfold DepPage.cP
  rw [if_pos (show (depOf T EX Tp hK).Q.IsRam p from Or.inl hp)]
  show ⌈vdOf D p * _⌉.toNat = _
  unfold vdOf c2
  rw [if_pos hp, Int.ceil_toNat, ← Nat.cast_mul, Nat.ceil_natCast]
end GlobalTheory.RunDepth.Model
