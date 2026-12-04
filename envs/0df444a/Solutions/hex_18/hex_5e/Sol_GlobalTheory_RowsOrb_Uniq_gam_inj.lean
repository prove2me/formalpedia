-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Uniq.gam_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:20:41.75541+00:00
-- url     : https://prove2.me/submissions/2c39bee3-bf73-44bb-8e1d-33cf2b3357b5

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {h : V →ₗ⋆[K] V →ₗ[K] K} {r : ℕ} {e fY f1 f2 : Fin r → V} {W : Submodule K V}
namespace GlobalTheory.RowsOrb.Uniq
theorem _root_.solution (hnd : ∀ x, (∀ y, h x y = 0) → x = 0) {γ : V →ₗ[K] V}
    (hγ : ∀ x y, h (γ x) (γ y) = h x y) : Function.Injective γ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  exact hnd x (fun y => by rw [← hγ, hx, map_zero, LinearMap.zero_apply])
end GlobalTheory.RowsOrb.Uniq
