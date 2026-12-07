-- Prove2me | solution 1 for GlobalTheory.LocGrp.strict_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:55:44.9108+00:00
-- url     : https://prove2.me/submissions/35ce3fc0-c17c-4b51-9e47-d84f6254db09

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {K : Type} [Field K] {Z : Type} [Fintype Z] [DecidableEq Z] {m : ℕ}
namespace GlobalTheory.LocGrp
theorem _root_.solution (l : Y → ℕ) (q : GL Y K) (h : ∀ r s, l s ≤ l r → (q.val - 1) r s = 0) :
    ∀ r s, l s ≤ l r → ((q⁻¹).val - 1) r s = 0 := by
  have h1 : q.val.BlockTriangular l := fun r s hrs => by
    have := h r s hrs.le
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (fun e => hrs.ne (by rw [e])), sub_zero] at this
  have h2 : (q⁻¹).val.BlockTriangular l := by
    letI := q.invertible
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular h1
  intro r s hrs
  have e : (q⁻¹).val - 1 = -((q⁻¹).val * (q.val - 1)) := by
    rw [Matrix.mul_sub, Units.inv_mul, Matrix.mul_one, neg_sub]
  rw [e, Matrix.neg_apply, neg_eq_zero, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases le_or_gt (l s) (l t) with ht | ht
  · rw [h t s ht, mul_zero]
  · rw [h2 (ht.trans_le hrs), zero_mul]
end GlobalTheory.LocGrp
