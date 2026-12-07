-- Prove2me | solution 2 for GlobalTheory.WeilSplit.idem_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:44:21.793479+00:00
-- url     : https://prove2.me/submissions/97036c1c-25b9-4aad-99a4-7907e53bbf7d

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_24.hex_c2.Thm_GlobalTheory_WeilSplit_idempotent_mul_cut_sub_one_entry
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {R : Type} [CommRing R]
namespace GlobalTheory.WeilSplit
theorem _root_.solution (σ : R →+* R) (cc : ∀ x, σ (σ x) = x) {e e' : R} (h1 : e * e = e) (h2 : e * σ e = 0)
    (a0 : e' * e' = e') (a1 : e * e' = 0) (a2 : e' * σ e = 0) (a3 : e' * σ e' = 0) :
    (e + σ e) * (e + σ e) = e + σ e ∧ σ (e + σ e) = e + σ e ∧ (1 - (e + σ e)) * (1 - (e + σ e)) = 1 - (e + σ e) ∧
      σ (1 - (e + σ e)) = 1 - (e + σ e) ∧ e * (e + σ e) = e ∧ e' * (1 - (e + σ e)) = e' ∧
      ∀ m, (e + e' + σ (e + e')) * m = m → (e' + σ e') * ((1 - (e + σ e)) * m) = (1 - (e + σ e)) * m := by
  have c0 : σ e' * σ e' = σ e' := by rw [← map_mul, a0]
  have c1 : σ e * σ e' = 0 := by rw [← map_mul, a1, map_zero]
  have c2 : σ e' * e = 0 := by
    have := congrArg σ a2
    rwa [map_mul, cc, map_zero] at this
  have c3 : σ e * σ e = σ e := by rw [← map_mul, h1]
  have hb : (e + σ e) * (e + σ e) = e + σ e := by linear_combination h1 + c3 + 2 * h2
  have hc : σ (e + σ e) = e + σ e := by rw [map_add, cc, add_comm]
  refine ⟨hb, hc, by linear_combination hb, by rw [map_sub, map_one, hc], by linear_combination h1 + h2,
    by linear_combination -a1 - a2, fun m hm => idempotent_mul_cut_sub_one_entry hb (by linear_combination a0 + c0 + 2 * a3)
      (by linear_combination a1 + a2 + c1 + c2) ?_⟩
  rw [map_add] at hm
  rwa [add_add_add_comm]
end GlobalTheory.WeilSplit
