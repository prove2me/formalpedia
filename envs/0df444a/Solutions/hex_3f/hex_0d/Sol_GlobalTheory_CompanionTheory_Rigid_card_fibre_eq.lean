-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Rigid.card_fibre_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:06.878879+00:00
-- url     : https://prove2.me/submissions/9b5b2a7e-f741-465d-bb0d-11e19105e7e8

import Mathlib
import Definitions.hex_e5.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_StringsTwo
import Definitions.hex_ed.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetOfStringsDeterminesPointsDegrees
import Theorems.hex_df.hex_e0.Thm_GlobalTheory_CompanionTheory_Rigid_count_strings
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_CompanionTheory_Rigid_card_fibre_add
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DiscSpec
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rigid
open Classical
namespace GlobalTheory.CompanionTheory.Rigid
theorem _root_.solution {X ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → X) (d : ι → ℕ) (p' : κ → X)
    (d' : κ → ℕ) (hd : ∀ i, 1 ≤ d i) (hd' : ∀ j, 1 ≤ d' j)
    (h : GlobalTheory.Rigid.strings p d = GlobalTheory.Rigid.strings p' d') (x : X) (m : ℕ) :
    (Finset.univ.filter fun i => p i = x ∧ d i = m).card =
      (Finset.univ.filter fun j => p' j = x ∧ d' j = m).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : (Finset.univ.filter fun i => p i = x ∧ d i = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i _ hi => by have := hd i; omega
    have h2 : (Finset.univ.filter fun j => p' j = x ∧ d' j = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ hj => by have := hd' j; omega
    rw [h1, h2, Finset.card_empty, Finset.card_empty]
  · have a1 := card_fibre_add p d x m
    have a2 := card_fibre_add p' d' x m
    have c1 := count_strings p d x m hm
    have c2 := count_strings p' d' x m hm
    have e1 := count_strings p d x (m + 2) (by omega)
    have e2 := count_strings p' d' x (m + 2) (by omega)
    rw [h] at c1 e1
    omega
end GlobalTheory.CompanionTheory.Rigid
