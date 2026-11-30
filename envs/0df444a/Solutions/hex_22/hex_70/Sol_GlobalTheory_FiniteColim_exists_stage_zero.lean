-- Prove2me | solution 1 for GlobalTheory.FiniteColim.exists_stage_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:52:45.515143+00:00
-- url     : https://prove2.me/submissions/6d4a8410-3996-41ad-b0ac-eb34a9f7647b

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimit
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_TorsorColim_bcAct_tmul
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_TorsorColim_prodMapOf_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsorColim.bcAct_tmul
attribute [local simp] GlobalTheory.TorsorColim.prodMapOf_tmul



set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FiniteColim
open MvPolynomial
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
namespace GlobalTheory.FiniteColim
theorem _root_.solution {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ CommRingCat.{0}}
    {c : Cocone F} (hc : IsColimit c) {k : J} (s : Finset (F.obj k))
    (hs : ∀ x ∈ s, (c.ι.app k).hom x = 0) :
    ∃ (k' : J) (g : k ⟶ k'), ∀ x ∈ s, (F.map g).hom x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k, 𝟙 k, by simp⟩
  | insert a s ha ih =>
    obtain ⟨k1, g1, h1⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    have h0 : (c.ι.app k).hom a = (c.ι.app k).hom 0 := by
      rw [map_zero]; exact hs a (Finset.mem_insert_self _ _)
    obtain ⟨k2, g2, h2⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (forget CommRingCat.{0}) hc) a 0).1 (by exact h0)
    have h2' : (F.map g2).hom a = 0 := by simpa using h2
    let u := g1 ≫ IsFiltered.leftToMax k1 k2
    let v := g2 ≫ IsFiltered.rightToMax k1 k2
    refine ⟨IsFiltered.coeq u v, u ≫ IsFiltered.coeqHom u v, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [IsFiltered.coeq_condition u v]
      simp only [v, Functor.map_comp, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        h2', map_zero]
    · simp only [u, Functor.map_comp, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        h1 x hx, map_zero]
end GlobalTheory.FiniteColim
