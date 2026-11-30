-- Prove2me | solution 1 for GlobalTheory.CpAlgEmb.exists_isometric_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:16.638544+00:00
-- url     : https://prove2.me/submissions/81830f90-fc8b-40a1-bdbc-db72a999f70f

import Mathlib
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEmbeddingsSameNormConjugate
import Theorems.hex_5d.hex_f6.Thm_GlobalTheory_CpAlgEmb_denseRange_of_isAlgClosed
import Theorems.hex_d3.hex_db.Thm_GlobalTheory_CpAlgEmb_exists_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CpAlgEmb
namespace GlobalTheory.CpAlgEmb
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
      (ι ι' : AlgebraicClosure F →+* ℂ_[p]), (∀ a, ‖ι a‖ = ‖ι' a‖) →
      ∃ σ : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ a, σ (ι' a) = ι a := by
  intro F _ _ p _ ι ι' h
  have hd := denseRange_of_isAlgClosed ι
  have hd' := denseRange_of_isAlgClosed ι'
  obtain ⟨t, htc, htn, ht⟩ := exists_extend ι' ι hd' (fun a => h a)
  obtain ⟨s, hsc, hsn, hs⟩ := exists_extend ι ι' hd (fun a => (h a).symm)
  have h1 : ∀ z, t (s z) = z := congrFun (hd.equalizer (htc.comp hsc) continuous_id
    (funext fun a => by simp only [Function.comp_apply, hs, ht, id]))
  have h2 : ∀ z, s (t z) = z := congrFun (hd'.equalizer (hsc.comp htc) continuous_id
    (funext fun a => by simp only [Function.comp_apply, hs, ht, id]))
  let σ : ℂ_[p] ≃+* ℂ_[p] :=
    { toFun := t, invFun := s, left_inv := h2, right_inv := h1, map_mul' := t.map_mul, map_add' := t.map_add }
  exact ⟨σ, htn, ht⟩
end GlobalTheory.CpAlgEmb
