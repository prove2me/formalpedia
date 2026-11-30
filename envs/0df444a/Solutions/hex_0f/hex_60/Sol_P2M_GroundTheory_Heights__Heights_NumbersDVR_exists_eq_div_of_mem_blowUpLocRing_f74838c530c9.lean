-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_eq_div_of_mem_blowUpLocRing_f74838c530c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:57:08.925129+00:00
-- url     : https://prove2.me/submissions/f956832c-f376-4003-a577-3cae45f0feba

import Mathlib
import Definitions.hex_43.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocMaxCut
import Definitions.hex_57.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingInj
import Theorems.hex_5c.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_blowUpEval_ne_zero_15736cbe96b4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {R : Type*} [CommRing R] {K : Type} [DecidableEq K] {ι : K → Type} {J : Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {P : Ideal (MRing ι R)} [P.IsPrime] {u : J → MRing ι R}
    {Q : Ideal (MRing (extIdx ι J) R)} (hQ : Q.IsPrime) (hle : blowUpOf P u ≤ Q)
    {z : FractionRing (MRing ι R ⧸ P)} (hz : z ∈ blowUpLocRing P u Q) :
    ∃ (b : Option K → ℕ) (F G : MRing (extIdx ι J) R), IsMultiHomog F b ∧ IsMultiHomog G b ∧ G ∉ Q ∧
      z = algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u F) /
        algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (blowUpEval P u G) := by
  have h1 : (1 : MRing (extIdx ι J) R) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
  induction hz using Subring.closure_induction with
  | mem x hx => exact hx
  | zero =>
    exact ⟨0, 0, 1, isWeightedHomogeneous_zero R _ _, isWeightedHomogeneous_one R _, h1, by simp⟩
  | one =>
    exact ⟨0, 1, 1, isWeightedHomogeneous_one R _, isWeightedHomogeneous_one R _, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b₁, F₁, G₁, hF₁, hG₁, hG₁Q, rfl⟩ := hx
    obtain ⟨b₂, F₂, G₂, hF₂, hG₂, hG₂Q, rfl⟩ := hy
    refine ⟨b₁ + b₂, F₁ * G₂ + G₁ * F₂, G₁ * G₂,
      IsWeightedHomogeneous.add (IsWeightedHomogeneous.mul hF₁ hG₂) (IsWeightedHomogeneous.mul hG₁ hF₂),
      IsWeightedHomogeneous.mul hG₁ hG₂, fun h => (hQ.mem_or_mem h).elim hG₁Q hG₂Q, ?_⟩
    rw [div_add_div _ _ (algebraMap_blowUpEval_ne_zero hle hG₁ hG₁Q)
      (algebraMap_blowUpEval_ne_zero hle hG₂ hG₂Q)]
    simp only [map_add, map_mul]
  | neg x _ hx =>
    obtain ⟨b, F, G, hF, hG, hGQ, rfl⟩ := hx
    refine ⟨b, -F, G, fun d hd => hF (by rwa [coeff_neg, neg_ne_zero] at hd), hG, hGQ, ?_⟩
    rw [map_neg, map_neg, neg_div]
  | mul x y _ _ hx hy =>
    obtain ⟨b₁, F₁, G₁, hF₁, hG₁, hG₁Q, rfl⟩ := hx
    obtain ⟨b₂, F₂, G₂, hF₂, hG₂, hG₂Q, rfl⟩ := hy
    refine ⟨b₁ + b₂, F₁ * F₂, G₁ * G₂, IsWeightedHomogeneous.mul hF₁ hF₂,
      IsWeightedHomogeneous.mul hG₁ hG₂, fun h => (hQ.mem_or_mem h).elim hG₁Q hG₂Q, ?_⟩
    rw [div_mul_div_comm]
    simp only [map_mul]
end GroundTheory.Heights₂.Heights.NumbersDVR
