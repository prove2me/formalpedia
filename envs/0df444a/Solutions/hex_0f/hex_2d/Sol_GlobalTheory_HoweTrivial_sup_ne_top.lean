-- Prove2me | solution 1 for GlobalTheory.HoweTrivial.sup_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:13.721527+00:00
-- url     : https://prove2.me/submissions/89dfc11b-8608-47d0-ba0b-ca2caa8b126e

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_49.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainBoundedAndSupProper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweTrivial
namespace GlobalTheory.HoweTrivial
theorem _root_.solution {H T : Type} [Group H] [AddCommGroup T] [Module ℂ T] (Θ : Representation ℂ H T)
    (h : IsFiniteLength (MonoidAlgebra ℂ H) Θ.asModule)
    (hc : ∀ N N' : Subrepresentation Θ, IsCoatom N → IsCoatom N' → N = N')
    (A B : Subrepresentation Θ) (hA : A ≠ ⊤) (hB : B ≠ ⊤) : A ⊔ B ≠ ⊤ := by
  obtain ⟨h1, -⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 h
  have hw : WellFoundedGT (Subrepresentation Θ) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := Θ)).strictMono.wellFoundedGT
  have hco : IsCoatomic (Subrepresentation Θ) := inferInstance
  obtain ⟨C, hC, hAC⟩ := (eq_top_or_exists_le_coatom A).resolve_left hA
  obtain ⟨C', hC', hBC⟩ := (eq_top_or_exists_le_coatom B).resolve_left hB
  obtain rfl := hc C C' hC hC'
  exact ne_top_of_le_ne_top hC.1 (sup_le hAC hBC)
end GlobalTheory.HoweTrivial
