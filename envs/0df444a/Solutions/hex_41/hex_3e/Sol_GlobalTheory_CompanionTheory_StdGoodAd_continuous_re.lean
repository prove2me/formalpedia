-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdGoodAd.continuous_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:04:36.568204+00:00
-- url     : https://prove2.me/submissions/865d5d45-35cc-451f-94b0-768e524b0ab4

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
import Theorems.hex_43.hex_db.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_inv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.StdGoodAd
theorem _root_.solution [TopologicalSpace R] [IsTopologicalRing R] (e : ι ≃ κ) :
    Continuous (re R e) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ (re R e)) = fun g : GL ι R => (g : Matrix ι ι R).submatrix e.symm e.symm := rfl
    rw [this]
    exact Units.continuous_val.matrix_submatrix _ _
  · have : (fun g : GL ι R => (((re R e g)⁻¹ : GL κ R) : Matrix κ κ R)) =
        fun g : GL ι R => ((g⁻¹ : GL ι R) : Matrix ι ι R).submatrix e.symm e.symm :=
      funext fun g => re_inv_val e g
    rw [this]
    exact (Units.continuous_iff.1 (continuous_id (X := GL ι R))).2.matrix_submatrix _ _
end GlobalTheory.CompanionTheory.StdGoodAd
