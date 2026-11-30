-- Prove2me | solution 1 for GlobalTheory.CoordinateEmbeddingSplits.coord_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:09:44.727193+00:00
-- url     : https://prove2.me/submissions/b3b0e948-5873-4911-9a5b-9ea2a25cf5f9

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CoordinateEmbeddingSplits
theorem _root_.solution (τ : E →+* ℂ) (a : Cinf E) :
    coord (ComplexEmbedding.conjugate τ) a = star (coord τ a) := by
  have hne : ComplexEmbedding.conjugate τ ≠ τ := fun h =>
    (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk τ)))
      ⟨τ, ComplexEmbedding.isReal_iff.2 h, rfl⟩
  unfold coord
  rw [InfinitePlace.mk_conjugate_eq]
  rcases InfinitePlace.embedding_mk_eq τ with h | h
  · rw [if_pos h, if_neg (fun h' => hne (h'.symm.trans h))]
    rfl
  · rw [if_pos h, if_neg (fun h' => hne (h.symm.trans h'))]
    exact (star_star _).symm
end GlobalTheory.CoordinateEmbeddingSplits
