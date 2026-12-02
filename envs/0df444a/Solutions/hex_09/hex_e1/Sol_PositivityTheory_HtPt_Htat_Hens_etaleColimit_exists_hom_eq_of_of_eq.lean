-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.exists_hom_eq_of_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:35.586836+00:00
-- url     : https://prove2.me/submissions/66a996f8-d2a5-46c8-b90b-5eb2b894626a

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA
import Theorems.hex_80.hex_83.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_of_incl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution {X : PointedEtale R K} {x y : X} (h : of X x = of X y) :
    ∃ (Y : PointedEtale R K) (f : X ⟶ Y), f.alg x = f.alg y := by
  obtain ⟨j, ⟨e⟩⟩ := exists_hom_incl X
  rw [← of_map e x, ← of_map e y, of_incl_eq, of_incl_eq] at h
  obtain ⟨k, f, g, hfg⟩ :=
    Concrete.colimit_exists_of_rep_eq (incl R K ⋙ diagram R K) (e.alg x) (e.alg y) h
  refine ⟨(incl R K).obj (IsFiltered.coeq f g), e ≫ (incl R K).map (f ≫ IsFiltered.coeqHom f g), ?_⟩
  have h2 : ((incl R K).map (IsFiltered.coeqHom f g)).alg (((incl R K).map f).alg (e.alg x)) =
      ((incl R K).map (IsFiltered.coeqHom f g)).alg (((incl R K).map g).alg (e.alg y)) :=
    congr_arg (fun z ↦ ((incl R K).map (IsFiltered.coeqHom f g)).alg z) hfg
  have h3 : (incl R K).map (f ≫ IsFiltered.coeqHom f g) =
      (incl R K).map (g ≫ IsFiltered.coeqHom f g) := by
    rw [IsFiltered.coeq_condition f g]
  calc (e ≫ (incl R K).map (f ≫ IsFiltered.coeqHom f g)).alg x
      = ((incl R K).map (IsFiltered.coeqHom f g)).alg (((incl R K).map f).alg (e.alg x)) := rfl
    _ = ((incl R K).map (IsFiltered.coeqHom f g)).alg (((incl R K).map g).alg (e.alg y)) := h2
    _ = (e ≫ (incl R K).map (g ≫ IsFiltered.coeqHom f g)).alg y := rfl
    _ = (e ≫ (incl R K).map (f ≫ IsFiltered.coeqHom f g)).alg y := by rw [h3]
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
