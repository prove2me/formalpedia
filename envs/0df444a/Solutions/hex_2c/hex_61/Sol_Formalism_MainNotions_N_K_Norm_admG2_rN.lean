-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Norm.admG2_rN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:50:07.392773+00:00
-- url     : https://prove2.me/submissions/c871680f-1e6b-48c8-99a4-59882d511280

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_ed.hex_8f.Def_Formalism_AdmissibleDesigns_InvariantsEqBotIff
import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Theorems.hex_5b.hex_33.Thm_Formalism_MainNotions_N_K_Norm_conjK
import Theorems.hex_8c.hex_7c.Thm_Formalism_MainNotions_N_K_Norm_conj_locC
import Theorems.hex_0a.hex_06.Thm_Formalism_MainNotions_N_K_Norm_jd
import Theorems.hex_4c.hex_69.Thm_Formalism_MainNotions_N_K_Norm_conj_twLL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical
namespace Formalism.MainNotions.N.K.Norm
theorem _root_.solution (hd : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) (h : TruncatedSeriesCountingIdentities.admG2 i r ρ π) : TruncatedSeriesCountingIdentities.admG2 i (rN i r ρ π) ρ π := by
  intro w hw C
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7⟩, g8⟩ := h w hw C
  have hc : ∀ x, IsConjM ⇑(TruncatedSeriesCountingIdentities.locC C (rO D.nd i r x)) ⇑(TruncatedSeriesCountingIdentities.locC C (rO D.nd i (rN i r ρ π) x)) :=
    fun x => conj_locC i C (conjK i r ρ π hd x)
  have ht := fun x => conj_twLL (hc x) (TruncatedSeriesCountingIdentities.chi1C C)⁻¹
  refine ⟨⟨fun x => (jd _ (hc x)).1 (g1 x), fun τ x y a => ?_, fun τ x a => ?_, g4, fun τ x => ?_, g6, g7⟩,
    fun x => (jd _ (ht x)).1 (g8 x)⟩
  · rw [← (jd _ (ht x)).2.1, ← (jd _ (ht y)).2.1]
    exact g2 τ x y a
  · rw [← (jd _ (ht x)).2.1]
    exact g3 τ x a
  · rw [← (jd _ (ht x)).2.2]
    exact g5 τ x
end Formalism.MainNotions.N.K.Norm
