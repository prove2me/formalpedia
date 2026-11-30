-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.AffPres.exists_basicOpen_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:18:20.877151+00:00
-- url     : https://prove2.me/submissions/ba3857e9-4c01-4266-87cd-e18dc7746067

import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_a0.hex_49.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IsOpenAlt
import Definitions.hex_18.hex_cd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsMulMemOfAlgebraMapLocRingEqZero
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Theorems.hex_5c.hex_bf.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_secHom_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace IrreducibleComponentPreimages
noncomputable section
variable {W : Scheme.{0}}
variable {s : W ⟶ Spec (.of ℂ)}
namespace ReciprocityTheory.AnForm.R
namespace AffPres
theorem _root_.solution (P : AffPres s) (O : W.Opens) :
    ∃ T : Set (MvPolynomial (Fin P.n) ℂ), ∀ y ∈ P.V,
      (y ∈ O ↔ ∃ g ∈ T, y ∈ W.basicOpen (P.secHom g)) := by
  refine ⟨{g | W.basicOpen (P.secHom g) ≤ O}, fun y hy => ⟨fun hyO => ?_, ?_⟩⟩
  · obtain ⟨f, hf, hyf⟩ := P.isAffineOpen.exists_basicOpen_le (V := O) ⟨y, hyO⟩ hy
    obtain ⟨g, rfl⟩ := secHom_surjective P f
    exact ⟨g, hf, hyf⟩
  · rintro ⟨g, hg, hyg⟩
    exact hg hyg
end AffPres
end ReciprocityTheory.AnForm.R
