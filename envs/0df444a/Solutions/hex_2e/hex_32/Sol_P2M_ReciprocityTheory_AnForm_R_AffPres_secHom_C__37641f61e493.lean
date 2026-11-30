-- Prove2me | solution 1 for P2M_ReciprocityTheory_AnForm_R_AffPres_secHom_C__37641f61e493
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:21.201346+00:00
-- url     : https://prove2.me/submissions/bfb75e70-bfaa-4884-b546-295d70026f63

import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_51.hex_95.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FromSpecResidueFieldAppTopIso
import Definitions.hex_ab.hex_96.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemBasicOpenSecHomIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
noncomputable section
variable {W : Scheme.{0}} {s : W ⟶ Spec (.of ℂ)}
open ReciprocityTheory.AnForm.R.AffPres
variable (P : AffPres s)
namespace ReciprocityTheory.AnForm.R.AffPres
theorem _root_.solution (c : ℂ) : P.secHom (C c) = constSec s P.V c := by
  have e1 : P.secHom (C c) = P.V.topIso.hom (P.iso.hom.appTop
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin P.n) ℂ ⧸ P.K))).inv (Ideal.Quotient.mk P.K (C c)))) := rfl
  have e2 : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin P.n) ℂ ⧸ P.K))).inv (Ideal.Quotient.mk P.K (C c)) =
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin P.n) ℂ ⧸ P.K)))).appTop
        ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have e3 : P.iso.hom.appTop ((Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial (Fin P.n) ℂ ⧸ P.K)))).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)) =
      (P.V.ι ≫ s).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
    rw [← P.hover]
    rfl
  have key : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ s.appTop ≫
      W.presheaf.map (homOfLE (le_top : P.V.ι ''ᵁ ⊤ ≤ ⊤)).op ≫
        W.presheaf.map (eqToHom P.V.ι_image_top.symm).op =
      (Scheme.ΓSpecIso (.of ℂ)).inv ≫ s.appLE ⊤ P.V le_top := by
    rw [← Functor.map_comp]
    rfl
  rw [e1, e2, e3]
  exact congrArg (fun φ => φ.hom c) key
end ReciprocityTheory.AnForm.R.AffPres
