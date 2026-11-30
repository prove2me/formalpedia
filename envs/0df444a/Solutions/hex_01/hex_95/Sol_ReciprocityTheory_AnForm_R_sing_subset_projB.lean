-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.sing_subset_projB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:41.300603+00:00
-- url     : https://prove2.me/submissions/486f9cb7-6397-4033-8a75-3bb8f89db567

import Definitions.hex_83.hex_ca.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjDehom
import Definitions.hex_73.hex_0e.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LogResStC
import Definitions.hex_af.hex_23.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinTypeQE
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_49.hex_60.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypStalk
import Definitions.hex_27.hex_48.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypB
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_d3.hex_86.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHyp
import Theorems.hex_65.hex_37.Thm_ReciprocityTheory_AnForm_R_mem_projB_iff
import Theorems.hex_3c.hex_b3.Thm_ReciprocityTheory_AnForm_R_exists_closedPoint_stalk
import Theorems.hex_a4.hex_37.Thm_ReciprocityTheory_AnForm_R_isClosed_sing
import Theorems.hex_cc.hex_e1.Thm_ReciprocityTheory_AnForm_R_chartOpen_cover
import Theorems.hex_58.hex_1f.Thm_ReciprocityTheory_AnForm_R_gammaChart_symm_mk
import Theorems.hex_8c.hex_9c.Thm_ReciprocityTheory_AnForm_R_val_const
import Theorems.hex_7a.hex_66.Thm_ReciprocityTheory_AnForm_R_val_eq_zero_iff
import Theorems.hex_84.hex_9e.Thm_ReciprocityTheory_AnForm_R_val_ringHom
import Theorems.hex_41.hex_a4.Thm_ReciprocityTheory_CA_DepthGE_of_ringEquiv
import Theorems.hex_2c.hex_d9.Thm_ReciprocityTheory_CA_IsCM_of_ringEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (hP : IsMultiHomogIdeal P)
    (hD : IsMultiHomogIdeal D) (hQE : FinalTheorems.FinTypeQE)
    (hsing : ∀ (p : (k : K) → ι k) (y : (Σ k, ι k) → ℂ), (∀ h ∈ chartIdeal P p, eval y h = 0) →
      ¬ IsRegularLocalRing (chartLocRing P p y) → ∀ f ∈ D, eval y f = 0) :
    FinalTheorems.Sing (projX P hP) ⊆ (projB P D hP : Set (projX P hP)) := by
  intro x hx
  by_contra hxB
  have : JacobsonSpace (projX P hP) := LocallyOfFiniteType.jacobsonSpace (toSpecC hP)
  have hZ : IsLocallyClosed (FinalTheorems.Sing (projX P hP) ∩ (projB P D hP : Set (projX P hP))ᶜ) :=
    (isClosed_sing hP hQE).isLocallyClosed.inter (projB P D hP).isClosed.isOpen_compl.isLocallyClosed
  obtain ⟨c, ⟨hcS, hcB⟩, hcc⟩ := nonempty_inter_closedPoints
    (Z := FinalTheorems.Sing (projX P hP) ∩ (projB P D hP : Set (projX P hP))ᶜ) ⟨x, hx, hxB⟩ hZ
  obtain ⟨p, hp⟩ := chartOpen_cover hP c
  obtain ⟨y, hy, hval, ⟨e⟩⟩ := exists_closedPoint_stalk hP p c hp hcc
  have hreg : ¬ IsRegularLocalRing (chartLocRing P p y) := fun h =>
    hcS (IsRegularLocalRing.of_ringEquiv e.symm)
  have hDy := hsing p y hy hreg
  apply hcB
  rw [SetLike.mem_coe, mem_projB_iff hP hD p c hp]
  intro f hf
  rw [← val_eq_zero_iff (toSpecC hP) _ c hp hcc]
  obtain ⟨φ, hφ⟩ := val_ringHom (toSpecC hP) (chartOpen hP p).1 c hp hcc
  rw [← hφ, gammaChart_symm_mk, eval₂_comp_left]
  have h1 : φ.comp (constSec (toSpecC hP) (chartOpen hP p).1) = RingHom.id ℂ := by
    ext a; simp [hφ, val_const (toSpecC hP) _ c hp hcc]
  have h2 : (φ ∘ chartCoord hP p) = y := by
    funext q; simp [hφ, hval]
  rw [h1, h2]
  exact hDy f hf
end ReciprocityTheory.AnForm.R
