-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.eig_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:22:19.652235+00:00
-- url     : https://prove2.me/submissions/ca43068a-2fdf-42a5-8ca3-9c6b4cd45fc7

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll
import Theorems.hex_ef.hex_88.Thm_GlobalTheory_TwInputs_EigModel_eig_eq_heckeVal
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_22.hex_d9.Thm_GlobalTheory_GalChar_odd_r
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_d7.hex_2e.Thm_GlobalTheory_TameLabels_odd_r
import Theorems.hex_21.hex_45.Thm_GlobalTheory_Triple_heckeVal_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.EigModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.Triple (heckeVal satake muBase)
variable {D : D7}
variable {cf : CharFrame D} {Rw : RowSide D} {Sb : Finset (PlE D.host)} {eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0}
namespace GlobalTheory.TwInputs.EigModel
theorem _root_.solution (h : EigTrue D cf Rw Sb eig) (hR : RowParam D Rw) (j : Fin D.R.m) {σ} (h1 : D.what₂.isot (j.1 + 1) σ ≠ ⊥)
    (h2 : D.nd.goodRow σ) {P} (hP : IsSplitPl D.host P) (hS : P ∉ Sb) :
    ∃ π, GlobalTheory.EigTie.IsRowPar Rw σ π ∧
      D.what₂.embLL (eig (j.1 + 1) σ D.R.r P : D.what₂.LL) = (satake (cf.mu0 j) π P).prod := by
  obtain ⟨π, hπ⟩ := hR (j.1 + 1) (by omega) j.2 σ h1 h2
  refine ⟨π, hπ, ?_⟩
  rw [eig_eq_heckeVal h j h1 h2 hπ hP hS (GlobalTheory.GalChar.odd_r D.R).pos le_rfl,
    GlobalTheory.Triple.heckeVal_top _ _ _ (by rw [hπ.2 P hP]; exact (h j σ h1 h2 P hP hS).1)]
end GlobalTheory.TwInputs.EigModel
