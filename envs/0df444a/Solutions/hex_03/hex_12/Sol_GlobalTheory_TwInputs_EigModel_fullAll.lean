-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.fullAll
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:11:33.621123+00:00
-- url     : https://prove2.me/submissions/3687a81e-27b0-4cfd-97a4-9bc87897cd3f

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll
import Theorems.hex_87.hex_bb.Thm_GlobalTheory_SupLaw_Model_exists_pow
import Theorems.hex_7b.hex_c2.Thm_GlobalTheory_TwAll_Model_l_ne_zero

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
open GlobalTheory.SupLaw.Model
variable (D) (A : ∀ (i : D.ntw.Tw) (j : ℕ), ℕ → PlE D.host → Module.End (KK D i) (Pt D j → KK D i))
  (s : ∀ i : D.ntw.Tw, ℕ → KK D i)
theorem solution : FullAll (GlobalTheory.SupLaw.Model.rec D A s) := by
  exact fun i j _ b => by
    rw [eq_top_iff]
    intro f _
    obtain ⟨c, hc⟩ := exists_pow D i j f
    have hl : ((D.ntw.l i : KK D i)) ^ c ≠ 0 := pow_ne_zero _ (GlobalTheory.TwAll.Model.l_ne_zero D.nth i)
    have h2 := Submodule.smul_mem (Submodule.span (KK D i)
      ((LinearMap.range (intF D i j) : Submodule (D.ntw.O i) (Pt D j → KK D i)) : Set (Pt D j → KK D i)))
      (((D.ntw.l i : KK D i)) ^ c)⁻¹ (Submodule.subset_span hc)
    have e : ((D.ntw.l i : D.ntw.O i) ^ c) • (show Pt D j → KK D i from f) = ((D.ntw.l i : KK D i)) ^ c • (show Pt D j → KK D i from f) := by
      rw [← algebraMap_smul (KK D i), map_pow, map_natCast]
    rw [e, smul_smul, inv_mul_cancel₀ hl, one_smul] at h2
    exact h2
