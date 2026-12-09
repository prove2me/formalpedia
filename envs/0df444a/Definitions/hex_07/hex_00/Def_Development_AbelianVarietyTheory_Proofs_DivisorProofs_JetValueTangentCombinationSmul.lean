-- Prove2me | Definitions.hex_07.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T17:47:45.587874+00:00
-- url     : https://prove2.me/theorems/07007e16-7862-5ddc-b6df-3022cd9e2f3b
-- title:
--   Jet Value Tangent Combination Smul
-- statement:
--   Definitions and structural lemmas for Jet Value Tangent Combination Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetValueTangentCombinationSmul.lean

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_87.hex_de.Thm_GlobalTheory_FamRep_spMap_comp_eq
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_27.hex_2b.Thm_GlobalTheory_ModelDescent_spMap_comp_eq
import Theorems.hex_c0.hex_2f.Thm_GlobalTheory_SpreadGeneric_spMap_comp_eq
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dd.hex_5c.Thm_GlobalTheory_ZM_ClosedCoord_spMap_comp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
namespace GlobalTheory.SecJet
variable {R : Type} [CommRing R]
def scalePoly (a : R) (k : ℕ) : MvPolynomial (Fin k) R →ₐ[R] MvPolynomial (Fin k) R :=
  MvPolynomial.aeval fun j => MvPolynomial.C a * MvPolynomial.X j
theorem sqIdeal_le_comap (a : R) (k : ℕ) : sqIdeal R k ≤ (sqIdeal R k).comap (scalePoly a k) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  show scalePoly a k (MvPolynomial.X j ^ 2) ∈ sqIdeal R k
  rw [map_pow, scalePoly, MvPolynomial.aeval_X, mul_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
def scaleA (a : R) (k : ℕ) : EpsAlg R k →ₐ[R] EpsAlg R k :=
  Ideal.quotientMapₐ (sqIdeal R k) (scalePoly a k) (sqIdeal_le_comap a k)
def scaleO (a : R) (k : ℕ) : epsT R k ⟶ epsT R k :=
  Over.homMk (spMap ((scaleA a k : EpsAlg R k →ₐ[R] EpsAlg R k) : EpsAlg R k →+* EpsAlg R k))
    (spMap_comp_eq R (scaleA a k))
end GlobalTheory.SecJet


