-- Prove2me | Definitions.hex_f2.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateFixedDeterminantTerm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateFixedDeterminantTerm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:07.223994+00:00
-- url     : https://prove2.me/theorems/f2e86a44-7ce8-576a-ad27-eaed413489d6
-- title:
--   Degenerate Fixed Determinant Term
-- statement:
--   Definitions and structural lemmas for Degenerate Fixed Determinant Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegenerateFixedDeterminantTerm.lean

import Mathlib
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_32.hex_4a.Thm_GroundTheory_LocalField_IsElementaryAt_mono
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_LocalField_IsElementary_mono
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3 Ad3.LR
namespace GlobalTheory.CompanionTheory.GodementKFin
def euc : M23 ≃L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  (((LinearEquiv.curry ℝ ℝ (Fin 2) (Fin 3)).symm).trans
    (WithLp.linearEquiv 2 ℝ (Fin 2 × Fin 3 → ℝ)).symm).toContinuousLinearEquiv
def gau : Sw :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euc
    (GroundTheory.Global.gaussianSchwartz (EuclideanSpace ℝ (Fin 2 × Fin 3)))
def zc (c : Fin 3) (X : M23) : ℂ := ((X 0 c : ℝ) : ℂ) + ((X 1 c : ℝ) : ℂ) * Complex.I
def mono (e : ℕ × ℕ × ℕ) (X : M23) : ℂ := zc 0 X ^ e.1 * zc 1 X ^ e.2.1 * zc 2 X ^ e.2.2
def mg (e : ℕ × ℕ × ℕ) : Sw := SchwartzMap.smulLeftCLM ℂ (mono e) gau
def Fs (n : ℕ) : Submodule ℂ Sw :=
  Submodule.span ℂ (mg '' ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) :
    Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)))
instance Fs_finiteDimensional (n : ℕ) : FiniteDimensional ℂ (Fs n) :=
  FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)
end GlobalTheory.CompanionTheory.GodementKFin


