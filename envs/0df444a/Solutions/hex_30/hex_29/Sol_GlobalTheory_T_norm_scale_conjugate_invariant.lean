-- Prove2me | solution 1 for GlobalTheory.T.norm_scale_conjugate_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:28:17.630595+00:00
-- url     : https://prove2.me/submissions/3e506468-bbec-4acf-9a8d-06ff7c3b70e3

import Mathlib
import Definitions.hex_94.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariant
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_56.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormScaleConjugateInvariantStatement
import Theorems.hex_d8.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_kappa_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (F : Type) [Field F] [NumberField F] (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (A : HermLine ι) (M : ℕ) (f g : MRing ι) (dg : K → ℕ) (κ : (F →+* ℂ) → ℝ), OverInt y φ → 0 < M → IsMultiHomog g dg → g ∉ mCoordIdeal y → IsConjInvariantH A → (∀ σ, 0 < κ σ) → (∀ σ z, PtOver y φ σ z → ‖evC z f‖ = (κ σ * A.h z) ^ M * ‖evC z g‖) → ∀ σ, κ (ComplexEmbedding.conjugate σ) = κ σ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.kappa_conj | exact GlobalTheory.CompanionTheory.Ar.Flat.kappa_conj | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.kappa_conj <;> assumption)
end _root_.GlobalTheory.T
