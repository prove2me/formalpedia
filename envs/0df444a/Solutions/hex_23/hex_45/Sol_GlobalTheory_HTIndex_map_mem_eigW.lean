-- Prove2me | solution 1 for GlobalTheory.HTIndex.map_mem_eigW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:09:28.077946+00:00
-- url     : https://prove2.me/submissions/618f2754-0c24-4a82-973b-3c2e35abee2f

import Mathlib
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesPatPoint
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Definitions.hex_a4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndexRelOfHasSigFrames
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.IndexIdeal
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HTIndex
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap GlobalTheory.GramAt GlobalTheory.PointSig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ}
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type}
  [CommRing O] [Algebra O C] [Fact ¬IsUnit (ℓ : O)] [IsAdicComplete (Ideal.span {(ℓ : O)}) O] [Algebra ℤ_[ℓ] O]
  [Algebra ℤ_[ℓ] C] [IsScalarTower ℤ_[ℓ] O C]
omit [IsCMField E] [NumberField E]
namespace GlobalTheory.HTIndex
theorem _root_.solution [StarRing (𝓞 E)] {P P' : Point ℓ v O (𝓞 E)} {χ : 𝓞 E →+* O} (f : P.V →ₗ[C] P'.V)
    (h : P.eigW χ = Submodule.span C (P.wRec χ)) (h' : P'.eigW χ = Submodule.span C (P'.wRec χ))
    (hf : ∀ x ∈ P.wRec χ, f x ∈ P'.wRec χ) : ∀ x ∈ P.eigW χ, f x ∈ P'.eigW χ := by
  rw [h, h']
  exact fun x hx => (Submodule.span_le (p := (Submodule.span C (P'.wRec χ : Set P'.V)).comap f)).2
    (fun y hy => Submodule.subset_span (hf y hy)) hx
end GlobalTheory.HTIndex
