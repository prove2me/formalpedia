-- Prove2me | solution 1 for GlobalTheory.T.period_relabel_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:59.482478+00:00
-- url     : https://prove2.me/submissions/f141ab90-8331-4ced-aa25-ce9f42d6dff9

import Mathlib
import Definitions.hex_a9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelabelMatrix
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRelabelMatrixStatement
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_4b.hex_a4.Thm_GlobalTheory_ShFam_PerDet_perVal_eq_horizGen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (X : Data E r) (Di : Datum H) (τ : E →+* ℂ) (hτ : Formalism.L2.PjFree.relab c σ τ ∈ X.Ψ) (φ : Di.La ≃ₗ[𝓞 E] X.Λ) (x : Idx Dw τ → Di.La) (hm : Matrix (Idx Dw τ) (Idx Dw τ) E), r = Dw.p + Dw.q → X.p0 = Dw.q → τ (H.rt : E) = H.rt0 → (∀ ρ : E →+* ℂ, Formalism.L2.PjFree.relab c σ ρ ∈ X.Ψ ↔ ρ (H.rt : E) = H.rt0) → (∀ a b, ((Di.EF a b : ℤ) : ℚ) = Algebra.trace ℚ E (-X.ξ0 * herm X.Gm (φ a : Fin r → E) (φ b))) → IsPerBasis Di x hm → ∃ b : ℂ, b ≠ 0 ∧ ∀ y ∈ X.dom, ∀ Q : Di.La →+ (Letter Dw → ℂ), (∀ v (z : Letter Dw), Q v z = Formalism.L2.PjFree.perFr X y (φ v : Fin r → E) (Formalism.L2.PjFree.relab c σ z.1) z.2) → perVal c σ τ x hm Q = b * GlobalTheory.FlatLine.horizGen ⟨_, hτ⟩ y := by
  first | exact @GlobalTheory.ShFam.PerDet.perVal_eq_horizGen | exact GlobalTheory.ShFam.PerDet.perVal_eq_horizGen | (intros; apply GlobalTheory.ShFam.PerDet.perVal_eq_horizGen <;> assumption)
end _root_.GlobalTheory.T
