-- Prove2me | solution 1 for GlobalTheory.T.degree_determinant_line_two_hermitianLattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:10:40.836204+00:00
-- url     : https://prove2.me/submissions/4e6aa135-0715-43f6-a7a8-564eaed92003

import Mathlib
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLatticesStatement
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_LatDetDeg_lineDeg_det_line
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] {n : ℕ} (h : ReciprocityTheory.GeometryOfNumbersTheory.HermFam K (Fin n → K)) (L L' : Submodule (𝓞 K) (Fin n → K)), L.FG → L'.FG → ∀ {m m' : ℕ} (u : Fin m → Fin n → K) (u' : Fin m' → Fin n → K), LinearIndependent K u → Submodule.span K (Set.range u) = Submodule.span K (L : Set (Fin n → K)) → LinearIndependent K u' → Submodule.span K (Set.range u') = Submodule.span K (L' : Set (Fin n → K)) → ∀ a : K, a ≠ 0 → ∀ ρK : HeightOneSpectrum (𝓞 K) → ℝ, (∀ (𝔓 : HeightOneSpectrum (𝓞 K)) (b : Fin m → Fin n → K) (M : Matrix (Fin m) (Fin m) K) (b' : Fin m' → Fin n → K) (M' : Matrix (Fin m') (Fin m') K), GlobalTheory.PtDeg.LocBasis 𝔓 L b → (∀ i, u i = ∑ j, M i j • b j) → GlobalTheory.PtDeg.LocBasis 𝔓 L' b' → (∀ i, u' i = ∑ j, M' i j • b' j) → ρK 𝔓 = (vAdd 𝔓 a : ℝ) + (vAdd 𝔓 M.det : ℝ) - (vAdd 𝔓 M'.det : ℝ)) → (Function.support ρK).Finite ∧ lineDeg (fun σ : K →+* ℂ => ‖σ a‖ * Real.sqrt (h.gram σ u).det.re / Real.sqrt (h.gram σ u').det.re) ρK = ReciprocityTheory.GeometryOfNumbersTheory.deg h L - ReciprocityTheory.GeometryOfNumbersTheory.deg h L' := by
  first | exact @GlobalTheory.LatDetDeg.lineDeg_det_line | exact GlobalTheory.LatDetDeg.lineDeg_det_line | (intros; apply GlobalTheory.LatDetDeg.lineDeg_det_line <;> assumption)
end _root_.GlobalTheory.T
