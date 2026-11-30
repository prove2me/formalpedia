-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.SqInt.memLp_two_of_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:56:02.339857+00:00
-- url     : https://prove2.me/submissions/a6937c08-7bb8-4a59-9626-0da33482c0ee

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_b2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLpTwoOfCpt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.SqInt
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveCp.SqInt
theorem _root_.solution : LgFacts → ∀ {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (f : Mat n → V), ContDiffOn ℝ ∞ f (GLs n) → Cpt f → MemLp (fun y : G n => f y.val) 2 μ := by
  intro hL n _ _ μ _ V _ _ f hf hc
  obtain ⟨R, hR⟩ := hc
  have hmem : ∀ y : G n, y.val ∈ GLs n := fun y =>
    ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero
  have hcont : Continuous fun y : G n => f y.val :=
    hf.continuousOn.comp_continuous Units.continuous_val hmem
  have hsupp : HasCompactSupport fun y : G n => f y.val :=
    HasCompactSupport.intro ((hL n).2.2.2.2.1 R) fun y hy => hR _ (hmem y) (not_le.1 hy)
  have : SecondCountableTopology (Mat n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have : SecondCountableTopology (Mat n)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (G n) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  exact hcont.memLp_of_hasCompactSupport hsupp
end GlobalTheory.CompanionTheory.WaveCp.SqInt
