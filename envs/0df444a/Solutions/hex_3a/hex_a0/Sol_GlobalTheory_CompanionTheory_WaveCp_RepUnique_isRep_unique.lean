-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.RepUnique.isRep_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:01:10.239947+00:00
-- url     : https://prove2.me/submissions/45cf9b33-fd12-4cb3-a7ff-71945b99d88b

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_1f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRepUnique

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
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.RepUnique
namespace GlobalTheory.CompanionTheory.WaveCp.RepUnique
theorem _root_.solution : ∀ {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (b b' : Mat n → V) (y : Lp V 2 μ), ContinuousOn b (GLs n) → ContinuousOn b' (GLs n) → IsRep μ b y → IsRep μ b' y → ∀ x ∈ GLs n, b x = b' x := by
  intro n _ _ μ _ V _ _ b b' y hb hb' h h' x hx
  have hv : ∀ g : G n, g.val ∈ GLs n := fun g =>
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have c1 : Continuous fun g : G n => b g.val := hb.comp_continuous Units.continuous_val hv
  have c2 : Continuous fun g : G n => b' g.val := hb'.comp_continuous Units.continuous_val hv
  have e : (fun g : G n => b g.val) =ᵐ[μ] fun g => b' g.val := h.symm.trans h'
  have hfun := (Continuous.ae_eq_iff_eq μ c1 c2).1 e
  exact congrFun hfun (Matrix.GeneralLinearGroup.mkOfDetNeZero x hx)
end GlobalTheory.CompanionTheory.WaveCp.RepUnique
