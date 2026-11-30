-- Prove2me | solution 1 for Formalism.MainNotions.DiscreteSeriesInnerProducts.inner_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:09:59.171281+00:00
-- url     : https://prove2.me/submissions/84f0db0d-c7bc-454a-95bf-a67467444b9d

import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Theorems.hex_9b.hex_2c.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_hs_point
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DiscreteSeriesInnerProducts
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
namespace Formalism.MainNotions.DiscreteSeriesInnerProducts
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    (hσ : IsDSHpk k r ε lam σ) {μG : Measure (Mt k r)} (hμ : ∀ᵐ x ∂μG, Matrix.of x ∈ UH (Hpk k r)) {d : ℝ}
    (hS : ∀ v w v' w' : H,
      Integrable (fun x => ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ (Matrix.of x) v'⟫_ℂ) μG ∧
      ∫ x, ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ (Matrix.of x) v'⟫_ℂ ∂μG = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ))
    (P : H →L[ℂ] Wp) (Q : Wq →L[ℂ] H) (A : Wp →L[ℂ] Wp) (C : Wq →L[ℂ] Wq) (τ : ℂ)
    {a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ UH (Hpk k r)) (hb : b ∈ UH (Hpk k r)) :
    ∫ x, hsInner (P.comp ((σ (Matrix.of x)).comp Q))
        (τ • ((ContinuousLinearMap.adjoint A).comp ((P.comp ((σ (a⁻¹ * Matrix.of x * b)).comp Q)).comp C))) ∂μG =
      star τ * ∑ i, ∑ c, ⟪σ b (Q (C (stdOrthonormalBasis ℂ Wq i))), Q (stdOrthonormalBasis ℂ Wq i)⟫_ℂ *
        ⟪ContinuousLinearMap.adjoint P (stdOrthonormalBasis ℂ Wp c),
          σ a (ContinuousLinearMap.adjoint P (A (stdOrthonormalBasis ℂ Wp c)))⟫_ℂ / (d : ℂ) := by
  rw [integral_congr_ae (hμ.mono fun x hx => hs_point hσ P Q A C τ ha hb hx)]
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun c _ => (hS _ _ _ _).1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun c _ => (hS _ _ _ _).1)]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact (hS _ _ _ _).2
end Formalism.MainNotions.DiscreteSeriesInnerProducts
