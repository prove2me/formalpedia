-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.lat_le_of_range_transpose_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:45.679477+00:00
-- url     : https://prove2.me/submissions/a38dec06-7074-4dc6-ae9f-45785c5c9609

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Theorems.hex_35.hex_56.Thm_GlobalTheory_LatticePairSum_mem_lat
import Theorems.hex_cc.hex_a8.Thm_GlobalTheory_LatticePairSum_map_mulVec_incl
import Theorems.hex_b5.hex_e9.Thm_GlobalTheory_LatticePairSum_det_map_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
omit [IsDiscreteValuationRing O]
namespace GlobalTheory.LatticePairSum
theorem _root_.solution (B : Matrix (Fin r) (Fin r) O) (hB : B.det ≠ 0)
    (g₀ g₁ : GL (Fin r) K) (A₀ A₁ : Matrix (Fin r) (Fin r) O)
    (h₀ : A₀.map (algebraMap O K) =
      ((g₀⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * B.map (algebraMap O K))
    (h₁ : A₁.map (algebraMap O K) =
      ((g₁⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * B.map (algebraMap O K))
    (hr : LinearMap.range A₁.transpose.mulVecLin ≤ LinearMap.range A₀.transpose.mulVecLin) :
    lat O K (g₀ : Matrix (Fin r) (Fin r) K) ≤ lat O K (g₁ : Matrix (Fin r) (Fin r) K) := by
  classical
  have hcol : ∀ j, ∃ u : Fin r → O,
      A₀.transpose.mulVec u = A₁.transpose.mulVec (Pi.single j 1) := fun j => by
    obtain ⟨u, hu⟩ := hr (LinearMap.mem_range_self A₁.transpose.mulVecLin (Pi.single j 1))
    exact ⟨u, hu⟩
  choose u hu using hcol
  let U : Matrix (Fin r) (Fin r) O := Matrix.of fun i j => u j i
  have hU : A₁.transpose = A₀.transpose * U := by
    ext i j
    have := congrFun (hu j) i
    rw [Matrix.mulVec_single_one] at this
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, U] using this.symm
  have hU' : A₁ = U.transpose * A₀ := by
    rw [← Matrix.transpose_transpose A₁, hU, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hdetB : IsUnit (B.map (algebraMap O K)).det := (det_map_ne_zero B hB).isUnit
  have hmap : ((g₁⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) =
      U.transpose.map (algebraMap O K) * ((g₀⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) := by
    have h2 : ((g₁⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * B.map (algebraMap O K) =
        U.transpose.map (algebraMap O K) *
          ((g₀⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * B.map (algebraMap O K) := by
      rw [← h₁, hU', Matrix.map_mul, h₀, mul_assoc]
    have h3 := congrArg (· * (B.map (algebraMap O K))⁻¹) h2
    simpa only [mul_assoc, Matrix.mul_nonsing_inv _ hdetB, mul_one] using h3
  have hg : (g₀ : Matrix (Fin r) (Fin r) K) =
      (g₁ : Matrix (Fin r) (Fin r) K) * U.transpose.map (algebraMap O K) := by
    have e₁ : (g₁ : Matrix (Fin r) (Fin r) K) * ((g₁⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e₀ : ((g₀⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * (g₀ : Matrix (Fin r) (Fin r) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (g₀ : Matrix (Fin r) (Fin r) K)
        = (g₁ : Matrix (Fin r) (Fin r) K) * ((g₁⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) *
            (g₀ : Matrix (Fin r) (Fin r) K) := by rw [e₁, one_mul]
      _ = (g₁ : Matrix (Fin r) (Fin r) K) * U.transpose.map (algebraMap O K) := by
          rw [hmap, mul_assoc, mul_assoc, e₀, mul_one]
  intro v hv
  obtain ⟨x, rfl⟩ := mem_lat.1 hv
  refine mem_lat.2 ⟨U.transpose.mulVec x, ?_⟩
  rw [hg, ← Matrix.mulVec_mulVec, map_mulVec_incl]
end GlobalTheory.LatticePairSum
