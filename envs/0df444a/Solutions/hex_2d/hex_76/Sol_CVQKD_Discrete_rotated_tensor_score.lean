-- Prove2me | solution 1 for CVQKD.Discrete.rotated_tensor_score
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:41:40.956408+00:00
-- url     : https://prove2.me/submissions/0544c258-efee-496a-aad5-9904eaf64c92

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_33.hex_23.Thm_CVQKD_Discrete_lift_mass
import Theorems.hex_e9.hex_6e.Thm_CVQKD_Discrete_measurable_tuple_field
import Theorems.hex_61.hex_05.Thm_CVQKD_Discrete_packRows_coherent
import Theorems.hex_18.hex_93.Thm_CVQKD_Discrete_tensor_score_scalar
import Theorems.hex_da.hex_79.Thm_CVQKD_Heterodyne_abAction_opticalCoherent

noncomputable section

section
/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {n m : ℕ}

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem joint_tensor_score {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Fin n → ℂ)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i)
    (ψ : EveSpace (Occupation (ABModes n)) H) (R : H →L[ℂ] G)
    (A : TupleSpace n →L[ℂ] Space (ABModes n)) :
    ∑ r, samplePrice s h a q y r * mass (R (eveBra (A (tupleSample L r)) ψ)) ≤
      (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x, fieldPrice s h a y x *
        mass (R (eveBra (A (tupleCoherent x)) ψ)) := by
  apply lift_mass
  · intro e
    simp only [← adjoint_inner_left R, inner_eveBra, ← adjoint_inner_right A]
    exact measurable_tuple_field _ _ _ _ _
  · intro e
    simp only [← adjoint_inner_left R, inner_eveBra, ← adjoint_inner_right A]
    exact tensor_score_scalar hs hh a q L y c hc hL _
end CVQKD.Discrete
end

/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m : ℕ}
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (a : ℝ)
    (q : Fin m → ℂ) (L : Levels m →L[ℂ] Levels m) (y : Outcome n)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hL : ∀ i, ‖(phasedMap s h a (y i) q L).comp (scoreFactor m s h a (y i))‖ ^ 2 ≤ c i)
    (ψ : EveSpace (Occupation (ABModes n)) H) (R : H →L[ℂ] G) (U : ModeUnitary n) :
    ∑ r, samplePrice s h a q (WithLp.ofLp y) r *
      mass (R (eveBra (abAction n U (recordSample L r y)) ψ)) ≤
      (∏ i, ENNReal.ofReal (c i)) * ∫⁻ x : Outcome n, fieldPrice s h a (WithLp.ofLp y)
        (WithLp.ofLp x) * mass (R (recordVector ψ (recordAction n U (x,y)))) := by
  let A := (abAction n U).toLinearIsometry.toContinuousLinearMap.comp (packRows y)
  refine (joint_tensor_score hs hh a q L (WithLp.ofLp y) c hc hL ψ R A).trans_eq ?_
  congr 1
  let e := (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm
  have hm : MeasurePreserving e volume volume := complex_volume_preserving_ofLp (Fin n)
  have hchange (f : (Fin n → ℂ) → ℝ≥0∞) : (∫⁻ x, f x) = ∫⁻ x, f (e x) := by
    rw [← hm.map_eq, e.measurableEmbedding.lintegral_map]
  rw [hchange]
  apply lintegral_congr
  intro x
  change fieldPrice s h a (WithLp.ofLp y) (WithLp.ofLp x) *
    mass (R (eveBra (abAction n U (packRows y (tupleCoherent (WithLp.ofLp x)))) ψ)) = _
  rw [packRows_coherent, abAction_opticalCoherent]
  rfl
