-- Prove2me | solution 2 for GlobalTheory.HeatMod.defect_cancel
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:34:12.083485+00:00
-- url     : https://prove2.me/submissions/3ee6d490-cdca-491d-ac41-78cde2c372dd

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_4c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorFieldZero
import Definitions.hex_93.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantFieldConstCoeffsStatement
import Definitions.hex_e4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricSecondOrderOperatorOfCharacterForStatement
import Definitions.hex_98.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudFourierTermChartRestrictionIsWeightStatement
import Definitions.hex_41.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRaynaudTorusWeightFunctionSubConstMulStatement
import Definitions.hex_59.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRaynaudFourierTermSubSmulStatement
import Definitions.hex_b4.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaShiftFunctionalEqSubConstFnSmulStatement
import Definitions.hex_53.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeatOperatorPeriodDefectZero
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HeatMod
open GlobalTheory GlobalTheory.HeatMod
theorem _root_.solution {R X : Type} [CommRing R] [AddCommGroup X] (w : X → X →+ R) (π π' : X → R) (half : R)
    (h2 : 2 * half = 1) (hw1 : ∀ mu mu' α, w (mu + mu') α = w mu α + w mu' α) (hw2 : ∀ mu mu', w mu mu' = w mu' mu)
    (hπ' : ∀ mu mu', π' (mu + mu') = π' mu + π' mu') (hπ : ∀ mu mu', π (mu + mu') = π mu + π mu' + w mu' mu)
    (k : ℕ) (mu α : X) :
    0 = 2 * (k : R) * w mu α + 2 * (k : R) ^ 2 * π mu + 2 * (k : R) * π' mu +
      (-(2 * (k : R) * (π (α + k • mu) - half * w (α + k • mu) (α + k • mu))) - w (α + k • mu) (α + k • mu) -
        2 * π' (α + k • mu)) -
      (-(2 * (k : R) * (π α - half * w α α)) - w α α - 2 * π' α) := by
  have hw0 : ∀ a, w 0 a = 0 := by
    intro a; have := hw1 0 0 a; rw [add_zero] at this; linear_combination -this
  have hwk : ∀ (n : ℕ) a, w (n • mu) a = n * w mu a := by
    intro n a; induction n with
    | zero => simp [hw0]
    | succ n ih => rw [succ_nsmul, hw1, ih]; push_cast; ring
  have hπ0 : π 0 = 0 := by
    have := hπ 0 0; rw [add_zero, hw0] at this; linear_combination -this
  have hπ'0 : π' 0 = 0 := by
    have := hπ' 0 0; rw [add_zero] at this; linear_combination -this
  have hπk : ∀ n : ℕ, 2 * π (n • mu) + n * w mu mu = 2 * n * π mu + n ^ 2 * w mu mu := by
    intro n; induction n with
    | zero => simp [hπ0]
    | succ n ih => rw [succ_nsmul, hπ, map_nsmul, nsmul_eq_mul]; push_cast; linear_combination ih
  have hQk : ∀ n : ℕ, π' (n • mu) = n * π' mu := by
    intro n; induction n with
    | zero => simp [hπ'0]
    | succ n ih => rw [succ_nsmul, hπ', ih]; push_cast; ring
  have hP : π (α + k • mu) = π α + π (k • mu) + k * w mu α := by rw [hπ, hwk]
  have hW : w (α + k • mu) (α + k • mu) = w α α + 2 * k * w mu α + k ^ 2 * w mu mu := by
    rw [hw1, hwk]
    simp only [map_add, map_nsmul, nsmul_eq_mul]
    rw [hw2 α mu]; ring
  have hQ : π' (α + k • mu) = π' α + k * π' mu := by rw [hπ', hQk]
  rw [hP, hW, hQ]
  linear_combination (-(k:R) * (2 * k * w mu α + k ^ 2 * w mu mu)) * h2 + (k:R) * hπk k
