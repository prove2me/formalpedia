-- Prove2me | Definitions.hex_2b.hex_8d.Def_HeilGiraudinFiveOne
-- name    : HeilGiraudinFiveOne
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:26:52.934161+00:00
-- url     : https://prove2.me/theorems/2b8d4042-de66-52db-879e-69b27f0ed211
-- title:
--   Heilbronn Giraudin module GiraudinFiveOne
-- statement:
--   Module `GiraudinFiveOne` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinFiveOne.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_04.hex_78.Def_HeilGiraudinCompositeMoment
import Definitions.hex_e5.hex_b4.Def_HeilGiraudinFixedDet
import Definitions.hex_40.hex_dc.Def_HeilGiraudinZeroCount
import Definitions.hex_b0.hex_50.Def_HeilGiraudinSlabBounds

/-! Proposition 5.1 for the actual two-prime modulus and slab sampling law. -/
namespace Heilbronn.Giraudin

noncomputable section

open Matrix OAI.Problem355 OrbitSampling LiftingProbability PrimitiveNormal
open scoped BigOperators Matrix

set_option exponentiation.threshold 5000

private theorem coordinate_abs_le (x : Fin 3 → ℤ) (i : Fin 3) :
    |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
  change ‖(toEuclidean x).ofLp i‖ ≤ ‖toEuclidean x‖
  exact PiLp.norm_apply_le _ _

/-- Uniform composite row data for the two Smith forms in the construction. -/
def compositeRowData {r B₂ : ℕ} (hr : r.Prime) (hB : B₂.Prime) (hrB : r ≠ B₂)
    (A : Matrix (Fin 3) (Fin 3) ℤ)
    (a : PrimePowerData r 1260 (Matrix.transpose (matrixColumnResidues (r ^ 1260) A)))
    (b : PrimePowerData B₂ 1259 (Matrix.transpose (matrixColumnResidues (B₂ ^ 1259) A))) :
    ZeroDeterminantCount.RowData := by
  let E := r ^ a.e * B₂ ^ b.e
  let P := r ^ a.b * B₂ ^ b.b
  let h := giraudinMainModulus r B₂
  have he : 0 < E := Nat.mul_pos (pow_pos hr.pos _) (pow_pos hB.pos _)
  have hp : 0 < P := Nat.mul_pos (pow_pos hr.pos _) (pow_pos hB.pos _)
  have heh : E ≤ h := by
    dsimp [h]
    rw [giraudin_main_modulus_factor]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hr.pos a.e_le_k)
      (Nat.pow_le_pow_right hB.pos b.e_le_k)
  refine ⟨h, E, P * E, (rowLatticeAt h A).toIntSubmodule, he.trans_le heh, he,
    Nat.mul_pos hp he, heh, giraudin_rowLattice_multiple hr hB hrB A a b,
    giraudin_rowLattice_index hr hB hrB A a b, ?_, ?_⟩
  · have h₁ : (E : ℝ) ≤ h := by exact_mod_cast heh
    have h₂ : (E : ℝ) ≤ ((P * E : ℕ) : ℝ) := by
      exact_mod_cast (show E ≤ P * E from by simpa only [one_mul] using Nat.mul_le_mul_right E (show 1 ≤ P from hp))
    calc
      (E : ℝ)^3 = (E : ℝ) * (E : ℝ)^2 := by ring
      _ ≤ ((P * E : ℕ) : ℝ) * (h : ℝ)^2 := by gcongr
  · intro T R hER hnorm hprimitive
    have hb (x : Fin 3 → ℤ) (hx : x ∈ T) (i : Fin 3) :
        -(↑(2 * R) : ℤ) ≤ x i ∧ x i ≤ ↑(2 * R) := by
      have hh := abs_le.mp ((coordinate_abs_le x i).trans (hnorm x hx).le)
      exact_mod_cast hh
    have hm := composite_pairing_moment hr hB hrB A a b T (2 * R) hER hb
      (fun x hx => (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx))
    change (∑ x ∈ T, (PairingDivisor.pairingDivisor (rowLatticeAt h A) x : ℝ)^3) ≤
      2048 * (R : ℝ)^3 * ((P * E : ℕ) : ℝ)
    dsimp [h, P, E]
    rw [giraudin_main_modulus_factor]
    convert hm using 1
    push_cast
    ring

private theorem le_log_square {N : ℝ} (hN : 1 ≤ N) :
    Real.log (4 * N) / Real.log 2 ≤
      (2 / (Real.log 2) ^ 2) * (Real.log (2 * N)) ^ 2 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlower : Real.log (2 : ℝ) ≤ Real.log (2 * N) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hratio : 1 ≤ Real.log (2 * N) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa using hlower)
  have hscale : 4 * N ≤ (2 * N) ^ 2 := by nlinarith
  have h : Real.log (4 * N) ≤ 2 * Real.log (2 * N) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hscale
  calc
    _ ≤ (2 * Real.log (2 * N)) / Real.log 2 := div_le_div_of_nonneg_right h hlog2.le
    _ = 2 * (Real.log (2 * N) / Real.log 2) := by ring
    _ ≤ 2 * (Real.log (2 * N) / Real.log 2) ^ 2 := by nlinarith
    _ = _ := by ring

/-- Weight for the column residues modulo the auxiliary prime. -/
def slabMatrixWeight {q h : ℕ} [Fact q.Prime] (aux : AuxiliarySampling.Law q (2 * h))
    (A : Matrix (Fin 3) (Fin 3) ℤ) : ℝ :=
  auxiliaryWeight q aux.size aux.weight aux.sets (A.map (Int.castRingHom (ZMod q))).col

/-- The constant combines the two independent determinant cases. -/
def slabCountConstant : ℝ :=
  2 * ZeroGlobalCount.countConstant 8 (2 * 8000^2) (4 * 8000) / (Real.log 2)^2 +
    8 * (FixedDetReduction.anisotropicConstant * 1000^6 * 144) * 3^2 * 4^6

theorem slabCountConstant_nonneg : 0 ≤ slabCountConstant := by
  unfold slabCountConstant
  have hz := ZeroGlobalCount.countConstant_nonneg (Ca := 8) (Cg := 2 * 8000^2)
    (Cd := 4 * 8000) (by norm_num) (by norm_num) (by norm_num)
  have hn := FixedDetReduction.anisotropicConstant_pos.le
  positivity

/-- Fixed-determinant weighted count, including the singular fibre with distinct projections. -/
theorem slab_fixed_det_count {r B₂ q N : ℕ} (hr : r.Prime) (hB : B₂.Prime) (hrB : r ≠ B₂)
    [Fact q.Prime] (hN : 1 ≤ N)
    (hparam : giraudinMainModulus r B₂ ^ 6 < q)
    (A₀ : Matrix (Fin 3) (Fin 3) ℤ)
    (a : PrimePowerData r 1260 (Matrix.transpose (matrixColumnResidues (r ^ 1260) A₀)))
    (b : PrimePowerData B₂ 1259 (Matrix.transpose (matrixColumnResidues (B₂ ^ 1259) A₀)))
    (aux : AuxiliarySampling.Law q (2 * giraudinMainModulus r B₂))
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ)) (t : ℤ) (ht : |t| < (q : ℤ))
    (hdet : ∀ A ∈ S, A.det = t)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ rowLatticeAt (giraudinMainModulus r B₂) A₀)
    (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ ((2 * N : ℕ) : ℤ)) :
    (∑ A ∈ S, slabMatrixWeight aux A) ≤
      slabCountConstant * (Real.log (2 * (N : ℝ)))^2 * (N : ℝ)^6 /
        ((((r ^ a.b * B₂ ^ b.b) * (r ^ a.e * B₂ ^ b.e) : ℕ) : ℝ))^2 := by
  let D := compositeRowData hr hB hrB A₀ a b
  change (∑ A ∈ S, slabMatrixWeight aux A) ≤
    slabCountConstant * (Real.log (2 * (N : ℝ)))^2 * (N : ℝ)^6 / (D.I : ℝ)^2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hI : (0 : ℝ) < D.I := by exact_mod_cast D.I_pos
  let C₀ := ZeroGlobalCount.countConstant 8 (2 * 8000^2) (4 * 8000)
  let C₁ : ℝ := FixedDetReduction.anisotropicConstant * 1000^6 * 144
  have hC₀ : 0 ≤ C₀ := ZeroGlobalCount.countConstant_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg FixedDetReduction.anisotropicConstant_pos.le (by norm_num)) (by norm_num)
  have hzconst : 2 * C₀ / (Real.log 2)^2 ≤ slabCountConstant := by
    change _ ≤ _ + 8 * C₁ * (3:ℝ)^2 * 4^6
    exact le_add_of_nonneg_right (by positivity)
  have hnconst : 8 * C₁ * (3:ℝ)^2 * 4^6 ≤ slabCountConstant := by
    change _ ≤ 2 * C₀ / (Real.log 2)^2 + _
    exact le_add_of_nonneg_left (by positivity)
  by_cases ht₀ : t = 0
  · have hq' : D.E < q := calc
      D.E ≤ D.h := D.E_le_h
      _ ≤ D.h ^ 6 := by simpa using Nat.pow_le_pow_right (show 0 < D.h from D.h_one) (show 1 ≤ 6 by decide)
      _ < q := hparam
    have hEq : IsUnit (D.E : ZMod q) := by
      rw [isUnit_iff_ne_zero, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt D.E_pos hq'
    have hqr : (D.h : ℝ)^6 ≤ q := by
      exact_mod_cast (show D.h^6 ≤ q from hparam.le)
    have hzero := ZeroGlobalCount.weighted_count_le_log D q N hN hEq hqr S
      (slabMatrixWeight aux) 8 (2 * 8000^2) (4 * 8000) (by norm_num) (by norm_num) (by norm_num)
      (fun A _ => Sampling.auxiliaryWeight_nonneg q aux.size aux.weight aux.sets aux.weight_nonneg _)
      (fun A hA => (hdet A hA).trans ht₀) hrows hheight hproj hbound
      (fun A _ hweights => by
        obtain ⟨ω, hw⟩ := aux.exists_outcome_of_weight_pos
          (A.map (Int.castRingHom (ZMod q))).col hweights
        exact ⟨aux.sets ω, aux.isCap ω, hw⟩)
      (fun A _ hAI => aux.weight_le_eight _ hAI)
      (fun A _ => aux.slab_weight_le_all _)
      (fun A _ hd => aux.slab_weight_le_distinct _ hd)
      (fun A _ x hx hxker hAI hw => by
        by_contra! hs
        have hxbound (i : Fin 3) : |x i| ≤ ((2 * D.h : ℕ) : ℤ) := by
          exact_mod_cast ((coordinate_abs_le x i).trans hs)
        have hred := (Int.castRingHom (ZMod q)).map_mulVec A x
        rw [hxker] at hred
        have hker' : (A.map (Int.castRingHom (ZMod q))).mulVec (fun i => (x i : ZMod q)) = 0 := by
          funext i
          change ((A.map (Int.castRingHom (ZMod q))) *ᵥ
            ((Int.castRingHom (ZMod q)) ∘ x)) i = 0
          exact (hred i).symm.trans (map_zero (Int.castRingHom (ZMod q)))
        exact aux.matrix_short_kernel_excluded _ hw hAI x hxbound hx.ne_zero hker')
    calc
      _ ≤ C₀ * (N : ℝ)^6 / (D.I : ℝ)^2 * (Real.log (4 * (N : ℝ)) / Real.log 2) := hzero
      _ ≤ C₀ * (N : ℝ)^6 / (D.I : ℝ)^2 *
          ((2 / (Real.log 2)^2) * (Real.log (2 * (N : ℝ)))^2) :=
        mul_le_mul_of_nonneg_left (le_log_square hNr) (by positivity)
      _ = (2 * C₀ / (Real.log 2)^2) * (Real.log (2 * (N : ℝ)))^2 *
          (N : ℝ)^6 / (D.I : ℝ)^2 := by ring
      _ ≤ _ := by gcongr
  · have : NeZero D.h := ⟨Nat.ne_of_gt D.h_one⟩
    have hnorm : ∀ A ∈ S, ∀ i, ‖IntegralPlaneLattice.castVec (A i)‖ ≤ 4 * (N : ℝ) := by
      intro A hA i
      have hcoord (j : Fin 3) : |IntegralPlaneLattice.castVec (A i) j| ≤ 2 * (N : ℝ) := by
        change |(A i j : ℝ)| ≤ _
        have hcast : (↑|A i j| : ℝ) ≤ (↑(((2 * N : ℕ) : ℤ)) : ℝ) :=
          Int.cast_le.mpr (hbound A hA i j)
        simpa only [Int.cast_abs, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
          Nat.cast_mul, Nat.cast_ofNat] using hcast
      have hl := LatticeCoordinates.euclidean_norm_le_of_coord_bound
        (IntegralPlaneLattice.castVec (A i)) (2 * (N : ℝ)) (by positivity) hcoord
      simp only [Fintype.card_fin, Nat.cast_ofNat] at hl
      exact hl.trans (by
        have hs : Real.sqrt (3 : ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
        nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 2 * (N : ℝ) by positivity)])
    have hc := RowLatticeFixedDet.card_le D.h (A₀.map (Int.castRingHom (ZMod D.h)))
      (4 * (N : ℝ)) (by linarith) S hrows hnorm t ht₀ hdet
    have hidx : (rowLatticeAt D.h A₀).index = D.I := D.index_eq
    rw [show RowLattice.integerRowLattice D.h (A₀.map (Int.castRingHom (ZMod D.h))) =
      rowLatticeAt D.h A₀ from rfl, hidx] at hc
    have hlog : Real.log (2 * (4 * (N : ℝ))) ≤ 3 * Real.log (2 * (N : ℝ)) := by
      have hs : 2 * (4 * (N : ℝ)) ≤ (2 * (N : ℝ))^3 := by nlinarith [sq_nonneg ((N : ℝ) - 1), mul_nonneg (sub_nonneg.mpr hNr) (sq_nonneg (N : ℝ))]
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hs
    calc
      (∑ A ∈ S, slabMatrixWeight aux A) ≤ ∑ _A ∈ S, (8 : ℝ) := by
        apply Finset.sum_le_sum
        intro A hA
        apply aux.weight_le_eight
        exact SmallDeterminantWeight.affineIndependent_columns A ((hdet A hA).symm ▸ ht₀)
          (by rwa [hdet A hA])
      _ = 8 * (S.card : ℝ) := by simp [mul_comm]
      _ ≤ 8 * (C₁ * Real.log (2 * (4 * (N : ℝ)))^2 * (4 * (N : ℝ))^6 / (D.I : ℝ)^2) :=
        mul_le_mul_of_nonneg_left hc (by norm_num)
      _ ≤ 8 * (C₁ * (3 * Real.log (2 * (N : ℝ)))^2 * (4 * (N : ℝ))^6 / (D.I : ℝ)^2) := by
        have hh : 1 ≤ 2 * (4 * (N : ℝ)) := by linarith
        gcongr
        exact Real.log_nonneg hh
      _ = (8 * C₁ * 3^2 * 4^6) * (Real.log (2 * (N : ℝ)))^2 * (N : ℝ)^6 /
          (D.I : ℝ)^2 := by ring
      _ ≤ _ := by gcongr

#print axioms slab_fixed_det_count

end
end Heilbronn.Giraudin


