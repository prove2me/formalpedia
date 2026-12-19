-- Prove2me | Definitions.hex_ee.hex_82.Def_CVQKD_Components_SqueezedCoherent
-- name    : CVQKD_Components_SqueezedCoherent
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:21.536341+00:00
-- url     : https://prove2.me/theorems/ee825a32-7f16-5666-b53e-40b18e81d711
-- title:
--   CVQKD definitions for Components / SqueezedCoherent
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.SqueezedCoherent` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual squeezed coherent vectors in the completed two-mode occupation space. Their construction uses a convergent diagonal ket series and the already constructed local Weyl displacements, with every phase retained. Specifically, it provides `displacedSqueezedVacuum_kernel`, `squeezedCoherent`, `squeezedCoherent_kernel`, `squeezedCoherent_opticalKernel`, `squeezedVacuum`, `squeezedVacuum_hasSum`, `squeezedVacuum_kernel`, `squeezedVacuum_series_summable`, `squeezedVacuum_term_kernel`, `squeezingKernel`, and 11 further auxiliary declarations (21 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.SqueezedCoherent` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/SqueezedCoherent.lean#L12-L167

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

/-! Actual squeezed coherent vectors in the completed two-mode occupation
space. Their construction uses a convergent diagonal ket series and the
already constructed local Weyl displacements, with every phase retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne

def squeezingScale (z : ℂ) : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)

theorem squeezingScale_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < squeezingScale z := by
  apply Real.sqrt_pos.mpr
  nlinarith [norm_nonneg z]

theorem squeezingScale_sq {z : ℂ} (hz : ‖z‖ < 1) :
    squeezingScale z ^ 2 = 1 - ‖z‖ ^ 2 := by
  exact Real.sq_sqrt (by nlinarith [norm_nonneg z])

theorem squeezingScale_sq_complex {z : ℂ} (hz : ‖z‖ < 1) :
    (squeezingScale z : ℂ) ^ 2 = 1 - z * conj z := by
  rw [← Complex.ofReal_pow, squeezingScale_sq hz, Complex.ofReal_sub,
    Complex.ofReal_one, oneMode_norm_sq_cast]

theorem squeezingScale_neg (z : ℂ) : squeezingScale (-z) = squeezingScale z := by
  simp only [squeezingScale, norm_neg]

theorem squeezedVacuum_series_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => z ^ k • twoModeBasis (k,k)) := by
  apply Summable.of_norm
  simpa only [norm_smul, norm_pow, twoModeBasis_norm, mul_one] using
    (hasSum_geometric_of_lt_one (norm_nonneg z) hz).summable

def squeezedVacuum (z : ℂ) : Space (ABModes 1) :=
  (squeezingScale z : ℂ) • ∑' k : ℕ, z ^ k • twoModeBasis (k,k)

theorem squeezedVacuum_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => ((squeezingScale z : ℂ) * z ^ k) • twoModeBasis (k,k))
      (squeezedVacuum z) := by
  simpa only [smul_smul, squeezedVacuum] using
    (squeezedVacuum_series_summable hz).hasSum.const_smul (squeezingScale z : ℂ)

theorem twoOccupation_diagonal_weight (k : ℕ) :
    occupationWeight (twoOccupation (k,k)) = (k.factorial : ℝ) := by
  simp only [occupationWeight, occupationFactorial_prod, Fintype.prod_prod_type,
    Fin.prod_univ_one, Fin.prod_univ_two, twoOccupation_zero, twoOccupation_one, Nat.cast_mul]
  rw [← pow_two, Real.sqrt_sq (Nat.cast_nonneg _)]

theorem twoModeCoeff_diagonal (u : ℂ × ℂ) (k : ℕ) :
    opticalCoeff (twoModeAmplitude u) (twoOccupation (k,k)) =
      (Real.exp (-(‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / 2) : ℂ) *
        (u.1 * u.2) ^ k / (k.factorial : ℂ) := by
  rw [opticalCoeff, twoModeAmplitude_norm_sq, exponentialCoeff, twoOccupation_diagonal_weight]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_two,
    twoModeAmplitude_zero, twoModeAmplitude_one, twoOccupation_zero, twoOccupation_one,
    mul_pow, Complex.ofReal_natCast]
  ring

theorem squeezedVacuum_term_kernel (z : ℂ) (u : ℂ × ℂ) (k : ℕ) :
    inner ℂ (twoModeCoherent u) (((squeezingScale z : ℂ) * z ^ k) • twoModeBasis (k,k)) =
      ((squeezingScale z : ℂ) * (Real.exp (-(‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / 2) : ℂ)) *
        ((z * conj u.1 * conj u.2) ^ k / (k.factorial : ℂ)) := by
  rw [inner_smul_right, twoModeBasis_eq_ket]
  change ((squeezingScale z : ℂ) * z ^ k) *
    inner ℂ (opticalCoherent (twoModeAmplitude u)) (occupationKet (twoOccupation (k,k))) = _
  rw [opticalCoherent_inner_occupationKet, twoModeCoeff_diagonal]
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, map_natCast, mul_pow]
  ring

theorem squeezedVacuum_kernel {z : ℂ} (hz : ‖z‖ < 1) (u : ℂ × ℂ) :
    inner ℂ (twoModeCoherent u) (squeezedVacuum z) =
      (squeezingScale z : ℂ) * Complex.exp
        (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 : ℝ) : ℂ) / 2 + z * conj u.1 * conj u.2) := by
  have h := (innerSL ℂ (twoModeCoherent u)).hasSum (squeezedVacuum_hasSum hz)
  change HasSum (fun k : ℕ => inner ℂ (twoModeCoherent u)
    (((squeezingScale z : ℂ) * z ^ k) • twoModeBasis (k,k)))
      (inner ℂ (twoModeCoherent u) (squeezedVacuum z)) at h
  simp only [squeezedVacuum_term_kernel] at h
  have he := (NormedSpace.expSeries_div_hasSum_exp (z * conj u.1 * conj u.2)).mul_left
    ((squeezingScale z : ℂ) * (Real.exp (-(‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) / 2) : ℂ))
  rw [← Complex.exp_eq_exp_ℂ] at he
  have hh := h.unique he
  rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add] at hh
  convert hh using 1
  push_cast
  rfl

def squeezingShift (z : ℂ) (u : ℂ × ℂ) : ℂ × ℂ :=
  ((u.1 + z * conj u.2) / (squeezingScale z : ℂ),
   (u.2 + z * conj u.1) / (squeezingScale z : ℂ))

def squeezedCoherent (z : ℂ) (u : ℂ × ℂ) : Space (ABModes 1) :=
  twoModeDisplacement (squeezingShift z u) (squeezedVacuum z)

def squeezingKernel (z : ℂ) (u v : ℂ × ℂ) : ℂ :=
  (squeezingScale z : ℂ) * Complex.exp
    (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 : ℝ) : ℂ) / 2 +
      z * conj u.1 * conj u.2 - conj z * v.1 * v.2 +
      (squeezingScale z : ℂ) * (conj u.1 * v.1 + conj u.2 * v.2))

theorem squeezingShift_first {z : ℂ} (hz : ‖z‖ < 1) (u : ℂ × ℂ) :
    (squeezingShift z u).1 - z * conj (squeezingShift z u).2 = (squeezingScale z : ℂ) * u.1 := by
  have hs : (squeezingScale z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (squeezingScale_pos hz).ne'
  simp only [squeezingShift, map_div₀, map_add, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply]
  field_simp [hs]
  linear_combination -u.1 * squeezingScale_sq_complex hz

theorem squeezingShift_second {z : ℂ} (hz : ‖z‖ < 1) (u : ℂ × ℂ) :
    (squeezingShift z u).2 - z * conj (squeezingShift z u).1 = (squeezingScale z : ℂ) * u.2 := by
  have hs : (squeezingScale z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (squeezingScale_pos hz).ne'
  simp only [squeezingShift, map_div₀, map_add, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply]
  field_simp [hs]
  linear_combination -u.2 * squeezingScale_sq_complex hz

theorem squeezingShift_constant {z : ℂ} (hz : ‖z‖ < 1) (u : ℂ × ℂ) :
    -((‖(squeezingShift z u).1‖ ^ 2 + ‖(squeezingShift z u).2‖ ^ 2 : ℝ) : ℂ) / 2 +
      z * conj (squeezingShift z u).1 * conj (squeezingShift z u).2 =
        -((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 : ℝ) : ℂ) / 2 - conj z * u.1 * u.2 := by
  have hs : (squeezingScale z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (squeezingScale_pos hz).ne'
  simp only [Complex.ofReal_add, oneMode_norm_sq_cast, squeezingShift,
    map_div₀, map_add, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  field_simp [hs]
  linear_combination (u.1 * conj u.1 + u.2 * conj u.2 + 2 * conj z * u.1 * u.2) *
    squeezingScale_sq_complex hz

theorem displacedSqueezedVacuum_kernel {z : ℂ} (hz : ‖z‖ < 1) (m u : ℂ × ℂ) :
    inner ℂ (twoModeCoherent u) (twoModeDisplacement m (squeezedVacuum z)) =
      (squeezingScale z : ℂ) * Complex.exp
        (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 : ℝ) : ℂ) / 2 + z * conj u.1 * conj u.2 +
          conj u.1 * (m.1 - z * conj m.2) + conj u.2 * (m.2 - z * conj m.1) +
          (-((‖m.1‖ ^ 2 + ‖m.2‖ ^ 2 : ℝ) : ℂ) / 2 + z * conj m.1 * conj m.2)) := by
  have hi := (twoModeDisplacement m).inner_map_map
    ((twoModeDisplacement m).symm (twoModeCoherent u)) (squeezedVacuum z)
  rw [LinearIsometryEquiv.apply_symm_apply] at hi
  rw [hi, twoModeDisplacement_symm_coherent, inner_smul_left, squeezedVacuum_kernel hz]
  simp only [weylPhase, map_mul, ← Complex.exp_conj]
  calc
    _ = (squeezingScale z : ℂ) *
      (Complex.exp (conj ((-m.1 * conj u.1 - conj (-m.1) * u.1) / 2)) *
       Complex.exp (conj ((-m.2 * conj u.2 - conj (-m.2) * u.2) / 2)) *
       Complex.exp (-((‖u.1 - m.1‖ ^ 2 + ‖u.2 - m.2‖ ^ 2 : ℝ) : ℂ) / 2 +
         z * conj (u.1 - m.1) * conj (u.2 - m.2))) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 2
      simp only [map_div₀, map_sub, map_mul, map_neg, map_ofNat, starRingEnd_self_apply,
        Complex.ofReal_add, oneMode_norm_sq_cast]
      ring

theorem squeezedCoherent_kernel {z : ℂ} (hz : ‖z‖ < 1) (u v : ℂ × ℂ) :
    inner ℂ (twoModeCoherent u) (squeezedCoherent z v) = squeezingKernel z u v := by
  rw [squeezedCoherent, displacedSqueezedVacuum_kernel hz, squeezingShift_first hz,
    squeezingShift_second hz, squeezingShift_constant hz, squeezingKernel]
  congr 2
  push_cast
  ring

theorem squeezedCoherent_opticalKernel {z : ℂ} (hz : ‖z‖ < 1)
    (α : Amplitudes (ABModes 1)) (v : ℂ × ℂ) :
    inner ℂ (opticalCoherent α) (squeezedCoherent z v) =
      squeezingKernel z (α (0,0), α (0,1)) v := by
  have h := squeezedCoherent_kernel hz (α (0,0), α (0,1)) v
  simpa only [twoModeCoherent, twoModeAmplitude_eq] using h

end CVQKD.Components


