-- Prove2me | Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
-- name    : CVQKD_Discrete_FockColumns
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:28.789484+00:00
-- url     : https://prove2.me/theorems/4346bfa5-251f-55b7-b13d-8d1cc5d85696
-- title:
--   CVQKD definitions for Discrete / FockColumns
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.FockColumns` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Full one-mode vectors with Bargmann functions exp(tz) z^k / √(k!). The power series is handled in the existing occupation Hilbert space. Specifically, it provides `Mode`, `bargmann`, `bargmann_apply`, `bargmann_coherent`, `bargmann_ext`, `inner_raisedKet`, `raiseCoeff`, `raiseCoeff_norm_sq`, `raiseCoeff_summable`, `raisedKet`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.FockColumns` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/FockColumns.lean#L12-L94

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent

/-! Full one-mode vectors with Bargmann functions exp(tz) z^k / √(k!).
The power series is handled in the existing occupation Hilbert space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
namespace CVQKD.Discrete

abbrev Mode := Space (Fin 1)

def rootFac (k : ℕ) : ℝ := Real.sqrt k.factorial

theorem rootFac_pos (k : ℕ) : 0 < rootFac k :=
  Real.sqrt_pos.mpr (by exact_mod_cast k.factorial_pos)

theorem rootFac_ne (k : ℕ) : (rootFac k : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rootFac_pos k).ne'

theorem rootFac_sq (k : ℕ) : rootFac k ^ 2 = k.factorial :=
  Real.sq_sqrt (by positivity)

theorem rootFac_sq_cast (k : ℕ) : (rootFac k : ℂ) ^ 2 = k.factorial := by
  exact_mod_cast rootFac_sq k

/-- Entire evaluation, with the conjugation on the bra amplitude. -/
def bargmann (z : ℂ) : Mode →L[ℂ] ℂ :=
  (Real.exp (‖z‖ ^ 2 / 2) : ℂ) • innerSL ℂ (oneModeCoherent (conj z))

theorem bargmann_apply (z : ℂ) (v : Mode) : bargmann z v =
    (Real.exp (‖z‖ ^ 2 / 2) : ℂ) * inner ℂ (oneModeCoherent (conj z)) v := rfl

theorem bargmann_ext {u v : Mode} (h : ∀ z, bargmann z u = bargmann z v) : u = v := by
  apply eq_of_optical_inner_eq
  intro α
  have he := h (conj (α 0))
  rw [bargmann_apply, bargmann_apply] at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (‖conj (α 0)‖ ^ 2 / 2)))
  simpa only [oneModeCoherent, starRingEnd_self_apply, oneModeAmplitude_eq] using he

theorem bargmann_coherent (z t : ℂ) : bargmann z (oneModeCoherent t) =
    Complex.exp (-((‖t‖ ^ 2 : ℝ) : ℂ) / 2 + z * t) := by
  rw [bargmann_apply, oneModeCoherent_inner, Complex.ofReal_exp, ← Complex.exp_add,
    starRingEnd_self_apply, RCLike.norm_conj]
  congr 1
  push_cast
  ring

/-- Coefficients of an untruncated creation exponential on the kth number ket. -/
def raiseCoeff (t : ℂ) (i k : ℕ) : ℂ :=
  if k ≤ i then (rootFac i : ℂ) / rootFac k * (t ^ (i - k) / (i - k).factorial) else 0

theorem raiseCoeff_norm_sq (t : ℂ) (k n : ℕ) :
    ‖raiseCoeff t (n + k) k‖ ^ 2 = ((n + k).choose k : ℝ) *
      (‖t‖ ^ 2) ^ n / n.factorial := by
  have hf : ((n + k).factorial : ℝ) = ((n + k).choose k : ℝ) * n.factorial * k.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n k).symm
  simp only [raiseCoeff, if_pos (Nat.le_add_left k n), Nat.add_sub_cancel, norm_mul,
    norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
    mul_pow, div_pow, sq_abs, rootFac_sq, hf]
  rw [← pow_mul, mul_comm n 2, pow_mul]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem raiseCoeff_summable (t : ℂ) (k : ℕ) :
    Summable (fun i => ‖raiseCoeff t i k‖ ^ 2) := by
  apply (summable_nat_add_iff k).mp
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((Real.summable_pow_div_factorial (2 * ‖t‖ ^ 2)).mul_left (2 ^ k))
  rw [raiseCoeff_norm_sq, mul_pow, ← mul_div_assoc, ← mul_assoc, ← pow_add, add_comm k]
  have h : ((n + k).choose k : ℝ) ≤ 2 ^ (n + k) := by
    exact_mod_cast Nat.choose_le_two_pow (n + k) k
  gcongr

def raisedKet (t : ℂ) (k : ℕ) : Mode :=
  oneModeBasis.repr.symm ⟨fun i => raiseCoeff t i k,
    memℓp_gen (by simpa using raiseCoeff_summable t k)⟩

theorem inner_raisedKet (t : ℂ) (i k : ℕ) :
    inner ℂ (oneModeBasis i) (raisedKet t k) = raiseCoeff t i k := by
  rw [← oneModeBasis.repr_apply_apply, raisedKet, LinearIsometryEquiv.apply_symm_apply]

end CVQKD.Discrete


