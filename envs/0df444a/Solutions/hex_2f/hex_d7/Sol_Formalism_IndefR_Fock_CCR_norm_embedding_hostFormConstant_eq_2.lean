-- Prove2me | solution 2 for Formalism.IndefR.Fock.CCR.norm_embedding_hostFormConstant_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T02:39:46.887234+00:00
-- url     : https://prove2.me/submissions/43e788c1-20de-42a3-9b67-5fcd2e543c04

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.CCR
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem solution (D : D7) (τ : D.what₂.Tau) : ‖tauE D τ D.host.xi0‖ = (tauE D τ D.host.xi0).im := by
  have hg : (D.eTau τ).1.1.2 = 1 := (D.eTau τ).2
  have hs : tauE D τ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := by
    show D.host.φ₀ (D.host.sigmaOf (D.eTau τ).1 D.host.sqd) = _
    rw [D.host.gal_sqd]
    simp only [Formalism.BasicNotions.Host.sigmaOf, MulEquiv.apply_symm_apply, hg, Units.val_one,
      Int.cast_one, one_mul]
    exact D.host.φ₀_mem
  have hx : tauE D τ D.host.xi0 = ((1 / ((Ideal.absNorm D.host.ccK : ℝ) * Real.sqrt D.host.d) : ℝ) : ℂ) * Complex.I := by
    rw [Formalism.BasicNotions.Host.xi0, map_div₀, map_neg, map_one, map_mul, map_natCast, hs]
    set r : ℝ := (Ideal.absNorm D.host.ccK : ℝ) * Real.sqrt D.host.d with hr
    rw [show (Ideal.absNorm D.host.ccK : ℂ) * (Complex.I * (Real.sqrt D.host.d : ℂ)) = Complex.I * (r : ℂ) by
      rw [hr]; push_cast; ring]
    by_cases h0 : r = 0
    · simp [h0]
    · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast h0
      field_simp
      push_cast
      ring_nf
      rw [Complex.I_sq]
      simp [hr0]
  have hr : 0 ≤ 1 / ((Ideal.absNorm D.host.ccK : ℝ) * Real.sqrt D.host.d) := by positivity
  rw [hx, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

