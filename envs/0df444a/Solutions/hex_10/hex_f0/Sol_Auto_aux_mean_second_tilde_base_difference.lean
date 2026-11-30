-- Prove2me | solution 1 for Auto.aux_mean_second_tilde_base_difference
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:43:23.018037+00:00
-- url     : https://prove2.me/submissions/37661c74-fa97-47d1-a95a-a1c8e99a6b14

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8b.hex_5b.Thm_Auto_smoothDecay2
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo
public import Theorems.hex_21.hex_74.Thm_Auto_meanValueBumpEstimate
public import Theorems.hex_8e.hex_b9.Thm_Auto_aux_secondGaussianMultiplier_hasCompactSupport
public import Theorems.hex_39.hex_a5.Thm_Auto_secondGaussianEstimate
public import Theorems.hex_2a.hex_f7.Thm_Auto_aux_mean_maxUpTo_le
public import Theorems.hex_22.hex_03.Thm_Auto_aux_mean_second_tilde_support
public import Theorems.hex_aa.hex_09.Thm_Auto_aux_mean_profile_comp_two_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (phi phiHat : ℝ → ℂ) (hphiW0 : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi) (hc : 0 < c)
    (mu lambda t nu : ℝ) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (hlambdaEq : lambda = 1 / 2)
    (ht : Real.sqrt 3 / 2 ≤ t) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (x y : ℝ) :
    ‖FourierTransformInv.fourierInv
        (fun xi : ℝ => secondGaussianMultiplier phiHat mu lambda t nu (2 * xi)) (x + y) -
      FourierTransformInv.fourierInv
        (fun xi : ℝ => secondGaussianMultiplier phiHat mu lambda t nu (2 * xi)) x‖ ≤
      C_meanValueBumpEstimate N *
        (c * aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N) *
        min 1 (2 * Real.pi * |y|) *
          (bracketBump (x + y) ^ N + bracketBump x ^ N) := by
  let R : ℝ → ℂ := secondGaussianMultiplier phiHat mu lambda t nu
  let T : ℝ → ℂ := fun xi : ℝ => R (2 * xi)
  have hlambdaPos : 0 < lambda := hmu.trans_le hmulambda
  have hRcont : ContDiff ℝ N R := by
    simpa only [R] using
      (secondGaussianEstimate c N phi phiHat hphiW0 hphiHat hc mu lambda t nu hmu hmulambda
        hlambda ht hnu hplateau hphi hsupp hphiBound).1
  have hRcompact : HasCompactSupport R := by
    simpa only [R] using
      aux_secondGaussianMultiplier_hasCompactSupport phiHat mu lambda t nu hlambdaPos.ne' hsupp
  have hTcont : ContDiff ℝ N T := by
    dsimp [T]
    exact hRcont.comp (by fun_prop)
  have hTsupp : tsupport T ⊆ Set.Icc (-1 : ℝ) 1 := by
    dsimp [T, R]
    exact aux_mean_second_tilde_support phiHat mu lambda t nu hlambdaEq hsupp
  have hTcompact : HasCompactSupport T :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hTsupp
  let P : ℝ := aux_maxUpTo (fun m : ℕ =>
    ((2 * Real.pi)⁻¹ : ℝ) ^ m *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m T xi‖)) N
  have hPm (m : ℕ) (hm : m ≤ N) :
      ((2 * Real.pi)⁻¹ : ℝ) ^ m *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m T xi‖) ≤
        c * ((2 : ℝ) ^ m * C_secondGaussianEstimate m) := by
    have hRm : ((2 * Real.pi)⁻¹ : ℝ) ^ m *
        sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m R xi‖) ≤
          c * C_secondGaussianEstimate m := by
      have hsecond := secondGaussianEstimate c m phi phiHat hphiW0 hphiHat hc mu lambda t nu
        hmu hmulambda hlambda ht hnu hplateau
        (hphi.of_le (by exact_mod_cast hm)) hsupp
        (fun k hk z => hphiBound k (hk.trans hm) z)
      calc
        ((2 * Real.pi)⁻¹ : ℝ) ^ m *
            sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m R xi‖) ≤
          ((2 * Real.pi)⁻¹ : ℝ) ^ m *
            max (∫ xi : ℝ, ‖iteratedDeriv m R xi‖)
              (sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m R xi‖)) := by
                gcongr
                exact le_max_right _ _
        _ ≤ c * C_secondGaussianEstimate m := by
          simpa only [R] using hsecond.2
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ m *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m T xi‖) ≤
        (2 : ℝ) ^ m * (c * C_secondGaussianEstimate m) := by
          simpa only [T] using
            aux_mean_profile_comp_two_le m R (hRcont.of_le (by exact_mod_cast hm)) hRcompact
              (c * C_secondGaussianEstimate m) hRm
      _ = c * ((2 : ℝ) ^ m * C_secondGaussianEstimate m) := by ring
  have hP : P ≤ c * aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N := by
    dsimp [P]
    apply aux_mean_maxUpTo_le
    intro m hm
    calc
      ((2 * Real.pi)⁻¹ : ℝ) ^ m *
          sSup (Set.range fun xi : ℝ => ‖iteratedDeriv m T xi‖) ≤
        c * ((2 : ℝ) ^ m * C_secondGaussianEstimate m) := hPm m hm
      _ ≤ c * aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N :=
        mul_le_mul_of_nonneg_left
          (aux_le_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) hm) hc.le
  have hbase := meanValueBumpEstimate N (by omega)
    (FourierTransformInv.fourierInv T) T
    ((smoothDecay2 N hN T hTcont hTcompact).1) rfl hTsupp hTcont x y
  change ‖FourierTransformInv.fourierInv T (x + y) -
      FourierTransformInv.fourierInv T x‖ ≤ _
  calc
    ‖FourierTransformInv.fourierInv T (x + y) -
        FourierTransformInv.fourierInv T x‖ ≤
      C_meanValueBumpEstimate N * P * min 1 (2 * Real.pi * |y|) *
        (bracketBump (x + y) ^ N + bracketBump x ^ N) := by
          simpa only [P] using hbase
    _ ≤ C_meanValueBumpEstimate N *
        (c * aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N) *
        min 1 (2 * Real.pi * |y|) *
          (bracketBump (x + y) ^ N + bracketBump x ^ N) := by
      have hfactor : 0 ≤ C_meanValueBumpEstimate N * min 1 (2 * Real.pi * |y|) *
          (bracketBump (x + y) ^ N + bracketBump x ^ N) := by
        apply mul_nonneg
        · apply mul_nonneg
          · unfold C_meanValueBumpEstimate
            positivity
          · exact le_min (by norm_num) (by positivity)
        · simp only [bracketBump]
          positivity
      calc
        C_meanValueBumpEstimate N * P * min 1 (2 * Real.pi * |y|) *
            (bracketBump (x + y) ^ N + bracketBump x ^ N) =
          (C_meanValueBumpEstimate N * min 1 (2 * Real.pi * |y|) *
            (bracketBump (x + y) ^ N + bracketBump x ^ N)) * P := by ring
        _ ≤ (C_meanValueBumpEstimate N * min 1 (2 * Real.pi * |y|) *
            (bracketBump (x + y) ^ N + bracketBump x ^ N)) *
            (c * aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N) :=
          mul_le_mul_of_nonneg_left hP hfactor
        _ = C_meanValueBumpEstimate N *
            (c * aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N) *
            min 1 (2 * Real.pi * |y|) *
              (bracketBump (x + y) ^ N + bracketBump x ^ N) := by ring
end Auto
