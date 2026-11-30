-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_prismBrascampLiebForm_setIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:54.476934+00:00
-- url     : https://prove2.me/submissions/9eff905e-aff3-4bf1-a201-5b6e7ad9cd35

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    {d : ℕ} (K : ℝ → KKernel 1) (Kint : KKernel 1)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (hKint : ∀ z : RealVector 1 × ℝ,
      Kint z = ∫ t : ℝ in Set.Icc (1 : ℝ) 2, K t z)
    (hInt : Integrable (fun q : ℝ ×
      ((RealVector 1 × RealVector 1) × RealVector (d + 1)) =>
      K q.1 (q.2.1.2 - q.2.1.1, coordinateSum q.2.1.1 + coordinateSum q.2.2) *
        ∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
          F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
            (prismPoint (n := d + 1) (k := 1) (by omega) (by omega) q.2.1 q.2.2 h i))
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume)) :
    prismBrascampLiebForm (d + 1) 1 (by omega) (by omega) Kint
      (fun i x => F i x) =
      ∫ t : ℝ in Set.Icc (1 : ℝ) 2,
        prismBrascampLiebForm (d + 1) 1 (by omega) (by omega) (K t)
          (fun i x => F i x) := by
  let P : KKernel 1 → ((RealVector 1 × RealVector 1) × RealVector (d + 1)) → ℝ :=
    fun L q =>
      L (q.1.2 - q.1.1, coordinateSum q.1.1 + coordinateSum q.2) *
        ∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
          F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
            (prismPoint (n := d + 1) (k := 1) (by omega) (by omega) q.1 q.2 h i)
  have hInt' : Integrable (fun q : ℝ ×
      ((RealVector 1 × RealVector 1) × RealVector (d + 1)) => P (K q.1) q.2)
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) := by
    simpa [P] using hInt
  have hPint : Integrable (P Kint) := by
    have h := hInt'.integral_prod_right
    refine h.congr ?_
    filter_upwards [] with q
    dsimp [P]
    rw [hKint]
    rw [integral_mul_const]
  have hIntSwap : Integrable
      (Function.uncurry (fun q : ((RealVector 1 × RealVector 1) ×
        RealVector (d + 1)) => fun t : ℝ => P (K t) q))
      (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) := by
    convert hInt'.swap using 1
    funext q
    rcases q with ⟨q, t⟩
    rfl
  change (∫ y : RealVector 1 × RealVector 1, ∫ x : RealVector (d + 1),
      P Kint (y, x)) = _
  calc
    (∫ y : RealVector 1 × RealVector 1, ∫ x : RealVector (d + 1),
        P Kint (y, x)) =
        ∫ q : ((RealVector 1 × RealVector 1) × RealVector (d + 1)),
          P Kint q := by
          simpa only [Measure.volume_eq_prod] using
            (integral_prod (P Kint) hPint).symm
    _ = ∫ q : ((RealVector 1 × RealVector 1) × RealVector (d + 1)),
        ∫ t : ℝ in Set.Icc (1 : ℝ) 2, P (K t) q := by
          apply integral_congr_ae
          filter_upwards [] with q
          dsimp [P]
          rw [hKint]
          rw [integral_mul_const]
    _ = ∫ t : ℝ in Set.Icc (1 : ℝ) 2,
        ∫ q : ((RealVector 1 × RealVector 1) × RealVector (d + 1)),
          P (K t) q := by
          simpa only [Function.uncurry, Measure.volume_eq_prod] using
            integral_integral_swap hIntSwap
    _ = ∫ t : ℝ in Set.Icc (1 : ℝ) 2,
        prismBrascampLiebForm (d + 1) 1 (by omega) (by omega) (K t)
          (fun i x => F i x) := by
          apply integral_congr_ae
          filter_upwards [hInt'.prod_right_ae] with t ht
          calc
            ∫ q : ((RealVector 1 × RealVector 1) × RealVector (d + 1)),
                P (K t) q =
                ∫ y : RealVector 1 × RealVector 1, ∫ x : RealVector (d + 1),
                  P (K t) (y, x) := by
                    simpa only [Measure.volume_eq_prod] using
                      integral_prod (P (K t)) ht
            _ = prismBrascampLiebForm (d + 1) 1 (by omega) (by omega) (K t)
                (fun i x => F i x) := by
                  rfl
end Auto
