-- Prove2me | solution 1 for Auto.aux_reductionGamma_terminal_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:59:28.900996+00:00
-- url     : https://prove2.me/submissions/5d976179-46a3-4b01-8645-d2b7152a53d6

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_3f.hex_73.Thm_Auto_aux_reductionGamma_orientation_zero
public import Theorems.hex_d7.hex_be.Thm_Auto_aux_reductionGamma_scales_zero
public import Theorems.hex_ca.hex_01.Thm_Auto_aux_reductionGamma_sMultiplier_last

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (D : ReductionData) (h : ℕ) (w : aux_ReductionGaussianExpansionWitness (n := n) D h)
    (b : ReductionScaleTriple D.a × Fin 8) (hb : b ∈ w.bracket.B) (m : Fin 2 → ℕ) (j : ℤ) :
    sandwichKernel (aux_reductionGamma hn D h w b hb m)
      (aux_sMultiplierTensorSquare (aux_reductionGamma hn D h w b hb m)) (Fin.last 1) j =
      tensorSquareExtension 2 (by omega) (Fin.last 1)
        (fun x => twoDimensionalGaussian
          (fun r => gaussianExpansionPair (w.bracket.scales b) m r j)
          (w.bracket.orientation b) (x.1 0, x.2 0))
        (reductionSigma D h j) := by
  funext y
  have hleftset : Finset.univ.filter (fun r : Fin 2 => r < Fin.last 1) = {0} := by
    ext r
    fin_cases r <;> simp
  have hrightset : Finset.univ.filter (fun r : Fin 2 => Fin.last 1 < r) = ∅ := by
    ext r
    fin_cases r <;> simp
  have herase (x : RealVector 2) :
      aux_eraseVector 2 (by omega) (Fin.last 1) x = fun q => x q.castSucc := by
    funext q
    fin_cases q
    rfl
  unfold sandwichKernel tensorSquareExtension tensorSquare
  change
    (∏ r ∈ Finset.univ.filter (fun r : Fin 2 => r < Fin.last 1),
      gammaGaussian (aux_reductionGamma hn D h w b hb m) r j (y.1 r, y.2 r)) *
      aux_sMultiplierTensorSquare (aux_reductionGamma hn D h w b hb m) (Fin.last 1) j
        (y.1 (Fin.last 1), y.2 (Fin.last 1)) *
      (∏ r ∈ Finset.univ.filter (fun r : Fin 2 => Fin.last 1 < r),
        gammaGaussian (aux_reductionGamma hn D h w b hb m) r (j - 1) (y.1 r, y.2 r)) =
      twoDimensionalGaussian
          (fun r => gaussianExpansionPair (w.bracket.scales b) m r j)
          (w.bracket.orientation b)
          ((aux_eraseVector 2 (by omega) (Fin.last 1) y.1) 0,
           (aux_eraseVector 2 (by omega) (Fin.last 1) y.2) 0) *
        (reductionSigma D h j (y.1 (Fin.last 1)) *
          reductionSigma D h j (y.2 (Fin.last 1)))
  rw [hleftset, hrightset, Finset.prod_singleton, Finset.prod_empty, mul_one]
  unfold aux_sMultiplierTensorSquare gammaGaussian
  rw [aux_reductionGamma_sMultiplier_last hn D h w b hb m j,
    aux_reductionGamma_scales_zero hn D h w b hb m,
    aux_reductionGamma_orientation_zero hn D h w b hb m]
  simp [aux_eraseVector]
end Auto
