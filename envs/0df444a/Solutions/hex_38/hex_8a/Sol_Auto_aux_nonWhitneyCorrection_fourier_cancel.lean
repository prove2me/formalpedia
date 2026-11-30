-- Prove2me | solution 1 for Auto.aux_nonWhitneyCorrection_fourier_cancel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:13:52.615657+00:00
-- url     : https://prove2.me/submissions/786d9bde-343c-44bd-9260-47f73ee0e659

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_dd.hex_1f.Thm_Auto_aux_windowRescale_integrable
public import Theorems.hex_33.hex_1e.Thm_Auto_aux_fourier_sub_of_integrable
public import Theorems.hex_54.hex_f8.Thm_Auto_fourierTransformWindow
public import Theorems.hex_b8.hex_22.Thm_Auto_aux_windowRescale_fourier_even
public import Theorems.hex_df.hex_46.Thm_Auto_aux_nonWhitneyCorrection_fourierPlane_formula
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (j : ℤ) (xi : ℝ) :
    aux_fourierPlane (aux_nonWhitneyCorrection phi0 phi1 a j) (xi, -xi) = 0 := by
  let f : ℝ → ℝ := fun x => aux_windowRescale phi0 (a (j - 1)) x -
    aux_windowRescale phi1 (a j) x
  let g : ℝ → ℝ := aux_windowRescale phi0 (a j)
  let h : ℝ → ℝ := aux_windowRescale phi0 (a (j - 1))
  have hs : 0 < a (j - 1) := aux_spacedSequence_pos ha _
  have ht : 0 < a j := aux_spacedSequence_pos ha _
  have hfeven : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) (-xi) =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) xi := by
    change FourierTransform.fourier (fun x : ℝ =>
      ((aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℝ) : ℂ))
        (-xi) = _
    rw [aux_fourier_sub_of_integrable _ _ (aux_windowRescale_integrable phi0 _ hs)
      (aux_windowRescale_integrable phi1 _ ht) (-xi),
      aux_fourier_sub_of_integrable _ _ (aux_windowRescale_integrable phi0 _ hs)
        (aux_windowRescale_integrable phi1 _ ht) xi,
      aux_windowRescale_fourier_even phi0 hpair.1 hs xi,
      aux_windowRescale_fourier_even phi1 hpair.2.1 ht xi]
  have hgeven : FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) (-xi) =
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) xi := by
    dsimp [g]
    exact aux_windowRescale_fourier_even phi0 hpair.1 ht xi
  have hheven : FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) (-xi) =
      FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) xi := by
    dsimp [h]
    exact aux_windowRescale_fourier_even phi0 hpair.1 hs xi
  have hcast : (fun x : ℝ => (f x : ℂ)) =
      (fun x : ℝ =>
        (aux_windowRescale phi0 (a (j - 1)) x - aux_windowRescale phi1 (a j) x : ℂ)) := by
    funext x
    dsimp [f]
    push_cast
    rfl
  have hwindow : FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) xi ^ 2 =
      FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) xi ^ 2 -
        FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) xi ^ 2 := by
    rw [hcast]
    simpa [g, h] using fourierTransformWindow a ha phi0 phi1 hpair j xi
  rw [aux_nonWhitneyCorrection_fourierPlane_formula a ha phi0 phi1 j xi (-xi)]
  repeat' rw [aux_fourierReal_eq_fourier]
  rw [hfeven, hgeven, hheven]
  rw [show (FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) xi) *
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ => (f x : ℂ)) xi ^ 2 by ring,
    show (FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) xi) *
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ => (g x : ℂ)) xi ^ 2 by ring,
    show (FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) xi) *
      FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) xi =
      FourierTransform.fourier (fun x : ℝ => (h x : ℂ)) xi ^ 2 by ring,
    hwindow]
  ring
end Auto
