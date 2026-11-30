-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.notKeptWt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:06.158263+00:00
-- url     : https://prove2.me/submissions/5e18120f-f902-474e-8683-2367d98e12a7

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Theorems.hex_a0.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_core
import Theorems.hex_ab.hex_90.Thm_Formalism_MainNotions_ColumnSystems_Pf_nk_prod_le_dimMM
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hW : WtBoundAt)
    (hB : BracketAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) : NotKeptWtAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ hD hI hc j rz ry hd A hA1 hA2 mu lam hp hk
  obtain ⟨θ, hθ, hθp, hbr⟩ := hB X hD hI hc j rz ry hd A hA1 hA2 mu lam hp hk
  have hm1 : 1 ≤ X.m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne X.m)
  have hroom : 2 * segS X.TT j + 1 ≤ X.m := by
    obtain ⟨⟨-, -, -, -, h5, -, h7, -⟩, -⟩ := hI
    have := (h5 j).2
    omega
  have h1 := hW (segS X.TT j) X.m A _ _ mu lam hroom hp
  have h1' : ((wdim lam : ℚ) : ℝ) ≤ (sdXi X.m (lam 0).toNat : ℝ) *
      (∏ i : Fin (segS X.TT j), (sdXi X.m (pairRho mu i).toNat : ℝ)) *
      ∏ i : Fin (segS X.TT j), (sdXi X.m (pairN (s := segS X.TT j) lam i).toNat : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this
    exact this
  have h2 := nk_core X.m hm1 (lam 0).toNat A (fun i => (pairRho mu i).toNat)
    (fun i => (pairN (s := segS X.TT j) lam i).toNat) (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) θ hθ hbr
  have h3 := nk_prod_le_dimMM X.m hm1 A (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry)
  have hT0 : (0 : ℝ) ≤ (sdXi X.m A : ℝ) * (∏ i, (sdXi X.m (clA C0 CE1 CE2 X j rz ry i) : ℝ)) *
      (∏ i, (sdXi X.m (clC C0 CE1 CE2 X j rz ry i) : ℝ)) := by positivity
  have hbig : (1 : ℝ) ≤ (8 * (X.a : ℝ) + X.k) ^ ((2 * X.N1 + 2) ^ 2) := by
    apply one_le_pow₀
    have : (0 : ℝ) ≤ (X.a : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (X.m : ℝ) := Nat.cast_nonneg _
    unfold Loc.k
    linarith
  have hexp : 0 < Real.exp (2 - X.La C0 / 5) := Real.exp_pos _
  have hdim : (0 : ℝ) ≤ (dimMM (X.m + 1) (A : ℤ) (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) : ℝ) :=
    Nat.cast_nonneg _
  calc ((wdim lam : ℚ) : ℝ) ≤ _ := h1'
    _ ≤ _ := h2
    _ ≤ Real.exp (2 - X.La C0 / 5) * ((sdXi X.m A : ℝ) * (∏ i, (sdXi X.m (clA C0 CE1 CE2 X j rz ry i) : ℝ)) *
        (∏ i, (sdXi X.m (clC C0 CE1 CE2 X j rz ry i) : ℝ))) := mul_le_mul_of_nonneg_right hθp hT0
    _ ≤ Real.exp (2 - X.La C0 / 5) *
        (dimMM (X.m + 1) (A : ℤ) (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) : ℝ) :=
        mul_le_mul_of_nonneg_left h3 hexp.le
    _ ≤ Real.exp (2 - X.La C0 / 5) * (8 * (X.a : ℝ) + X.k) ^ ((2 * X.N1 + 2) ^ 2) *
        (dimMM (X.m + 1) (A : ℤ) (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hdim
        nlinarith [hexp, hbig]
end Formalism.MainNotions.ColumnSystems.Pf
