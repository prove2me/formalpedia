-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.SgRing.sg_sg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:53.132693+00:00
-- url     : https://prove2.me/submissions/f49185b5-4113-40d4-8dbf-3ccca7de7384

import Theorems.hex_43.hex_1d.Thm_GlobalTheory_CompanionTheory_TorusCh_SgRing_bar_bar
import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_2b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvolutionAdjoinNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
  GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.SgRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

private theorem p2m_bar_mul (X Y : Matrix (Fin n) (Fin n) E) :
    bar (X * Y) = bar Y * bar X := by
  simp only [bar, Matrix.map_mul, Matrix.transpose_mul]

theorem solution (d : GL (Fin n) E) (X : Matrix (Fin n) (Fin n) E) :
    sg d (sg d X) = (nrm d).val * X * ((nrm d)⁻¹ : GL (Fin n) E).val := by
  change d.val * bar (d.val * bar X * (d⁻¹ : GL (Fin n) E).val) *
      (d⁻¹ : GL (Fin n) E).val =
    (d.val * bar (d⁻¹ : GL (Fin n) E).val) * X *
      (bar d.val * (d⁻¹ : GL (Fin n) E).val)
  simp only [p2m_bar_mul, bar_bar, mul_assoc]

#print axioms solution
