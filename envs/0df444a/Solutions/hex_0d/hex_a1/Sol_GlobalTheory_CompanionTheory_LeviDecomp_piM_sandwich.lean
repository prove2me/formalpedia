-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviDecomp.piM_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:42:27.872231+00:00
-- url     : https://prove2.me/submissions/a2ac551d-a4d5-48bd-b47a-943b79e77ef8

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicLeviDecomposition
import Theorems.hex_95.hex_da.Thm_GlobalTheory_CompanionTheory_LeviDecomp_piM_mul_X
import Theorems.hex_df.hex_bc.Thm_GlobalTheory_CompanionTheory_LeviDecomp_piM_idem
import Theorems.hex_92.hex_99.Thm_GlobalTheory_CompanionTheory_LeviDecomp_mul_piM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviDecomp
variable {n r : ℕ} {R : Type} [CommRing R]
variable {X Y : Matrix (Fin n) (Fin r) R} {Xs Ys : Matrix (Fin r) (Fin n) R}
namespace GlobalTheory.CompanionTheory.LeviDecomp
theorem _root_.solution {g h : Matrix (Fin n) (Fin n) R} {B C : Matrix (Fin r) (Fin r) R} (hxx : Xs * X = 0)
    (hxy : Xs * Y = 1) (hyx : Ys * X = 1) (hyy : Ys * Y = 0) (hgh : g * h = 1) (hgX : g * X = X * B)
    (hC : Xs * h = C * Xs) :
    piM X Y Xs Ys * (g * (piM X Y Xs Ys * (h * piM X Y Xs Ys))) = piM X Y Xs Ys := by
  rw [mul_piM_mul hxx hxy hgh hgX hC, Matrix.mul_sub, piM_idem hxx hxy hyx hyy, ← Matrix.mul_assoc (piM X Y Xs Ys) X,
    piM_mul_X hxx hyx, Matrix.zero_mul, sub_zero]
end GlobalTheory.CompanionTheory.LeviDecomp
