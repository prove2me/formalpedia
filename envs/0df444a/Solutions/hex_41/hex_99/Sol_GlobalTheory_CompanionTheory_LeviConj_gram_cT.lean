-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviConj.gram_cT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:05:38.51639+00:00
-- url     : https://prove2.me/submissions/f1e19e01-a02e-4dae-ada3-aceeaa8c7308

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_06.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_InvariantSubspaceMobiusInverseCharpolyOfIrreduci
import Definitions.hex_7f.hex_2c.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_RestrictRoots
import Definitions.hex_c4.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSemisimpleFlagStabilizer
import Theorems.hex_5d.hex_6c.Thm_GlobalTheory_CompanionTheory_LeviConj_cT_mul
import Theorems.hex_a2.hex_72.Thm_GlobalTheory_CompanionTheory_LeviConj_cT_cT
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviConj
open Polynomial
variable {E : Type} [Field E] (s : E →+* E) {n : ℕ}
namespace GlobalTheory.CompanionTheory.LeviConj
theorem _root_.solution (hs : ∀ x, s (s x) = x) {J : Matrix (Fin n) (Fin n) E} (hJ : cT s J = J)
    {a b : Type} [Fintype a] [Fintype b] (A : Matrix (Fin n) a E) (B : Matrix (Fin n) b E) :
    cT s (cT s A * J * B) = cT s B * J * A := by
  rw [cT_mul, cT_mul, cT_cT s hs, hJ, Matrix.mul_assoc]
end GlobalTheory.CompanionTheory.LeviConj
