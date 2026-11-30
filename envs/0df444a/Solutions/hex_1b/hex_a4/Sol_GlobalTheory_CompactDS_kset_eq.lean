-- Prove2me | solution 1 for GlobalTheory.CompactDS.kset_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:57:23.176454+00:00
-- url     : https://prove2.me/submissions/d7134ede-c3cf-49a4-a19b-71dbfc9cf228

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Theorems.hex_e1.hex_18.Thm_GlobalTheory_DefiniteCheck_kset_const
import Theorems.hex_4e.hex_64.Thm_GlobalTheory_RealPar_ujset_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompactDS
variable {N : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.CompactDS
theorem _root_.solution (N : ℕ) : Formalism.REAL.Kset (allPos N) = (Matrix.unitaryGroup (Fin N) ℂ : Set _) := by
  unfold allPos
  rw [GlobalTheory.DefiniteCheck.kset_const, GlobalTheory.RealPar.ujset_const]
end GlobalTheory.CompactDS
