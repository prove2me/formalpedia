-- Prove2me | solution 1 for GlobalTheory.CompactDS.ujset_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:57:28.548105+00:00
-- url     : https://prove2.me/submissions/7976adce-661f-412b-a6f7-994d5d7bcfda

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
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
theorem _root_.solution (N : ℕ) : UJset (allPos N) = (Matrix.unitaryGroup (Fin N) ℂ : Set _) :=
  GlobalTheory.RealPar.ujset_const true
end GlobalTheory.CompactDS
