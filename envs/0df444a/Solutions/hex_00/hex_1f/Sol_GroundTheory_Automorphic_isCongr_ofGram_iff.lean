-- Prove2me | solution 1 for GroundTheory.Automorphic.isCongr_ofGram_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:17:59.242584+00:00
-- url     : https://prove2.me/submissions/e5885b28-a64a-4341-b963-f36e5a6d2cca

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Theorems.hex_95.hex_73.Thm_GroundTheory_Automorphic_gram_ofGram
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_1d.hex_6e.Thm_GroundTheory_Automorphic_isometric_iff_isCongr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution (H H' : Matrix ι ι A) (hH : IsHermitianFor (conjHom F A) H)
    (hu : IsUnit H.det) (hH' : IsHermitianFor (conjHom F A) H') (hu' : IsUnit H'.det) :
    HermitianForm.Isometric (HermitianForm.ofGram H hH hu) (HermitianForm.ofGram H' hH' hu') ↔
      IsCongr (conjHom F A) H H' := by
  rw [isometric_iff_isCongr, gram_ofGram, gram_ofGram]
  exact ⟨fun h => h.symm, fun h => h.symm⟩
end GroundTheory.Automorphic
