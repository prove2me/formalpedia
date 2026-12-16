-- Prove2me | Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:35:12.143181+00:00
-- url     : https://prove2.me/theorems/4088ba4d-3fe4-58dd-9315-515aa6ea43e3
-- title:
--   Has Deriv At Prod Form
-- statement:
--   Definitions and structural lemmas for Has Deriv At Prod Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean

import Mathlib
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Theorems.hex_a4.hex_b3.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_shift
import Theorems.hex_c4.hex_fd.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_shift
import Theorems.hex_fe.hex_b0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_shift
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_BlockReps_shift
import Theorems.hex_58.hex_2c.Thm_GlobalTheory_ExpAct_flow
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.RealLift
namespace GlobalTheory.MinorCoef
section Taylor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
end Taylor
variable {P Q R S : ℕ}
def evZ (Z : Matrix (Ix P Q) (Ix R S) ℂ) : Pol P Q R S →ₗ[ℂ] ℂ :=
  (aeval fun l : Ln P Q R S => Z l.1 l.2).toLinearMap
def OnPos (Z : Matrix (Ix P Q) (Ix R S) ℂ) : Prop := (∀ i c, Z (.inl i) (.inr c) = 0) ∧ ∀ j c, Z (.inr j) (.inl c) = 0
def shift (P Q : ℕ) : Ix R S → ℂ := Sum.elim (fun _ => ((P : ℂ) - Q) / 2) fun _ => ((Q : ℂ) - P) / 2
def flow (Z : Matrix (Ix P Q) (Ix R S) ℂ) (Y : Mat R S) (c t : ℂ) : Pol P Q R S →ₗ[ℂ] ℂ :=
  Complex.exp (t * (∑ a, Y a a * shift P Q a + c * Y.trace)) • evZ (Z * NormedSpace.exp (t • Y))
variable (P Q R S) in

def base : Matrix (Ix P Q) (Ix R S) ℂ :=
  Matrix.fromBlocks (Matrix.of fun i c => if (i : ℕ) = c then 1 else 0) 0 0 (Matrix.of fun j d => if (j : ℕ) = d then 1 else 0)
end GlobalTheory.MinorCoef
end


