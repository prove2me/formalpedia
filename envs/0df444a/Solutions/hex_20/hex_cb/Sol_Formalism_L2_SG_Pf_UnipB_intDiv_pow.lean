-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.intDiv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:32:30.603884+00:00
-- url     : https://prove2.me/submissions/fa0350db-15ec-4880-b4c2-bd98c1db9c47

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Theorems.hex_ed.hex_52.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_mul
import Theorems.hex_54.hex_ec.Thm_Formalism_L2_SG_Pf_UnipB_intDiv_one_one
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {E : Type*} [Field E] [NumberField E] [StarRing E]
variable {α β γ : Type*} [Fintype β]
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution [DecidableEq α] [Fintype α] {c : ℕ} {M : Matrix α α E} (hM : IntDiv c M) (j : ℕ) :
    IntDiv (c ^ j) (M ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact intDiv_one_one
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact intDiv_mul ih hM
end Formalism.L2.SG.Pf.UnipB
