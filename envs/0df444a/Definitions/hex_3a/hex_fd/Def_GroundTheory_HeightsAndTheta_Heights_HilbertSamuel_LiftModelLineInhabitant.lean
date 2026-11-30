-- Prove2me | Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:01:18.213105+00:00
-- url     : https://prove2.me/theorems/3afd937a-9935-597a-87fb-529a252c44ab
-- title:
--   Lift Model Line Inhabitant
-- statement:
--   Definitions and structural lemmas for Lift Model Line Inhabitant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace LineCech
noncomputable section
abbrev L : Unit → Type := GlobalTheory (Fin 2)
def c01 : KH.Cell Unit L 1 := ⟨fun _ => Finset.univ, fun _ => Finset.univ_nonempty, by simp⟩
theorem face_isCell (i : Fin 2) :
    (∀ l, (Function.update c01.1 () ((c01.1 ()).erase i) l).Nonempty) ∧
      ∑ l, ((Function.update c01.1 () ((c01.1 ()).erase i) l).card - 1) = 0 := by
  revert i; decide
def face (i : Fin 2) : KH.Cell Unit L 0 := ⟨Function.update c01.1 () ((c01.1 ()).erase i), face_isCell i⟩
section Vanishing
variable (S : Type) [CommRing S]
abbrev QM : Type := MRingOver S L ⧸ (⊥ : Ideal (MRingOver S L))
abbrev Xc (i : Fin 2) : MRingOver S L := X ⟨(), i⟩
variable {S}
variable (S)
def cobAt (c : Unit → ℤ) : Submodule S (LocalizedModule (KH.cellMon S c01.1) (QM S)) :=
  (KH.cechCc L (KH.quotPart S (⊥ : Ideal (MRingOver S L))) c 0).map
    (((LinearMap.proj (R := MRingOver S L)
      (φ := fun J : KH.Cell Unit L 1 => LocalizedModule (KH.cellMon S J.1) (QM S)) c01).comp
        (KH.cechD S L (QM S) 0)).restrictScalars S)
variable {S}
variable (S)
end Vanishing
end
end LineCech
end GroundTheory.Heights₂.Heights.HilbertSamuel


