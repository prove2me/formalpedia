-- Prove2me | Definitions.hex_de.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FinrankGradedPieceAndComplexConjugationInvariant
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FinrankGradedPieceAndComplexConjugationInvariant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:17:28.439558+00:00
-- url     : https://prove2.me/theorems/de989fe9-8664-5d2c-9626-0de44ad154e3
-- title:
--   Finrank Graded Piece And Complex Conjugation Invariant
-- statement:
--   Definitions and structural lemmas for Finrank Graded Piece And Complex Conjugation Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/FinrankGradedPieceAndComplexConjugationInvariant.lean

import Definitions.hex_8e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia Module
noncomputable def gbEquiv (k : Type) [Field k] (j : ℤ) :
    Gb k j ≃ₗ[k] ({p : Fin 3 × Fin 3 // wt p.1 p.2 = j} → k) where
  toFun X p := X.val p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := (⟨Matrix.of fun a b => if h : wt a b = j then f ⟨(a, b), h⟩ else 0,
    fun a b h => by simp [h]⟩ : gw k j)
  left_inv X := by
    apply Subtype.ext
    ext a b
    show (if h : wt a b = j then X.val a b else 0) = X.val a b
    split_ifs with h
    · rfl
    · exact (X.2 a b h).symm
  right_inv f := by
    ext ⟨⟨a, b⟩, h⟩
    show (if h : wt a b = j then f ⟨(a, b), h⟩ else 0) = _
    rw [dif_pos h]


