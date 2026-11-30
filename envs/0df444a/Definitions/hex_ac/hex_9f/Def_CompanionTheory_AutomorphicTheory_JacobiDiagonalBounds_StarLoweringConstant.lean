-- Prove2me | Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
-- name    : CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:08:07.165045+00:00
-- url     : https://prove2.me/theorems/ac9feea6-a9a5-499c-a4a0-ced12166becd
-- title:
--   Star Lowering Constant
-- statement:
--   Definitions and structural lemmas for Star Lowering Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/StarLoweringConstant.lean

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ}
def hats (L : LevelData A r) : Set A :=
  Set.range L.Ahat ∪ Set.range L.R0 ∪ Set.range L.Ahatv ∪ Set.range L.R0v
def NFs (L : LevelData A r) (B : Subalgebra ℂ A) (P : A) (n : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ b ∈ B, ∃ h : List A, h.length = n ∧ (∀ a ∈ h, a ∈ hats L) ∧ x = b * P * h.prod}
structure NFHypA (L : LevelData A r) (st : Start A) (B K : Subalgebra ℂ A) : Prop where
  starB : ∀ b ∈ B, star b ∈ B
  starK : ∀ b ∈ K, star b ∈ K
  le : K ≤ B
  fn : ∀ b ∈ B, ∀ f ∈ L.fns, Commute b f
  ζi : L.ζi ∈ B
  ζbi : L.ζbi ∈ B
  DDb : L.D * L.Dbi ∈ B
  DbD : L.Db * L.Di ∈ B
  x : ∀ Y, st.x Y ∈ K
  xi : ∀ Y, st.xi Y ∈ K
  ee : ∀ Y, st.ee Y ∈ B
  nabs : ∀ b ∈ K, Commute b L.nabs
  hat : ∀ X ∈ hats L, ∀ b ∈ B, X * b ∈ NFs L B 1 1
section fns
omit [StarRing A]
variable (L : LevelData A r)
end fns
section spans
variable {L : LevelData A r} {B : Subalgebra ℂ A}
end spans
section main
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A} (H : NFHypA L st B K)
include H
end main
def memRel (B : Subalgebra ℂ A) (hB : ∀ b ∈ B, star b ∈ B) : SRel A A where
  r a _ := a ∈ B
  zero := B.zero_mem
  one := B.one_mem
  add h h' := B.add_mem h h'
  mul h h' := B.mul_mem h h'
  smul c _ _ h := B.smul_mem h c
  star h := hB _ h
section frames
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A} (H : NFHypA L st B K)
include H
end frames
section io
variable {S : Type} [Fintype S] [DecidableEq S]
end io
section letters
variable [StarModule ℂ A] {S : Type} [Fintype S] [DecidableEq S]
variable {L : LevelData A r} {st : Start A} {B K : Subalgebra ℂ A}
end letters
end
end Formalism.FourierDecayAlt.P.NormalFormRelations


