-- Prove2me | Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:59:49.278952+00:00
-- url     : https://prove2.me/theorems/f2d7449c-5849-5369-b3d8-e05a5565c490
-- title:
--   Inf Emb Grp Eq
-- statement:
--   Definitions and structural lemmas for Inf Emb Grp Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/InfEmbGrpEq.lean

import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace UpperTheory.V.Fb
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
def mixRing : TR.Rinf E ≃+* mixedSpace E := (TR.infEq E).trans (InfiniteAdeleRing.ringEquiv_mixedSpace E)
variable {E} in
theorem mixRing_fst (x : TR.Rinf E) (w : {w : InfinitePlace E // w.IsReal}) : (mixRing E x).1 w = x w.1 :=
  (InfinitePlace.Completion.ringEquivRealOfIsReal w.2).apply_symm_apply (x w.1)
variable {E} in
theorem mixed_ext {x y : mixedSpace E} (h : ∀ w, x.1 w = y.1 w) : x = y :=
  Prod.ext (funext h) (funext fun w => absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2))
def mixEq : TR.Rinf E ≃ₐ[ℝ] mixedSpace E :=
  AlgEquiv.ofRingEquiv (f := mixRing E) fun _ => mixed_ext fun w => mixRing_fst _ w
def matEq : Matrix (Fin a) (Fin a) (TR.Rinf E) ≃ₐ[ℝ] ArchMatrix E a := (mixEq E).mapMatrix
def lieEq : TR.Lie E a ≃ₗ[ℝ] (isExpLieAlgebra E a).lieSubalgebra where
  toFun X := ⟨matEq E a (Matrix.of X), Submodule.mem_top⟩
  invFun Y := TR.toL ((matEq E a).symm Y.1)
  map_add' X Y := Subtype.ext (map_add (matEq E a) (Matrix.of X) (Matrix.of Y))
  map_smul' c X := Subtype.ext (map_smul (matEq E a) c (Matrix.of X))
  left_inv X := (matEq E a).symm_apply_apply (Matrix.of X)
  right_inv Y := Subtype.ext ((matEq E a).apply_symm_apply Y.1)
def grpEq : GL (Fin a) (TR.Rinf E) ≃* archGroup E a :=
  (Units.mapEquiv (matEq E a).toMulEquiv).trans Subgroup.topEquiv.symm
variable {E a}
end UpperTheory.V.Fb


