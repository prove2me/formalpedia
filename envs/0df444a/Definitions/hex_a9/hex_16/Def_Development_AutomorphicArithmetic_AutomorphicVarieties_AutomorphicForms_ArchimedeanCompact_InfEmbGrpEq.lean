-- Prove2me | Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:38.066103+00:00
-- url     : https://prove2.me/theorems/a91696b0-342e-5cac-bfe4-eb4ed91282b6
-- title:
--   Inf Emb Grp Eq
-- statement:
--   Definitions and structural lemmas for Inf Emb Grp Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/InfEmbGrpEq.lean

import Definitions.hex_f2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_InfEmbGrpEq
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
namespace UpperTheory.V.Cm
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
def mixRing : Cinf E ≃+* mixedSpace E := (infEq E).trans (InfiniteAdeleRing.ringEquiv_mixedSpace E)
variable {E} in
theorem mixRing_snd (x : Cinf E) (w : {w : InfinitePlace E // w.IsComplex}) : (mixRing E x).2 w = x w.1 :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2).apply_symm_apply (x w.1)
variable {E} in
theorem mixed_ext {x y : mixedSpace E} (h : ∀ w, x.2 w = y.2 w) : x = y :=
  Prod.ext (funext fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)))
    (funext h)
def mixEq : Cinf E ≃ₐ[ℝ] mixedSpace E :=
  AlgEquiv.ofRingEquiv (f := mixRing E) fun _ => mixed_ext fun w => mixRing_snd _ w
def matEq : Matrix (Fin a) (Fin a) (Cinf E) ≃ₐ[ℝ] ArchMatrix E a := (mixEq E).mapMatrix
def lieEq : Lie E a ≃ₗ[ℝ] (isExpLieAlgebra E a).lieSubalgebra where
  toFun X := ⟨matEq E a (Matrix.of X), Submodule.mem_top⟩
  invFun Y := toL ((matEq E a).symm Y.1)
  map_add' X Y := Subtype.ext (map_add (matEq E a) (Matrix.of X) (Matrix.of Y))
  map_smul' c X := Subtype.ext (map_smul (matEq E a) c (Matrix.of X))
  left_inv X := (matEq E a).symm_apply_apply (Matrix.of X)
  right_inv Y := Subtype.ext ((matEq E a).apply_symm_apply Y.1)
def grpEq : GL (Fin a) (Cinf E) ≃* archGroup E a :=
  (Units.mapEquiv (matEq E a).toMulEquiv).trans Subgroup.topEquiv.symm
variable {E a}
end UpperTheory.V.Cm


