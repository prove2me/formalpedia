-- Prove2me | Definitions.hex_5e.hex_65.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisCoverOfMonoOfZariskiLocal
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisCoverOfMonoOfZariskiLocal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:26:04.12107+00:00
-- url     : https://prove2.me/theorems/5e650ae2-62f2-5e9e-b858-e90228fc96f4
-- title:
--   Mayer Vietoris Cover Of Mono Of Zariski Local
-- statement:
--   Definitions and structural lemmas for Mayer Vietoris Cover Of Mono Of Zariski Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MayerVietorisCoverOfMonoOfZariskiLocal.lean

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_1e.hex_ec.Def_Development_AutomorphicArithmetic_BlowupCategories_AffC
import Definitions.hex_9a.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIsoOfBijectiveOnSimplices
import Definitions.hex_8e.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoOfInjectiveOnSimplices
import Definitions.hex_47.hex_b9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsPullbackOfUniqueSimplicesPullback
import Definitions.hex_e2.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SimplicesPullbackExistsUniqueOfMapEq
import Definitions.hex_78.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSectionsStatement
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafMapMonoEpiIsoStatement
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow
namespace UpperTheory.Cover2Loc
def sumP (A B : PSh) : PSh where
  obj T := A.obj T ⊕ B.obj T
  map h := TypeCat.ofHom (Sum.map (A.map h) (B.map h))
  map_id T := by
    ext x
    cases x <;> simp
  map_comp h k := by
    ext x
    cases x <;> simp
def sumD {A B C : PSh} (a : A ⟶ C) (b : B ⟶ C) : sumP A B ⟶ C where
  app T := TypeCat.ofHom (Sum.elim (a.app T) (b.app T))
  naturality S T h := by
    ext x
    cases x with
    | inl x => exact FunctorToTypes.naturality a h x
    | inr x => exact FunctorToTypes.naturality b h x
end UpperTheory.Cover2Loc


