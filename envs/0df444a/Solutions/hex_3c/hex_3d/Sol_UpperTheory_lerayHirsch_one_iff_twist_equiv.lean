-- Prove2me | solution 1 for UpperTheory.lerayHirsch_one_iff_twist_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T03:49:19.344869+00:00
-- url     : https://prove2.me/submissions/7a0277ed-4220-4022-ad58-e4e17ecd5133

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_1e.hex_ec.Def_Development_AutomorphicArithmetic_BlowupCategories_AffC
import Definitions.hex_9a.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIsoOfBijectiveOnSimplices
import Definitions.hex_8e.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoOfInjectiveOnSimplices
import Definitions.hex_47.hex_b9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsPullbackOfUniqueSimplicesPullback
import Definitions.hex_e2.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SimplicesPullbackExistsUniqueOfMapEq
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_d4.hex_4e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LerayHirschOneIffTwistEquiv
import Theorems.hex_a6.hex_95.Thm_GlobalTheory_EtC_DescLoc_key
import Theorems.hex_3d.hex_f7.Thm_GlobalTheory_PrAcyc_key
import Theorems.hex_29.hex_6f.Thm_GlobalTheory_T_tateTwistCupProduct_graded_comm
import Theorems.hex_c1.hex_cf.Thm_GlobalTheory_T_tateTwistCup_unit_and_primitiveRoot_classes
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


section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow
namespace UpperTheory.LHOne
variable {q : ℕ} {X : Spc}
private theorem cast_cast {n i n' i' n'' i'' : ℤ} (h1 : n = n') (h2 : i = i') (h3 : n' = n'') (h4 : i' = i'')
    (x : Ht q X n i) : (x.cast h1 h2).cast h3 h4 = x.cast (h1.trans h3) (h2.trans h4) := by
  subst h1 h2 h3 h4
  rfl
private theorem cup_one' [NeZero q] (hX : Inv q X) {n i : ℤ} (x : Ht q X n i) :
    cup q x (one q X) = x.cast (by ring) (by ring) := by
  rw [GlobalTheory.T.tateTwistCupProduct_graded_comm q X x (one q X), (GlobalTheory.T.tateTwistCup_unit_and_primitiveRoot_classes q).1 X hX x, cast_cast, mul_zero, Int.negOnePow_zero, one_smul]
private theorem bij_iff [NeZero q] {E : Spc} (π : X ⟶ E) (hX : Inv q X) {n i n' i' : ℤ} (hn : n' = n) (hi : i' = i)
    (h1 : n' + 0 = n) (h2 : i' + 0 = i) :
    Function.Bijective (fun a : Fin 1 → Ht q E n' i' =>
        ∑ j, ((cup q (pull _ π _ _ (a j)) (one q X)).cast h1 h2 : Ht q X n i)) ↔
      Function.Bijective (pull _ π (tw q i) n) := by
  subst hn hi
  have key : (fun a : Fin 1 → Ht q E n' i' =>
      ∑ j, ((cup q (pull _ π _ _ (a j)) (one q X)).cast h1 h2 : Ht q X n' i')) =
      (pull _ π (tw q i') n') ∘ (Equiv.funUnique (Fin 1) (Ht q E n' i')) := by
    funext a
    simp only [Fin.sum_univ_one, Function.comp_apply, Equiv.funUnique_apply]
    rw [cup_one' hX, cast_cast]
    rfl
  rw [key, Equiv.bijective_comp]
end UpperTheory.LHOne
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow
namespace UpperTheory
theorem _root_.solution :
    ∀ (q : ℕ) [NeZero q] {X E : Spc} (π : X ⟶ E), Inv q X →
        (LH q π (fun _ : Fin 1 => (0 : ℤ)) (fun _ : Fin 1 => (0 : ℤ)) (fun _ => one q X) ↔ ∀ i, Eqv _ π (tw q i)) := by
  intro q _ X E π hX
  constructor
  · intro h i n
    exact (UpperTheory.LHOne.bij_iff π hX (sub_zero n) (sub_zero i) _ _).1 (h n i)
  · intro h n i
    exact (UpperTheory.LHOne.bij_iff π hX (sub_zero n) (sub_zero i) _ _).2 (h i n)
end UpperTheory
