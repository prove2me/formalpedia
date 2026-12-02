-- Prove2me | solution 1 for UpperTheory.representatives_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:43:22.494802+00:00
-- url     : https://prove2.me/submissions/ce949d96-2376-448e-ae52-c454c64850ad

import Mathlib
import Definitions.hex_fd.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SlopeTestRemainingChoices
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Divisors_E5
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyRepresentatives
import Definitions.hex_5d.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentativesAdditive
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f5.hex_77.Thm_UpperTheory_cohomology_representatives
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Et
namespace UpperTheory
theorem _root_.solution :
    SlopeTestRemainingChoices → (∀ (R : Type) [CommRing R] (F : Shv R) {V U : Scheme.{0}} (g : V ⟶ U) (n : ℤ) (z : Sec ((res R F).X n) U) (c : H R (sch.obj U) F n), Rep z c → Rep (Sec.res g z) (pull R (sch.map g) F n c)) ∧
      (∀ (R : Type) [CommRing R] (I : Cx R) (U : Scheme.{0}) (n : ℤ) {ι : Type} (t : Finset ι) (z : ι → Sec (I.X n) U) (c : ι → _), (∀ b, Rep (z b) (c b)) → Rep (∑ b ∈ t, z b) (∑ b ∈ t, c b)) ∧
      ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}) (i : ℤ) (ζ : Prim q Γ(U, ⊤)), Rep (resGen i ζ) (rootClass i ζ) := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · rintro R _ F V U g n z c ⟨α, rfl, rfl⟩
    refine ⟨zcomp (Cocycle.ofHom ((chains R).map (sch.map g))) α (zero_add n), rfl, ?_⟩
    have h4 := (A.evs R).2.2.2.1 (sch.map g) α.1 0 n (by simp) V (𝟙 V : V ⟶ V)
    have h2 := (A.evs R).2.1 α.1 0 n (by simp) V U g (𝟙 U : U ⟶ U)
    have e1 : Sx.map (sch.map g) (p := 0) (𝟙 V : V ⟶ V) = g := Category.id_comp g
    have e2 : Sx.res g (E := sch.obj U) (p := 0) (𝟙 U : U ⟶ U) = Sx.map (sch.map g) (p := 0) (𝟙 V : V ⟶ V) := e1.symm ▸ Category.comp_id g
    exact (h4.trans (congrArg (ev α.1 0 n (by simp) V) e2.symm)).trans h2.symm
  · intro R _ I U n ι t z c h
    classical
    have hr := UpperTheory.cohomology_representatives A R I U (n - 1) n (n + 1) (by omega) rfl
    induction t using Finset.induction_on with
    | empty => simpa using hr.2.2.2.2.1
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hr.2.2.2.1 _ _ _ _ (h a) ih).1
  · intro q _ U i ζ
    obtain ⟨α, hα⟩ := (rootClass i ζ).mk_surjective
    refine ⟨α, hα, ?_⟩
    rw [(A.unit q).2.2.2 i U ζ] at hα
    exact ((A.sec _ (tw q i) U).1 (twGen i ζ) α).2 hα
end UpperTheory
