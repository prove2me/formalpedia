-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.fib_bijOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:25:44.488357+00:00
-- url     : https://prove2.me/submissions/82f082cd-5820-4dc0-b5cc-bd8c7c15be8f

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_WtDegConst
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution {V U Z S : Scheme.{0}} {v : V ⟶ Z} {r : V ⟶ U} {p : Z ⟶ S} {u : U ⟶ S} (h : IsPullback v r p u)
    {Ω : Type} [Field Ω] (x : gp Ω ⟶ U) : Set.BijOn (fun z => z ≫ v) (fib r x) (fib p (x ≫ u)) := by
  refine ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, fun y hy => ?_⟩
  · simp only [fib, Set.mem_setOf_eq] at hz ⊢
    rw [Category.assoc, h.w, ← Category.assoc, hz]
  · simp only [fib, Set.mem_setOf_eq] at hz hz'
    exact h.hom_ext he (hz.trans hz'.symm)
  · simp only [fib, Set.mem_setOf_eq] at hy
    exact ⟨h.lift y x hy, by simp [fib], by simp⟩
end UpperTheory.Gal.TranscendenceTraces
