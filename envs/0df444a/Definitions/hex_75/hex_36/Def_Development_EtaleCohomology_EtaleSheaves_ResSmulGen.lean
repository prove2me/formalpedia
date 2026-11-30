-- Prove2me | Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
-- name    : Development_EtaleCohomology_EtaleSheaves_ResSmulGen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:36.15335+00:00
-- url     : https://prove2.me/theorems/75364efb-12f4-5665-906f-146bc7982f2e
-- title:
--   Res Smul Gen
-- statement:
--   Definitions and structural lemmas for Res Smul Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_55.hex_cb.Thm_LateralTheory_E_TwistTrivial_genRes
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
namespace LateralTheory.E.GenPf
theorem res_comp {q : ℕ} {j : ℤ} {X Y Z : Scheme.{0}} (h : Z ⟶ Y) (f : Y ⟶ X) (x : Sec (tw q j) X) :
    Sec.res (h ≫ f) x = Sec.res h (Sec.res f x) := by
  simp only [Sec.res, op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
theorem res_smul_gen {q : ℕ} {j : ℤ} {X Y : Scheme.{0}} (f : Y ⟶ X) (ζ : Prim q Γ(X, ⊤)) (c : ULift.{1} (ZMod q)) :
    Sec.res f (c • twGen j ζ) = c • twGen j (ζ.map f.appTop.hom) := by
  rw [← genRes]
  exact map_smul _ _ _
def Good {q : ℕ} {j k l : ℤ} {X : Scheme.{0}} (y : Sec (tw q k) X) (x : Sec (tw q j) X) (z : Sec (tw q l) X) : Prop :=
  (y = 0 ∧ z = 0) ∨ ∃ (ζ : Prim q Γ(X, ⊤)) (c d : ULift.{1} (ZMod q)),
    x = c • twGen j ζ ∧ y = d • twGen k ζ ∧ z = (c * d) • twGen l ζ
theorem Good.res {q : ℕ} {j k l : ℤ} {X Y : Scheme.{0}} {y : Sec (tw q k) X} {x : Sec (tw q j) X} {z : Sec (tw q l) X}
    (hg : Good y x z) (f : Y ⟶ X) : Good (Sec.res f y) (Sec.res f x) (Sec.res f z) := by
  rcases hg with ⟨rfl, rfl⟩ | ⟨ζ, c, d, rfl, rfl, rfl⟩
  · exact Or.inl ⟨map_zero _, map_zero _⟩
  · exact Or.inr ⟨_, c, d, res_smul_gen _ _ _, res_smul_gen _ _ _, res_smul_gen _ _ _⟩
def locSieve {q : ℕ} {j k : ℤ} (l : ℤ) {X : Scheme.{0}} (y : Sec (tw q k) X) (x x' : Sec (tw q j) X) : Sieve X where
  arrows Y f := ∃ z z' : Sec (tw q l) Y, Good (Sec.res f y) (Sec.res f x) z ∧ Good (Sec.res f y) (Sec.res f x') z' ∧
    Good (Sec.res f y) (Sec.res f (x + x')) (z + z')
  downward_closed := by
    rintro Y Z f ⟨z, z', h1, h2, h3⟩ g
    refine ⟨Sec.res g z, Sec.res g z', ?_, ?_, ?_⟩
    · rw [res_comp, res_comp]; exact h1.res g
    · rw [res_comp, res_comp]; exact h2.res g
    · rw [res_comp, res_comp]
      have := h3.res g
      rwa [show Sec.res g (z + z') = Sec.res g z + Sec.res g z' from map_add _ _ _] at this
def Rel {q : ℕ} {j k l : ℤ} {X : Scheme.{0}} (y : Sec (tw q k) X) (x : Sec (tw q j) X) (z : Sec (tw q l) X) : Prop :=
  ∀ ⦃Y : Scheme.{0}⦄ (f : Y ⟶ X) (t : Sec (tw q l) Y), Good (Sec.res f y) (Sec.res f x) t → Sec.res f z = t
end LateralTheory.E.GenPf


