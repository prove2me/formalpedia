-- Prove2me | Definitions.hex_e5.hex_0c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
-- name    : Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:24:18.09002+00:00
-- url     : https://prove2.me/theorems/e50c1480-c967-5b42-be7e-20449a47efd3
-- title:
--   Etale Cochain Evaluation Natural In Restriction
-- statement:
--   Definitions and structural lemmas for Etale Cochain Evaluation Natural In Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCochainEvaluationNaturalInRestriction.lean

import Definitions.hex_a4.hex_b5.Def_Development_EtaleCohomology_TateTwists_UnitClassSpec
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
def EtaleCochainEvaluationNaturalInRestriction : Prop :=
  ∀ {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E p U),
    ev α p s h V ((E.obj (op (SimplexCategory.mk p))).map g.op x) = Sec.res g (ev α p s h U x)
def UnitClassExists : Prop :=
  ∀ (q : ℕ) [NeZero q] (E : Spc), Inv q E → ∃ α : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 0)) 0,
    ∀ (U : Scheme.{0}) (x : Sx E 0 U) (ζ : Prim q Γ(U, ⊤)), ev α.1 0 0 (by simp) U x = resGen 0 ζ
def UnitClassUnique : Prop :=
  ∀ (q : ℕ) [NeZero q] (E : Spc), Inv q E → ∀ α β : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 0)) 0,
    (∀ (U : Scheme.{0}) (x : Sx E 0 U) (ζ : Prim q Γ(U, ⊤)), ev α.1 0 0 (by simp) U x = resGen 0 ζ) →
    (∀ (U : Scheme.{0}) (x : Sx E 0 U) (ζ : Prim q Γ(U, ⊤)), ev β.1 0 0 (by simp) U x = resGen 0 ζ) →
    CohomologyClass.mk α = CohomologyClass.mk β
def DegreeZeroCocyclePullback : Prop :=
  ∀ {R : Type} [CommRing R] (F : Shv R) {E E' : Spc} (f : E ⟶ E') (α : Cocycle ((chains R).obj E') (res R F) 0),
    ∃ β : Cocycle ((chains R).obj E) (res R F) 0, pull R f F 0 (CohomologyClass.mk α) = CohomologyClass.mk β ∧
      ∀ (U : Scheme.{0}) (x : Sx E 0 U),
        ev β.1 0 0 (by simp) U x = ev α.1 0 0 (by simp) U ((f.app (op (SimplexCategory.mk 0))).app (op U) x)
end LateralTheory.EtaleFoundations


