-- Prove2me | Definitions.hex_bb.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfNat
-- name    : Development_EtaleCohomology_EtaleSheaves_GlueRelPfNat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T21:28:20.420764+00:00
-- url     : https://prove2.me/theorems/bb6eed5d-f16c-5e62-82bf-2a342f7507b9
-- title:
--   Glue Rel Pf Nat
-- statement:
--   Definitions and structural lemmas for Glue Rel Pf Nat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueRelPfNat.lean

import Definitions.hex_78.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPfCone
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
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex CochainComplex AlgebraicGeometry LateralTheory.E.E4
  LateralTheory.E.LeafLocStalkPf
namespace LateralTheory.E.GlueRelPfNat
variable (R : Type) [CommRing R]
theorem sq {Y X V : Scheme.{0}} (f : Y ⟶ X) (v : V ⟶ X) :
    cechAug (pullback.snd f v) ≫ sch.map v = LateralTheory.E.LocSurjPf.bcMap f v ≫ cechAug f := by
  ext n : 1
  simp only [NatTrans.comp_app]
  simp [cechAug, LateralTheory.E.LocSurjPf.bcMap, sch, Arrow.mapCechNerve, Arrow.augmentedCechNerve]
  exact (WidePullback.lift_base _ _ _ _).symm
def coneBC (q : ℕ) {Y X V : Scheme.{0}} (f : Y ⟶ X) (v : V ⟶ X) :
    mappingCone ((chains (ZMod q)).map (cechAug (pullback.snd f v))) ⟶ mappingCone ((chains (ZMod q)).map (cechAug f)) :=
  mappingCone.map _ _ ((chains (ZMod q)).map (LateralTheory.E.LocSurjPf.bcMap f v)) ((chains (ZMod q)).map (sch.map v))
    (by rw [← Functor.map_comp, ← Functor.map_comp, sq])
def RelInj : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (n i : ℤ) {Y X : Scheme.{0}} (f : Y ⟶ X),
  (∀ (W : Scheme.{0}) (w : W ⟶ X), Etale w → ∀ m' < n, RelZS (ZMod q) (tw q i) m' (cechAug (pullback.snd f w))) →
  ∀ (V : Scheme.{0}) (v : V ⟶ X), Etale v → Surjective v → ∀ m : ℤ, m + 1 = n →
    Function.Injective (HK.pull (ZMod q) (coneBC q f v) (tw q i) (m + 1))
end LateralTheory.E.GlueRelPfNat


