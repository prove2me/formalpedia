-- Prove2me | Definitions.hex_1b.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_LocSurjPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LocSurjPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:42:49.04208+00:00
-- url     : https://prove2.me/theorems/1b8a3dde-5397-5657-b75e-00cf676123d9
-- title:
--   Loc Surj Pf
-- statement:
--   Definitions and structural lemmas for Loc Surj Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSurjPf.lean

import Definitions.hex_2f.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocStalkPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.LeafLocStalkPf
namespace LateralTheory.E.LocSurjPf
def bcMap {Y X V : Scheme.{0}} (f : Y ⟶ X) (v : V ⟶ X) : cech (pullback.snd f v) ⟶ cech f :=
  Arrow.mapCechNerve (Arrow.homMk (f := Arrow.mk (yoneda.map (pullback.snd f v))) (g := Arrow.mk (yoneda.map f))
    (yoneda.map (pullback.fst f v)) (yoneda.map v)
    (by simp only [Arrow.mk_hom, ← Functor.map_comp, pullback.condition]))
def EtLift (q : ℕ) [NeZero q] {Y X : Scheme.{0}} (f : Y ⟶ X) (i m : ℤ) (y : Ht q (cech f) m i) : Prop :=
  ∃ (V : Scheme.{0}) (v : V ⟶ X), Etale v ∧ Surjective v ∧
    ∃ z : Ht q (sch.obj V) m i, pull (ZMod q) (cechAug (pullback.snd f v)) (tw q i) m z = pull (ZMod q) (bcMap f v) (tw q i) m y
def LocLiftEt : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (n : ℤ), (∀ m < n, QAll q m) →
  ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f], IsUnit (q : Γ(X, ⊤)) → ∀ i : ℤ, StalkH q f i →
    ∀ m : ℤ, m + 1 = n → ∀ y : Ht q (cech f) m i, EtLift q f i m y
def LocGlueEt : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (n : ℤ), (∀ m < n, QAll q m) →
  ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f], IsUnit (q : Γ(X, ⊤)) → ∀ i : ℤ, StalkH q f i →
    ∀ m : ℤ, m + 1 = n → ∀ y : Ht q (cech f) m i, EtLift q f i m y →
      y ∈ Set.range (pull (ZMod q) (cechAug f) (tw q i) m)
end LateralTheory.E.LocSurjPf


