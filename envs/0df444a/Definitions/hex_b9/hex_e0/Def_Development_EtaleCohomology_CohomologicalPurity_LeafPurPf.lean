-- Prove2me | Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:44.407538+00:00
-- url     : https://prove2.me/theorems/b9e0c0b8-6418-5632-829a-6614a847668d
-- title:
--   Leaf Pur Pf
-- statement:
--   Definitions and structural lemmas for Leaf Pur Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPurPf.lean

import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity
namespace PurPf
def actH (q : ℕ) {P : Arrow Spc} (n : ℤ) {m i j : ℤ} (b : Hs q P m j) :
    Ht q P.right n i →+ Hs q P (n + m) (i + j) where
  toFun a := Hs.act q a b
  map_zero' := by
    apply Subtype.ext
    simp [Hs.act, Hs.proj]
  map_add' x y := by
    apply Subtype.ext
    simp only [Hs.act, Hs.proj, map_add, AddMonoidHom.add_apply, AddSubgroup.coe_add]
    abel
def purT {d : ℕ} (T : ∀ P : SP d, Tube P) (q : ℕ) (P : SP d) (n i : ℤ) :
    Ht q (sch.obj P.Z) n i →+ Hs q (opn P.U) (n + 2 * d) (i + d) := by
  classical
  exact if h : q ≠ 0 ∧ IsUnit (q : Γ(P.X, ⊤)) then
    haveI : NeZero q := ⟨h.1⟩
    ((AddEquiv.ofBijective _ (((T P).ok q h.2).2.2.1 (n + 2 * d) (i + d))).symm.toAddMonoidHom.comp
      (actH q (P := abv P.U (T P).π) n (i := i) (Hs.pull q (abvMap P.U (T P).π) _ _ (fcl d q P)))).comp
      ((AddEquiv.ofBijective _ (((T P).ok q h.2).1 i n)).symm.toAddMonoidHom.comp
        (pull _ (pullback.snd (T P).π (sch.map P.ι)) (tw q i) n))
  else 0
def TubeRef {d : ℕ} (T : ∀ P : SP d, Tube P) : Prop := ∀ (P' P : SP d) (φ : P'.Hom P),
  ∃ (T' : Tube P') (a : T'.E ⟶ (T P').E) (b : T'.E ⟶ (T P).E), a ≫ (T P').π = T'.π ∧ b ≫ (T P).π = T'.π ≫ sch.map φ.f
end PurPf
open PurPf
def EtalePurityNaturality : Prop := Hyp → LeafCl → ∀ d (T : ∀ P : SP d, Tube P), TubeRef T →
  ∀ (q : ℕ) [NeZero q] (P : SP d), IsUnit (q : Γ(P.X, ⊤)) →
  ∀ (P' : SP d) (φ : P'.Hom P) (n i : ℤ) (a : Ht q (sch.obj P.Z) n i),
    Hs.pull q (opnMap φ.f _ _ φ.le) _ _ (purT T q P n i a) = purT T q P' n i (pull _ (sch.map φ.g) _ _ a)
def EtalePurityProjection : Prop := Hyp → ∀ d (T : ∀ P : SP d, Tube P),
  ∀ (q : ℕ) [NeZero q] (P : SP d), IsUnit (q : Γ(P.X, ⊤)) →
  ∀ (n m i j : ℤ) (a : Ht q (sch.obj P.X) n i) (b : Ht q (sch.obj P.Z) m j),
    (Hs.fgt q (opn P.U) (n + m + 2 * d) (i + j + d) (purT T q P (n + m) (i + j) (cup q (pull _ (sch.map P.ι) _ _ a) b)) :
      Ht q (sch.obj P.X) (n + m + 2 * d) (i + j + d)) =
      (cup q a (Hs.fgt q (opn P.U) (m + 2 * d) (j + d) (purT T q P m j b) : Ht q (sch.obj P.X) (m + 2 * d) (j + d))).cast
        (by ring) (by ring)
def EtalePurityReduction : Prop := Hyp → LeafCl → ∀ d (T : ∀ P : SP d, Tube P),
  ∀ (q : ℕ) [NeZero q] (P : SP d), IsUnit (q : Γ(P.X, ⊤)) →
  ∀ r : ℕ, r ∣ q → ∀ (n i : ℤ) (a : Ht q (sch.obj P.Z) n i),
    (purT T r P n i (red q r _ _ _ a)).1 = red q r _ _ _ (purT T q P n i a).1
end LateralTheory.CohomologicalPurity


