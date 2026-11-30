-- Prove2me | Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:07.903024+00:00
-- url     : https://prove2.me/theorems/5d74b67f-3f8b-5ab5-9eb9-5b62fa06c033
-- title:
--   Leaf Incl Piece Pf
-- statement:
--   Definitions and structural lemmas for Leaf Incl Piece Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclPiecePf.lean

import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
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
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf
namespace LateralTheory.E.LeafInclPiecePf
theorem incl_comp {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R1 R'' : Subalgebra k Ω} (h1 : R ≤ R1)
    (h : R ≤ R'') (h1' : R1 ≤ R'') : incl h1' ≫ incl h1 = incl h := by
  simp only [incl]
  rw [← Spec.map_comp]
  rfl
def lvl {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R1 R'' : Subalgebra k Ω} (h1 : R ≤ R1) (h : R ≤ R'')
    (h1' : R1 ≤ R'') {D : Scheme.{0}} (q : D ⟶ Sp R) : pullback q (incl h) ⟶ pullback q (incl h1) :=
  pullback.lift (pullback.fst q (incl h)) (pullback.snd q (incl h) ≫ incl h1') (by
    rw [pullback.condition, Category.assoc, incl_comp h1 h h1'])
def descMap {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R R1 R'' : Subalgebra k Ω} (h1 : R ≤ R1) (h : R ≤ R'')
    (h1' : R1 ≤ R'') {DU DW : Scheme.{0}} (qU : DU ⟶ Sp R) (qW : DW ⟶ Sp R)
    (ψ : pullback qW (incl h1) ⟶ pullback qU (incl h1)) (hψ : ψ ≫ pullback.snd qU (incl h1) = pullback.snd qW (incl h1)) :
    pullback qW (incl h) ⟶ pullback qU (incl h) :=
  pullback.lift (lvl h1 h h1' qW ≫ ψ ≫ pullback.fst qU (incl h1)) (pullback.snd qW (incl h)) (by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hψ, lvl, pullback.lift_snd_assoc, Category.assoc, incl_comp h1 h h1'])
def LeafInclMap : Prop := ∀ (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
    (f : X ⟶ Sp Ω), FP f → ∀ (U W : X.Opens) (hWU : W ≤ U) (R : Subalgebra k Ω), R.FG →
    ∀ (DU DW : Scheme.{0}) (qU : DU ⟶ Sp R) (qW : DW ⟶ Sp R) (vU : U.toScheme ⟶ DU) (vW : W.toScheme ⟶ DW),
    FP qU → FP qW → ∀ (hU : IsPullback vU (U.ι ≫ f) qU (toR R)) (hW : IsPullback vW (W.ι ≫ f) qW (toR R)),
    ∃ (R1 : Subalgebra k Ω) (h1 : R ≤ R1), R1.FG ∧
      ∃ ψ : pullback qW (incl h1) ⟶ pullback qU (incl h1),
        ψ ≫ pullback.snd qU (incl h1) = pullback.snd qW (incl h1) ∧
        bcLift h1 hW.w ≫ ψ = X.homOfLE hWU ≫ bcLift h1 hU.w
def LeafInclOpen : Prop := ∀ (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] {X : Scheme.{0}}
    (f : X ⟶ Sp Ω), FP f → ∀ (U W : X.Opens) (hWU : W ≤ U) (R : Subalgebra k Ω), R.FG →
    ∀ (DU DW : Scheme.{0}) (qU : DU ⟶ Sp R) (qW : DW ⟶ Sp R) (vU : U.toScheme ⟶ DU) (vW : W.toScheme ⟶ DW),
    FP qU → FP qW → ∀ (hU : IsPullback vU (U.ι ≫ f) qU (toR R)) (hW : IsPullback vW (W.ι ≫ f) qW (toR R))
    (R1 : Subalgebra k Ω) (h1 : R ≤ R1), R1.FG →
    ∀ (ψ : pullback qW (incl h1) ⟶ pullback qU (incl h1))
      (hψ : ψ ≫ pullback.snd qU (incl h1) = pullback.snd qW (incl h1)),
      bcLift h1 hW.w ≫ ψ = X.homOfLE hWU ≫ bcLift h1 hU.w →
    ∃ R' : Subalgebra k Ω, R1 ≤ R' ∧ R'.FG ∧ ∀ (R'' : Subalgebra k Ω) (h : R ≤ R'') (h1' : R1 ≤ R''), R' ≤ R'' →
      IsOpenImmersion (descMap h1 h h1' qU qW ψ hψ)
end LateralTheory.E.LeafInclPiecePf
end


