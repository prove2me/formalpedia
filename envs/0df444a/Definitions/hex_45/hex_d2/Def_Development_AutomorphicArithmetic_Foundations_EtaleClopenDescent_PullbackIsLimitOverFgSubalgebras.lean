-- Prove2me | Definitions.hex_45.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_PullbackIsLimitOverFgSubalgebras
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_PullbackIsLimitOverFgSubalgebras
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:18:01.641136+00:00
-- url     : https://prove2.me/theorems/45d29d86-7f3b-5655-bf18-1c23e514eea9
-- title:
--   Pullback Is Limit Over Fg Subalgebras
-- statement:
--   Definitions and structural lemmas for Pullback Is Limit Over Fg Subalgebras, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/PullbackIsLimitOverFgSubalgebras.lean

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_34.hex_ef.Thm_LateralTheory_E_LeafInclDescendPf_bcLift_isPullback
import Theorems.hex_87.hex_09.Thm_LateralTheory_E_LeafInclPiecePf_bcLift_lvl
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
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf
  LateralTheory.E.LeafInclPiecePf
namespace UpperTheory.Cb.PiLocalization₂
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω)
abbrev Lev : Type := {S : Subalgebra k Ω // R ≤ S ∧ S.FG}
theorem lev_directed : IsDirected (Lev R) (· ≤ ·) :=
  ⟨fun a b ↦ ⟨⟨a.1 ⊔ b.1, a.2.1.trans le_sup_left, a.2.2.sup b.2.2⟩,
    (le_sup_left : a.1 ≤ a.1 ⊔ b.1), (le_sup_right : b.1 ≤ a.1 ⊔ b.1)⟩⟩
def rings : Lev R ⥤ CommRingCat.{0} where
  obj s := .of s.1
  map {s t} h := CommRingCat.ofHom (Subalgebra.inclusion (leOfHom h : s.1 ≤ t.1)).toRingHom
def ringsCocone : Cocone (rings R) where
  pt := .of Ω
  ι := { app s := CommRingCat.ofHom (algebraMap s.1 Ω) }
def ringsIsColimit (hR : R.FG) : IsColimit (ringsCocone R) := by
  classical
  have : ReflectsFilteredColimits (forget CommRingCat.{0}) :=
    ⟨fun _ ↦ reflectsColimitsOfShape_of_reflectsIsomorphisms⟩
  have : Nonempty (Lev R) := ⟨⟨R, le_rfl, hR⟩⟩
  have := lev_directed R
  refine isColimitOfReflects (forget _)
    (Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) (fun s a b hab ↦ ?_))
  · let x' : Ω := x
    have hx : (Algebra.adjoin k {x'}).FG := ⟨{x'}, by simp⟩
    refine ⟨⟨R ⊔ Algebra.adjoin k {x'}, le_sup_left, hR.sup hx⟩,
      (⟨x', (le_sup_right : Algebra.adjoin k {x'} ≤ R ⊔ Algebra.adjoin k {x'})
        (Algebra.subset_adjoin rfl)⟩ : (R ⊔ Algebra.adjoin k {x'} : Subalgebra k Ω)), rfl⟩
  · exact ⟨s, 𝟙 s, congrArg _ (Subtype.ext hab)⟩
variable {R} in
theorem lvl_fst {R1 R2 : Subalgebra k Ω} (h1 : R ≤ R1) (h : R ≤ R2) (h' : R1 ≤ R2)
    {D : Scheme.{0}} (q : D ⟶ Sp R) : lvl h1 h h' q ≫ pullback.fst q (incl h1) = pullback.fst q (incl h) :=
  pullback.lift_fst _ _ _
variable {R} in
theorem lvl_snd {R1 R2 : Subalgebra k Ω} (h1 : R ≤ R1) (h : R ≤ R2) (h' : R1 ≤ R2)
    {D : Scheme.{0}} (q : D ⟶ Sp R) :
    lvl h1 h h' q ≫ pullback.snd q (incl h1) = pullback.snd q (incl h) ≫ incl h' :=
  pullback.lift_snd _ _ _
variable {D : Scheme.{0}} (q : D ⟶ Sp R)
def stages : (Lev R)ᵒᵖ ⥤ Scheme.{0} where
  obj s := pullback q (incl s.unop.2.1)
  map {s t} h := lvl t.unop.2.1 s.unop.2.1 (leOfHom h.unop : t.unop.1 ≤ s.unop.1) q
  map_id s := by
    apply pullback.hom_ext
    · rw [lvl_fst, Category.id_comp]
    · rw [lvl_snd, Category.id_comp]
      exact (congrArg _ (Spec.map_id _)).trans (Category.comp_id _)
  map_comp {s t u} f g := by
    apply pullback.hom_ext
    · rw [lvl_fst, Category.assoc, lvl_fst, lvl_fst]
    · rw [lvl_snd, Category.assoc, lvl_snd, ← Category.assoc, lvl_snd, Category.assoc,
        incl_comp (leOfHom g.unop : u.unop.1 ≤ t.unop.1) (leOfHom (f ≫ g).unop : u.unop.1 ≤ s.unop.1)
          (leOfHom f.unop : t.unop.1 ≤ s.unop.1)]
def toBase : stages R q ⟶ (rings R).op ⋙ Scheme.Spec where
  app s := pullback.snd q (incl s.unop.2.1)
  naturality s t h := lvl_snd t.unop.2.1 s.unop.2.1 (leOfHom h.unop : t.unop.1 ≤ s.unop.1) q
variable {R q} in

def stagesCone {Y : Scheme.{0}} {g : Y ⟶ Sp Ω} {v : Y ⟶ D} (w : v ≫ q = g ≫ toR R) :
    Cone (stages R q) where
  pt := Y
  π :=
    { app s := bcLift s.unop.2.1 w
      naturality s t h := (Category.id_comp _).trans
        (bcLift_lvl t.unop.2.1 s.unop.2.1 (leOfHom h.unop : t.unop.1 ≤ s.unop.1) w).symm }
variable {R q} in

def stagesIsLimit (hR : R.FG) {Y : Scheme.{0}} {g : Y ⟶ Sp Ω} {v : Y ⟶ D}
    (hp : IsPullback v g q (toR R)) : IsLimit (stagesCone hp.w) := by
  classical
  have : Nonempty (Lev R) := ⟨⟨R, le_rfl, hR⟩⟩
  have := lev_directed R
  have : IsFiltered (Lev R) := isFiltered_of_directed_le_nonempty _
  have : IsConnected (Lev R)ᵒᵖ := IsCofiltered.isConnected _
  exact isLimitOfIsPullbackOfIsConnected (toBase R q) (stagesCone hp.w)
    (Scheme.Spec.mapCone (ringsCocone R).op)
    { hom := g
      w s := (pullback.lift_snd _ _ _).symm }
    (fun s ↦ bcLift_isPullback s.unop.2.1 hp)
    (isLimitOfPreserves Scheme.Spec (ringsIsColimit R hR).op)
def stagesToConstantSpec : stages R q ⟶ (Functor.const _).obj (Sp R) where
  app s := pullback.fst q (incl s.unop.2.1) ≫ q
  naturality s t h := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (lvl_fst t.unop.2.1 s.unop.2.1 (leOfHom h.unop : t.unop.1 ≤ s.unop.1) q) =≫ q |>.trans rfl |> fun e ↦ by
      simpa [stages] using e
end UpperTheory.Cb.PiLocalization₂
end


