-- Prove2me | solution 1 for GlobalTheory.ExpFieldCompare.secComb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:03:01.518896+00:00
-- url     : https://prove2.me/submissions/65c20120-d4c8-4935-a9fe-77ae5274f9d5

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Theorems.hex_4d.hex_dc.Thm_GlobalTheory_ExpFieldCompare_invF_genF
import Theorems.hex_f2.hex_47.Thm_GlobalTheory_ExpFieldCompare_invF_pr
import Theorems.hex_c3.hex_dc.Thm_GlobalTheory_ExpFieldCompare_invF_base
import Theorems.hex_6f.hex_07.Thm_GlobalTheory_ExpFieldCompare_genF_toGK
import Theorems.hex_d9.hex_50.Thm_GlobalTheory_ExpFieldCompare_genF_base
import Theorems.hex_64.hex_26.Thm_GlobalTheory_ExpFieldCompare_genF_snd
import Theorems.hex_d6.hex_2a.Thm_GlobalTheory_ExpFieldCompare_powVal_comb
import Theorems.hex_35.hex_ee.Thm_GlobalTheory_ExpFieldCompare_secComb_germ
import Theorems.hex_ea.hex_3b.Thm_GlobalTheory_FieldBaseChange_isoRelM_iff
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpFieldCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {k : ℕ}
namespace GlobalTheory.ExpFieldCompare
theorem _root_.solution (w : IndefiniteRowSideFullHecke.BaseChangeCharts.Ident U) {n : ℕ} (c : Fin n → F) (σ : Fin n → U.SecK k)
    (t : IndefiniteRowSideFullHecke.BaseChangeCharts.SecF F A k) :
    IndefiniteRowSideFullHecke.BaseChangeCharts.SecComb F U w k c σ t ↔ GeneratorPullback.IsoRelM A.L U.LG.L U.gen.hom.left (pullback.fst G.hom (jK R)) w.1
      (prGK G F) k (snd (TFK (R := R) F) A.A).left (U.genF F).left t (UnifPre.gFK (G := G) F) (𝟙 _)
      (∑ i, c i • extendSec U F k (σ i) : GroupSec U F k) := by
  have iff := isoRelM_iff w.1 (prGK G F) k (U.genF F).left (genF_snd U F) (g₂ := UnifPre.gFK (G := G) F) (𝟙 _)
    (Category.id_comp _) t (∑ i, c i • extendSec U F k (σ i) : GroupSec U F k)
  constructor
  · intro H
    refine iff.2 fun y a b ha hb => ?_
    have pt : IndefiniteRowSideFullHecke.BaseChangeCharts.toGK F U ((U.genF F).left y) = prGK G F y :=
      congrArg (fun q : _ ⟶ pullback G.hom (jK R) => q y) (genF_toGK U F)
    have hz : (U.genF F).left y ∈ IndefiniteRowSideFullHecke.BaseChangeCharts.cmpW F U a b :=
      ⟨mem_pull.2 (pt.symm ▸ ha), mem_pull.2 (pt.symm ▸ hb)⟩
    obtain ⟨k₁, k₂⟩ := secComb_germ U F w c σ t (U.genF F).left y a b hz
    have e := k₁.symm.trans ((congrArg (gs (U.genF F).left y _) (H a b)).trans k₂)
    rw [genF_toGK, genF_base] at e
    refine (powVal_comb U F c σ (𝟙 _ ≫ 𝟙 _) y (a := a) ha).trans ?_
    simp only [Category.id_comp]
    exact e.symm
  · intro H a b
    refine fn_ext fun y hy => ?_
    obtain ⟨k₁, k₂⟩ := secComb_germ U F w c σ t (𝟙 _) y a b hy
    have pt : prGK G F ((invF U F).left y) = IndefiniteRowSideFullHecke.BaseChangeCharts.toGK F U y :=
      congrArg (fun q : _ ⟶ pullback G.hom (jK R) => q y) (invF_pr U F)
    have ha : pullback.fst G.hom (jK R) (prGK G F ((invF U F).left y)) ∈ U.LG.L.U a := pt.symm ▸ mem_pull.1 hy.1
    have e := iff.1 H _ (invF U F).left y a b ha (pt.symm ▸ mem_pull.1 hy.2)
    replace e := (powVal_comb U F c σ ((invF U F).left ≫ 𝟙 _) y (a := a) ha).symm.trans e
    rw [Category.comp_id, invF_genF, invF_pr, invF_base] at e
    simp only [Category.id_comp] at k₁ k₂
    exact k₁.trans (e.symm.trans k₂.symm)
end GlobalTheory.ExpFieldCompare
