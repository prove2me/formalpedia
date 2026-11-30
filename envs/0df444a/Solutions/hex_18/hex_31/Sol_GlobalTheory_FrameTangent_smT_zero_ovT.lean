-- Prove2me | solution 1 for GlobalTheory.FrameTangent.smT_zero_ovT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:56:16.25124+00:00
-- url     : https://prove2.me/submissions/44de385c-2336-4aaa-a064-9b1797e6bdb7

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_92.hex_8e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanAlg
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_FrameTangent_smT_left
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FrameTangent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
section Alg
end Alg
section Scal
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
variable {G : Over X0} [GrpObj G]
section Comb
variable [IsCommMonObj G]
end Comb
end Scal
section TanSAB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
private theorem eps_zero_lemma :
    epsMul (0 : S) = (algebraMap S (DualNumber S)).comp (TrivSqZeroExt.fstHom S S S).toRingHom :=
  RingHom.ext fun z => TrivSqZeroExt.ext (by simp [epsMul, TrivSqZeroExt.algebraMap_eq_inl])
    (by simp [epsMul, TrivSqZeroExt.algebraMap_eq_inl])
private theorem one_left_lemma_3 {G : Over X0} [GrpObj G] :
    (1 : tEpsG x0 ⟶ G).left = spMap (algebraMap S (DualNumber S)) ≫ (1 : Over.mk x0 ⟶ G).left := by
  have h : (Over.homMk (spMap (algebraMap S (DualNumber S))) rfl : tEpsG x0 ⟶ Over.mk x0) ≫
      (1 : Over.mk x0 ⟶ G) = 1 := MonObj.comp_one _
  exact (congrArg Over.Hom.left h).symm
variable {t x0}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
end TanSAB
section Tan
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (G : Over X0) [GrpObj G] [IsCommMonObj G]
variable {x0 G}
end Tan
end GlobalTheory.FrameTangent
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameTangent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0)
variable {t x0}
namespace GlobalTheory.FrameTangent
theorem _root_.solution {v : Sp (DualNumber S) ⟶ t.G.left} (hv : IsTanAtG t x0 v) : smT x0 0 (ovT hv) = 1 := by
  ext1
  have e : spMap (epsMul (0 : S)) ≫ v = spMap (algebraMap S (DualNumber S)) ≫ (1 : Over.mk x0 ⟶ t.G).left := by
    rw [eps_zero_lemma, ← spMap_comp', Category.assoc, hv.2]
  exact (smT_left x0 0 (ovT hv)).trans (e.trans (one_left_lemma_3 x0 (G := t.G)).symm)
end GlobalTheory.FrameTangent
