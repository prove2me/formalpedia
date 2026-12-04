-- Prove2me | solution 1 for GlobalTheory.FrameMove.isCombAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:17.980377+00:00
-- url     : https://prove2.me/submissions/6633a380-08dd-4d4a-a3cd-f78cbf5f4153

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_55.hex_f5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_CarriedGeneratorUnique
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Theorems.hex_ad.hex_ff.Thm_GlobalTheory_FrameMove_eps_alg
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_66.hex_7f.Thm_GlobalTheory_LevelFibre_exists_ptEquiv
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {ρ : Xo.X ⟶ Xo.X} (ν : SABMap Xo.univ.t Xo.univ.t ρ)
  {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X}
namespace GlobalTheory.FrameMove
theorem _root_.solution {m : ℕ} {v : Fin m → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left)} (hv : ∀ i, IsTanAt x (v i))
    (a : Fin m → S) {w : Sp (DualNumber S) ⟶ Xo.univ.t.G.left} (hw : IsTanAt x w) :
    IsCombAt (x ≫ ρ) (fun i => v i ≫ ν.φ) a (w ≫ ν.φ) ↔ IsCombAt x v a w := by
  obtain ⟨e, he⟩ := LevelFibre.exists_ptEquiv ν.cart (spMap (algebraMap S (DualNumber S)) ≫ x)
    (spMap (algebraMap S (DualNumber S)) ≫ x ≫ ρ) (Category.assoc _ _ _)
  have hp : ∀ u : Fin m → (tEps x ⟶ Xo.univ.t.G),
      (List.ofFn fun i => e (u i)).prod.left = (List.ofFn u).prod.left ≫ ν.φ := fun u => by
    refine Eq.trans ?_ (he _)
    rw [map_list_prod, List.map_ofFn]
    rfl
  constructor
  · rintro ⟨u', h₁, h₂⟩
    obtain ⟨u, rfl⟩ : ∃ u : Fin m → (tEps x ⟶ Xo.univ.t.G), u' = fun i => e (u i) :=
      ⟨fun i => e.symm (u' i), funext fun i => (e.apply_symm_apply _).symm⟩
    refine ⟨u, fun i => ν.cart.1.hom_ext ?_ ?_, ν.cart.1.hom_ext ((hp u).symm.trans h₂) ?_⟩
    · exact (he _).symm.trans ((h₁ i).trans (Category.assoc _ _ _).symm)
    · refine (Over.w (u i)).trans ?_
      rw [Category.assoc, (hv i).1, ← Category.assoc, eps_alg]
      rfl
    · exact (Over.w _).trans hw.1.symm
  · rintro ⟨u, h₁, h₂⟩
    refine ⟨fun i => e (u i), fun i => (he _).trans ?_, (hp u).trans (by rw [h₂])⟩
    rw [h₁, Category.assoc]
end GlobalTheory.FrameMove
