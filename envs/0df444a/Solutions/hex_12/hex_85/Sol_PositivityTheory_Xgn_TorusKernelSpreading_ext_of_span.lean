-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusKernelSpreading.ext_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:42:30.898104+00:00
-- url     : https://prove2.me/submissions/71ecfb38-ff3a-43cc-a783-5490c4bb5ad2

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ad.hex_a9.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusKernelTrivialSpreadsOpen
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusKernelSpreading
namespace PositivityTheory.Xgn.TorusKernelSpreading
theorem _root_.solution {S : Scheme.{0}} {X : Type} [AddCommGroup X] {A : Type} [CommRing A]
    (f g : Sp A ⟶ (splitTorus S X).left) (hw : f ≫ (splitTorus S X).hom = g ≫ (splitTorus S X).hom)
    (s : Set X) (hs : Submodule.span ℤ s = ⊤)
    (h : ∀ x ∈ s, cv f (AddMonoidAlgebra.single x 1) = cv g (AddMonoidAlgebra.single x 1)) : f = g := by
  have hmul : ∀ x y : X, (AddMonoidAlgebra.single (x + y) 1 : AddMonoidAlgebra (ULift.{0} ℤ) X) =
      AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
    intro x y
    rw [AddMonoidAlgebra.single_mul_single, _root_.one_mul]
  have h0 : (AddMonoidAlgebra.single (0 : X) 1 : AddMonoidAlgebra (ULift.{0} ℤ) X) = 1 := rfl
  have hall : ∀ x : X, cv f (AddMonoidAlgebra.single x 1) = cv g (AddMonoidAlgebra.single x 1) := by
    intro x
    have hx : x ∈ AddSubgroup.closure s := by
      rw [← Submodule.span_int_eq_addSubgroupClosure, hs]; trivial
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact h x hx
    | zero => rw [h0, map_one, map_one]
    | add x y _ _ hx hy => rw [hmul, map_mul, map_mul, hx, hy]
    | neg x _ hx =>
      have e1 : cv f (AddMonoidAlgebra.single (-x) 1) * cv f (AddMonoidAlgebra.single x 1) = 1 := by
        rw [← map_mul, ← hmul, neg_add_cancel, h0, map_one]
      have e2 : cv g (AddMonoidAlgebra.single x 1) * cv g (AddMonoidAlgebra.single (-x) 1) = 1 := by
        rw [← map_mul, ← hmul, add_neg_cancel, h0, map_one]
      rw [hx] at e1
      exact left_inv_eq_right_inv e1 e2
  have hcv : cv f = cv g := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) hall
    have : (cv f).comp AddMonoidAlgebra.singleZeroRingHom = (cv g).comp AddMonoidAlgebra.singleZeroRingHom := by
      have h2 : ((cv f).comp AddMonoidAlgebra.singleZeroRingHom).comp (ULift.ringEquiv.{0, 0} (R := ℤ)).symm.toRingHom =
          ((cv g).comp AddMonoidAlgebra.singleZeroRingHom).comp (ULift.ringEquiv.{0, 0} (R := ℤ)).symm.toRingHom :=
        RingHom.ext_int _ _
      ext z
      exact RingHom.congr_fun h2 z.down
    exact RingHom.congr_fun this r
  have hp : f ≫ pr S X = g ≫ pr S X := by
    have : Spec.preimage (f ≫ pr S X) = Spec.preimage (g ≫ pr S X) := CommRingCat.hom_ext hcv
    rw [← Spec.map_preimage (f ≫ pr S X), this, Spec.map_preimage]
  exact pullback.hom_ext hp hw
end PositivityTheory.Xgn.TorusKernelSpreading
