-- Prove2me | solution 1 for GlobalTheory.IntegralJets.exists_unit_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:40:00.446744+00:00
-- url     : https://prove2.me/submissions/847d6763-9b96-43d7-a3a4-cbda36c021ac

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_df.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_DualLiftInjective
import Definitions.hex_12.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_AlgChart
import Definitions.hex_80.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LocalResidues
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Theorems.hex_c8.hex_87.Thm_GlobalTheory_IntegralJets_unitAt_iter
import Theorems.hex_71.hex_4c.Thm_GlobalTheory_IntegralJets_exists_root
import Theorems.hex_35.hex_b8.Thm_GlobalTheory_IntegralJets_mem_basicOpen_of_isUnit
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_a5.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_lin
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_22.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_genSec
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_52.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_formEq_of_add
import Theorems.hex_92.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_unitAt_iter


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open ReciprocityTheory.ChartRestriction.G.H1.SquareUnits
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntegralJets
namespace GlobalTheory.IntegralJets
theorem _root_.solution (hL : Laws) (hTW : TwistBCSpanStatement) (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (D : DegPre V) (r : ℕ) (hr : 4 ≤ r) (χ : D.X) :
    ∃ β : D.SecB r χ, (η[D.P.A]).left (closedPoint V) ∈ nonzeroLocus β := by
  let k := AlgebraicClosure (ResidueField V)
  let f : V →+* k := (algebraMap (ResidueField V) k).comp (residue V)
  have hf : IsLocalHom f := inferInstance
  let t : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of V) := Spec.map (CommRingCat.ofHom f)
  let T : Over (Spec (CommRingCat.of V)) := Over.mk t
  let P := D.P
  have hLB := P.isLB
  let o : T ⟶ T ⊗ P.A := lift (𝟙 T) 1
  let y : (T ⊗ P.A).left := o.left (closedPoint k)
  have hy : (snd T P.A).left y = (η[D.P.A]).left (closedPoint V) := by
    have e : o ≫ snd T P.A = toUnit T ≫ η[P.A] := lift_snd _ _
    have e2 := congrArg (fun q => q.left (closedPoint k)) e
    simp only [Over.comp_left, Scheme.Hom.comp_apply, Over.toUnit_left] at e2
    refine e2.trans ((Scheme.Hom.comp_apply _ _ _).trans (congrArg _ ?_))
    exact IsLocalRing.comap_closedPoint f
  obtain ⟨b, hb⟩ := exists_root t hL.mulN P (toUnit _ ≫ D.c χ) r (by omega)
  have hE := unitAt_iter t hL.square P b y (r - 2)
  have hr2 : r - 2 + 2 = r := by omega
  have hr2' : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
  rw [hr2, hb, hr2'] at hE
  have : IsIso (P.A.hom ⁻¹ᵁ ⊤).ι := inferInstanceAs (IsIso P.A.left.topIso.hom)
  let hb' : (T ⊗ P.A).left ⟶ (P.A.hom ⁻¹ᵁ ⊤).toScheme := (translPt P.A b).left ≫ inv (P.A.hom ⁻¹ᵁ ⊤).ι
  have hbι : hb' ≫ (P.A.hom ⁻¹ᵁ ⊤).ι = (translPt P.A b).left := by
    show ((translPt P.A b).left ≫ inv (P.A.hom ⁻¹ᵁ ⊤).ι) ≫ _ = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨hgen, -⟩ := hL.ample _ P r hr
  obtain ⟨M', s', hcov'⟩ := hgen ⊤ (isAffineOpen_top _)
  obtain ⟨m0, hm0⟩ : ∃ m0, hb' y ∈ nonzeroLocus (s' m0) := Opens.mem_iSup.1 (by rw [hcov']; trivial)
  obtain ⟨kk', hkk'⟩ := Opens.mem_iSup.1 hm0
  have hG : UnitAt P.L (fun _ : Fin r => hb' ≫ (P.A.hom ⁻¹ᵁ ⊤).ι) (fun _ => 1) y :=
    ⟨SectionArithmetic.pullSec (s' m0) hb', fun J hJ => by
      have := SectionArithmetic.sval_pullSec (s' m0) hb' (𝟙 _) y hJ
      rw [Category.id_comp] at this
      exact (congrArg IsUnit this).mpr (SectionArithmetic.isUnit_sval (s' m0) hb' y hJ kk' hkk')⟩
  obtain ⟨c, hc⟩ := exists_gen_of_local (V := V) P.L hLB ![(D.c χ).left, (η[P.A]).left] ![-1, 1]
  have hC : UnitAt P.L (fun i => (T ⊗ P.A).hom ≫ ![(D.c χ).left, (η[P.A]).left] i) ![-1, 1] y :=
    ⟨SectionArithmetic.pullSec (Geo.Tor.genSec c hc) (T ⊗ P.A).hom, fun J hJ => by
      rw [SectionArithmetic.sval_pullSec _ _ (𝟙 _) y hJ, sval_genSec c hc _ y hJ]
      exact Units.isUnit _⟩
  have a0 : (snd T P.A).left ≫ D.famφB χ 0 = (snd T P.A).left := Category.comp_id _
  have a1 : (snd T P.A).left ≫ D.famφB χ 1 = (translPt P.A (toUnit T ≫ D.c χ)).left := by
    show (snd T P.A ≫ padd D.P.A (𝟙 D.P.A) (toUnit _ ≫ D.c χ)).left = _
    congr 1
    have e1 : snd T P.A ≫ padd D.P.A (𝟙 D.P.A) (toUnit _ ≫ D.c χ) = snd T P.A * (toUnit _ ≫ D.c χ) := by
      refine (MonObj.comp_mul (snd T P.A) (𝟙 _) (toUnit _ ≫ D.c χ)).trans ?_
      rw [Category.comp_id, ← Category.assoc, comp_toUnit]
    rw [e1, mul_comm]
    show _ = (fst T P.A ≫ toUnit T ≫ D.c χ) * snd T P.A
    rw [← Category.assoc, comp_toUnit]
  have a2 : (snd T P.A).left ≫ D.famφB χ 2 = (T ⊗ P.A).hom ≫ (D.c χ).left := by
    show (snd T P.A ≫ toUnit _ ≫ D.c χ).left = _
    rw [← Category.assoc, comp_toUnit, Over.comp_left, Over.toUnit_left]
  have a3 : (snd T P.A).left ≫ D.famφB χ 3 = (T ⊗ P.A).hom ≫ (η[P.A]).left := by
    show (snd T P.A ≫ toUnit _ ≫ η[P.A]).left = _
    rw [← Category.assoc, comp_toUnit, Over.comp_left, Over.toUnit_left]
  obtain ⟨σ, hσ⟩ : UnitAt P.L (fun i => (snd T P.A).left ≫ D.famφB χ i) (DegPre.famε r) y := by
    refine UnitAt.congr hLB (formEq_of_add fun U _ hh => ?_) ((hE.mul hG).mul hC)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_four, a0, a1, a2, a3, Fin.sum_univ_three,
      Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, hbι, DegPre.famε, Matrix.cons_val, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← natCast_zsmul]
    module
  obtain ⟨m, c', β, hβ⟩ := hTW V D r (by omega) χ k f hf σ
  choose J hJ using fun ψ : (T ⊗ P.A).left ⟶ P.A.left => exists_chart hLB (ψ y)
  have hJ' : Good P.L y J := hJ
  have e := SectionScalarValuation.sval_lin (fun l => (fst T P.A).left.appTop.hom (c' l))
      (fun l => SectionArithmetic.pullSec (β l) (snd T P.A).left) (fun j => hβ j) (𝟙 _) y hJ'
  obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum ((congrArg IsUnit e).mp (hσ J hJ'))
  have hi' := isUnit_of_mul_isUnit_right hi
  rw [SectionArithmetic.sval_pullSec _ _ (𝟙 _) y hJ', Category.id_comp] at hi'
  refine ⟨β i, ?_⟩
  rw [← hy]
  exact Opens.mem_iSup.2 ⟨_, mem_basicOpen_of_isUnit _ y _ (hJ'.mem _ _) _ hi'⟩
end GlobalTheory.IntegralJets
