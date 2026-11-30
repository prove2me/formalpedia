-- Prove2me | solution 1 for GlobalTheory.IntegralJets.jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:33:09.897254+00:00
-- url     : https://prove2.me/submissions/7c75789c-6b56-47c8-b706-9fb908e8ab7d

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
import Theorems.hex_04.hex_fd.Thm_GlobalTheory_IntegralJets_exists_unit_sec
import Theorems.hex_2f.hex_42.Thm_GlobalTheory_IntegralJets_mem_span_pow
import Theorems.hex_85.hex_53.Thm_GlobalTheory_IntegralJets_subalgebra_eq_top
import Theorems.hex_07.hex_60.Thm_GlobalTheory_IntegralJets_jet_mem
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_IntegralJets_exists_ratio
import Theorems.hex_04.hex_61.Thm_GlobalTheory_IntegralJets_germOf_hom
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_IntegralJets_germOf_ext
import Theorems.hex_2f.hex_fd.Thm_GlobalTheory_IntegralJets_isUnit_of_germOf
import Theorems.hex_5f.hex_b9.Thm_GlobalTheory_IntegralJets_gs_const
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_60.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_sval_pullSec
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_c1.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_H1_LocalResidues_gs_const
import Theorems.hex_8e.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_H1_LocalResidues_sval_rel
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval
import Theorems.hex_13.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_mulSec
import Theorems.hex_1a.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_powSec
import Theorems.hex_ad.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_pullSec
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_52.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_formEq_of_add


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
open Chart
namespace GlobalTheory.IntegralJets
theorem _root_.solution (hL : Laws) (hTW : TwistBCSpanStatement) (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (D : DegPre V) (q n : ℕ) (hq : 4 * n + 4 ≤ q) (χ : D.X) (g : ℕ)
    (x : ∀ m : ℕ, sp (R₀ := V) (JetR V (Fin g) m) ⟶ D.P.A) (hx : IsUnivChart D.P.A g x)
    (τ : LB.Gen (LB.LinComb (Y := Spec (CommRingCat.of (JetR V (Fin g) n))) D.P.L (fun i => (x n).left ≫ D.famφB χ i) (DegPre.famε q))) (hτ : τ.IsGen)
    (a : JetR V (Fin g) n) : ∃ β : D.SecB q χ, ∀ (z : Spec (CommRingCat.of (JetR V (Fin g) n))) (J),
      Good D.P.L z J → sval β (x n).left z J = germOf z a * (val τ (𝟙 _) z J).val := by
  obtain ⟨r, rfl⟩ : ∃ r, q = 4 * n + r := ⟨q - 4 * n, by omega⟩
  have hLB := D.P.isLB
  obtain ⟨β₀, hβ₀⟩ := exists_unit_sec hL hTW V D r (by omega) χ
  let xn : Spec (CommRingCat.of (JetR V (Fin g) n)) ⟶ D.P.A.left := (x n).left
  let W := (D.P.A.hom ⁻¹ᵁ ⊤).toScheme
  let iw : W ⟶ D.P.A.left := (D.P.A.hom ⁻¹ᵁ ⊤).ι
  have : IsIso iw := inferInstanceAs (IsIso D.P.A.left.topIso.hom)
  have : IsIso (⊤ : (Spec (CommRingCat.of V)).Opens).ι :=
    inferInstanceAs (IsIso (Spec (CommRingCat.of V)).topIso.hom)
  let h0 : Spec (CommRingCat.of (JetR V (Fin g) n)) ⟶ W := xn ≫ inv iw
  have h0i : h0 ≫ iw = xn := by
    show (xn ≫ inv iw) ≫ iw = xn
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  obtain ⟨-, hva⟩ := hL.ample _ D.P 4 le_rfl
  obtain ⟨M, s, hcov, hs⟩ := hva ⊤ (isAffineOpen_top _)
  obtain ⟨i0, hi0⟩ : ∃ i0, inv iw ((η[D.P.A]).left (closedPoint V)) ∈ nonzeroLocus (s i0) :=
    Opens.mem_iSup.1 (by rw [hcov]; trivial)
  have hz0 : ∀ z, h0 z ∈ nonzeroLocus (s i0) := fun z => jet_mem hx n (inv iw ⁻¹ᵁ nonzeroLocus (s i0)) hi0 z
  have hle : ⊤ ≤ h0 ⁻¹ᵁ nonzeroLocus (s i0) := fun z _ => hz0 z
  obtain ⟨hD, rr, hrel, hsurj⟩ := hs i0
  let π := h0.appLE (nonzeroLocus (s i0)) ⊤ hle ≫ (Scheme.ΓSpecIso (CommRingCat.of (JetR V (Fin g) n))).hom
  have hπ : ∀ z b, germOf z (π.hom b) = gs h0 z _ b := fun z b =>
    (germOf_hom z _).trans ((gs_appLE h0 _ ⊤ hle (𝟙 _) z trivial b).trans (by rw [Category.id_comp]))
  have hπs : Spec.map π ≫ hD.fromSpec = h0 := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec h0 hD (isAffineOpen_top _) hle
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
    rw [Spec.map_comp, Category.assoc, h, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.id_comp]
  let ρ : Fin (M + 1) → JetR V (Fin g) n := fun i => π.hom (rr i)
  have hσ0 : ∀ z J, Good D.P.L z J → IsUnit (sval (s i0) h0 z J) := fun z J hJ => by
    obtain ⟨kk, hkk⟩ := Opens.mem_iSup.1 (hz0 z)
    exact SectionArithmetic.isUnit_sval (s i0) h0 z hJ kk hkk
  have hβ0 : ∀ z J, Good D.P.L z J → IsUnit (sval β₀ xn z J) := fun z J hJ => by
    obtain ⟨kk, hkk⟩ := Opens.mem_iSup.1 (jet_mem hx n _ hβ₀ z)
    exact SectionArithmetic.isUnit_sval β₀ xn z hJ kk hkk
  have hrelv : ∀ i z J, Good D.P.L z J → sval (s i) h0 z J = germOf z (ρ i) * sval (s i0) h0 z J := fun i z J hJ =>
    (LocalResidues.sval_rel (s i) (s i0) _ (rr i) (hrel i) h0 z hJ (hz0 z)).trans (by rw [← hπ])
  have good : ∀ z : Spec (CommRingCat.of (JetR V (Fin g) n)), ∃ J, Good D.P.L z J := fun z => by
    choose J hJ using fun ψ : Spec (CommRingCat.of (JetR V (Fin g) n)) ⟶ D.P.A.left => exists_chart hLB (ψ z)
    exact ⟨J, hJ⟩
  have hρ1 : ρ i0 = 1 := germOf_ext fun z => by
    obtain ⟨J, hJ⟩ := good z
    rw [map_one]
    exact ((hσ0 z J hJ).mul_left_inj.1 ((hrelv i0 z J hJ).symm.trans (_root_.one_mul _).symm))

  have hadj : Algebra.adjoin V (Set.range ρ) = ⊤ := by
    have hq' : (h0 ≫ (D.P.A.hom ∣_ ⊤)) ≫ (⊤ : (Spec (CommRingCat.of V)).Opens).ι =
        Spec.map (CommRingCat.ofHom (algebraMap V (JetR V (Fin g) n))) := by
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, h0i]
      exact Over.w (x n)
    have hc : ∀ b, π.hom (((D.P.A.hom ∣_ ⊤).appLE ⊤ (nonzeroLocus (s i0)) le_top).hom b) ∈
        Algebra.adjoin V (Set.range ρ) := fun b => by
      let e := (⊤ : (Spec (CommRingCat.of V)).Opens).ι
      let c : V := (Scheme.ΓSpecIso (CommRingCat.of V)).hom.hom (((inv e).app ⊤).hom b)
      have : π.hom (((D.P.A.hom ∣_ ⊤).appLE ⊤ (nonzeroLocus (s i0)) le_top).hom b) = algebraMap V _ c :=
        germOf_ext fun z => by
          refine (hπ z _).trans ((gs_appLE _ _ _ _ h0 z (hz0 z) b).trans (Eq.trans ?_ (gs_const _ z c)))
          have e1 : (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom c = ((inv e).app ⊤).hom b := by simp [c]
          rw [e1]
          refine Eq.trans ?_ (gs_pull _ (inv e) z ⊤ trivial b).symm
          rw [← hq', Category.assoc (h0 ≫ _), IsIso.hom_inv_id, Category.comp_id]
      rw [this]
      exact Subalgebra.algebraMap_mem _ c
    have hall : ∀ b, π.hom b ∈ Algebra.adjoin V (Set.range ρ) := fun b => by
      obtain ⟨p, rfl⟩ := hsurj b
      induction p using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.eval₂Hom_C]; exact hc c
      | add p p' hp hp' => rw [map_add, map_add]; exact add_mem hp hp'
      | mul_X p i hp =>
        rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
        exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
    refine subalgebra_eq_top hx n _ (Spec.map (CommRingCat.ofHom
      (π.hom.codRestrict (Algebra.adjoin V (Set.range ρ)) hall)) ≫ hD.fromSpec ≫ iw) ?_
    rw [← Category.assoc, ← Spec.map_comp]
    refine Eq.trans ?_ h0i
    rw [← hπs, Category.assoc]
    rfl

  have key : ∀ α : Fin n → Fin (M + 1), ∃ S : D.SecB (4 * n + r) χ, ∀ z J, Good D.P.L z J →
      sval S xn z J = germOf z (∏ l, ρ (α l)) * (sval (s i0) h0 z J ^ n * sval β₀ xn z J) := by
    intro α
    obtain ⟨S, hS⟩ := exists_sec hLB (φ' := D.famφB χ) (ε' := DegPre.famε (4 * n + r))
      (formEq_of_add fun U _ hh => by
        have e : inv iw ≫ (D.P.A.hom ⁻¹ᵁ ⊤).ι = D.famφB χ 0 := IsIso.inv_hom_id iw
        rw [Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [Sum.elim_inl, Sum.elim_inr, e, DegPre.famε, Matrix.cons_val, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_prod, ← natCast_zsmul]
        push_cast
        module)
      (SectionArithmetic.mulSec (SectionArithmetic.powSec fun l => SectionArithmetic.pullSec (s (α l)) (inv iw)) β₀)
    refine ⟨S, fun z J hJ => ?_⟩
    have hp : ∀ i, sval (SectionArithmetic.pullSec (s i) (inv iw)) xn z J = germOf z (ρ i) * sval (s i0) h0 z J := fun i =>
      (SectionArithmetic.sval_pullSec (s i) (inv iw) xn z hJ).trans (hrelv i z J hJ)
    have e1 : (∏ i, sval (SectionArithmetic.pullSec (s (α i)) (inv iw)) xn z J) =
        germOf z (∏ l, ρ (α l)) * sval (s i0) h0 z J ^ n :=
      (Finset.prod_congr rfl fun i _ => hp (α i)).trans (by rw [Finset.prod_mul_distrib, Fin.prod_const, map_prod])
    rw [hS _ xn z J hJ, SectionArithmetic.sval_mulSec _ _ _ z hJ, SectionArithmetic.sval_powSec _ _ z hJ, ← _root_.mul_assoc]
    exact congrArg₂ (· * ·) e1 rfl

  obtain ⟨S₀, hS₀⟩ := key fun _ => i0
  obtain ⟨u, hu⟩ := exists_ratio hLB S₀ xn τ hτ
  let w : JetR V (Fin g) n := (Scheme.ΓSpecIso (CommRingCat.of (JetR V (Fin g) n))).hom.hom u
  have hw : ∀ z J, Good D.P.L z J →
      sval (s i0) h0 z J ^ n * sval β₀ xn z J = germOf z w * (val τ (𝟙 _) z J).val := fun z J hJ => by
    have := hS₀ z J hJ
    rw [hu z J hJ, hρ1, Finset.prod_const_one, map_one, _root_.one_mul, ← germOf_hom] at this
    exact this.symm
  obtain ⟨w', hw'⟩ : IsUnit w := isUnit_of_germOf fun z => by
    obtain ⟨J, hJ⟩ := good z
    exact isUnit_of_mul_isUnit_left ((congrArg IsUnit (hw z J hJ)).mp (((hσ0 z J hJ).pow n).mul (hβ0 z J hJ)))
  let N : Submodule V (JetR V (Fin g) n) :=
    { carrier := {v | ∃ β : D.SecB (4 * n + r) χ, ∀ z J, Good D.P.L z J →
        sval β xn z J = germOf z (v * w) * (val τ (𝟙 _) z J).val}
      add_mem' := by
        rintro v v' ⟨β, hβ⟩ ⟨β', hβ'⟩
        refine ⟨SectionArithmetic.secAdd β β', fun z J hJ => ?_⟩
        rw [add_mul, map_add, add_mul, ← hβ z J hJ, ← hβ' z J hJ]
        exact gs_add xn z _ (hJ.mem _ xn) _ _
      zero_mem' := ⟨SectionArithmetic.secZero _, fun z J hJ => by
        rw [zero_mul, map_zero, zero_mul]
        exact (gs_eq xn z _ (hJ.mem _ xn) _).trans ((congrArg _ (map_zero _)).trans (map_zero _))⟩
      smul_mem' := by
        rintro c v ⟨β, hβ⟩
        refine ⟨SectionArithmetic.secCMul (V := D.P.A.hom ⁻¹ᵁ ⊤) (fun _ _ _ => trivial)
          ((D.P.A.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom c)) β, fun z J hJ => ?_⟩
        rw [Algebra.smul_def, _root_.mul_assoc, map_mul, _root_.mul_assoc, ← hβ z J hJ, ← gs_const]
        refine (gs_mul xn z _ (hJ.mem _ xn) _ _).trans (congrArg₂ (· * ·) ?_ rfl)
        refine (gs_res xn z _ (hJ.mem _ xn) _).trans ((gs_pull xn D.P.A.hom z ⊤ trivial _).trans ?_)
        exact congrArg (fun q => gs q z ⊤ _) (Over.w (x n)) }
  have hN : Submodule.span V (Set.range ρ) ^ n ≤ N := by
    rw [Submodule.span_pow (Set.range ρ)]
    refine Submodule.span_le.2 fun v hv => ?_
    obtain ⟨t, rfl⟩ := Set.mem_pow.1 hv
    choose α hα using fun l => (t l).2
    obtain ⟨S, hS⟩ := key α
    refine ⟨S, fun z J hJ => ?_⟩
    have : (List.ofFn fun i => (t i : JetR V (Fin g) n)).prod = ∏ l, ρ (α l) := by
      rw [List.prod_ofFn]
      exact Finset.prod_congr rfl fun l _ => (hα l).symm
    rw [hS z J hJ, hw z J hJ, this, map_mul (germOf z), _root_.mul_assoc]
  obtain ⟨β, hβ⟩ := hN (mem_span_pow (s := Set.range ρ) ⟨i0, hρ1⟩ hadj (jetAug V (Fin g) n) n (ker_jetAug_pow _ _) (a * ↑w'⁻¹))
  refine ⟨β, fun z J hJ => (hβ z J hJ).trans ?_⟩
  rw [← hw', _root_.mul_assoc, Units.inv_mul, _root_.mul_one]
end GlobalTheory.IntegralJets
