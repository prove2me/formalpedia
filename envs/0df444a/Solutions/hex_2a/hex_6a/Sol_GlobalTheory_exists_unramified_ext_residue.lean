-- Prove2me | solution 1 for GlobalTheory.exists_unramified_ext_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:04:30.871369+00:00
-- url     : https://prove2.me/submissions/69c24026-5b33-4e40-8e42-45c5e44d413d

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_dd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrResidueLiftIrreducible
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_UnramExt_isAdicComplete_of_finite_basis
import Theorems.hex_7c.hex_57.Thm_GlobalTheory_UnramExt_exists_unit_mul_pow
import Theorems.hex_83.hex_bc.Thm_GlobalTheory_UnramExt_isDomain_of_maximalIdeal_eq_span
import Theorems.hex_8f.hex_3f.Thm_GlobalTheory_LN_cDvr_iff
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open IsLocalRing GlobalTheory.LN Polynomial
open GlobalTheory.UnramExt
namespace GlobalTheory
theorem _root_.solution : ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ {L : Type} [Field L] (v : ResidueField W →+* L), v.Finite → v.FormallyUnramified → ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsLocalRing V) (f : W →+* V) (τ : L →+* ResidueField V), CDvr V ∧ Function.Injective f ∧ IsLocalHom f ∧ (∀ ϖ : W, Irreducible ϖ → Irreducible (f ϖ)) ∧ ∀ w : W, τ (v (residue W w)) = residue V (f w) := by
  intro W _ _ _ hW L _ v hfin hfu
  obtain ⟨hdvr, hcomp, hchar⟩ := (cDvr_iff W).1 hW
  letI : Algebra (ResidueField W) L := v.toAlgebra
  haveI : Module.Finite (ResidueField W) L := hfin
  haveI : Algebra.FormallyUnramified (ResidueField W) L := hfu
  haveI : Algebra.IsSeparable (ResidueField W) L := Algebra.FormallyUnramified.isSeparable _ _
  let pb : PowerBasis (ResidueField W) L := Field.powerBasisOfFiniteOfSeparable _ L
  set gb := minpoly (ResidueField W) pb.gen with hgb
  have hgb_mon : gb.Monic := minpoly.monic pb.isIntegral_gen
  have hgb_irr : Irreducible gb := minpoly.irreducible pb.isIntegral_gen
  have hgb_deg : 0 < gb.natDegree := minpoly.natDegree_pos pb.isIntegral_gen
  have hlift : gb ∈ lifts (residue W) :=
    (lifts_iff_coeff_lifts gb).2 fun n => residue_surjective _
  obtain ⟨g, hgmap, hgdeg, hgmon⟩ := lifts_and_natDegree_eq_and_monic hlift hgb_mon
  have hgdeg' : g.degree ≠ 0 := by
    rw [degree_eq_natDegree hgmon.ne_zero, hgdeg]
    exact_mod_cast hgb_deg.ne'
  let V := AdjoinRoot g
  let f : W →+* V := algebraMap W V
  have hfof : f = AdjoinRoot.of g := AdjoinRoot.algebraMap_eq g
  have hfinj : Function.Injective f := by
    rw [hfof]; exact AdjoinRoot.of.injective_of_degree_ne_zero hgdeg'
  let pbV : PowerBasis W V := AdjoinRoot.powerBasis' hgmon
  haveI : Module.Finite W V := pbV.finite
  haveI : Algebra.IsIntegral W V := inferInstance
  haveI : IsNoetherianRing V := isNoetherian_of_tower W (inferInstance : IsNoetherian W V)
  set mW := maximalIdeal W with hmWdef
  set M : Ideal V := Ideal.map f mW with hMdef

  have hirr : Irreducible (g.map (Ideal.Quotient.mk mW)) := by
    have := hgb_irr
    rw [← hgmap] at this
    exact this
  haveI hmWmax : mW.IsMaximal := maximalIdeal.isMaximal W
  letI : Field (W ⧸ mW) := Ideal.Quotient.field mW
  have hM : M.IsMaximal := by
    have h1 := PrincipalIdealRing.isMaximal_of_irreducible hirr
    have h2 := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 h1
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have e := AdjoinRoot.quotEquivQuotMap g mW
    rw [hMdef, hfof]
    exact MulEquiv.isField h2 e.toRingEquiv.toMulEquiv
  have huniq : ∀ P : Ideal V, P.IsMaximal → P = M := by
    intro P hP
    have h1 : (P.comap (algebraMap W V)).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
    have h2 : P.comap f = mW := IsLocalRing.eq_maximalIdeal h1
    have h3 : M ≤ P := Ideal.map_le_iff_le_comap.2 h2.ge
    exact (hM.eq_of_le hP.ne_top h3).symm
  haveI : IsLocalRing V := IsLocalRing.of_unique_max_ideal ⟨M, hM, fun P hP => huniq P hP⟩
  have hmV : maximalIdeal V = M := huniq _ (maximalIdeal.isMaximal V)
  have hspan : ∀ ϖ : W, Irreducible ϖ → maximalIdeal V = Ideal.span {f ϖ} := by
    intro ϖ hϖ
    rw [hmV, hMdef, hmWdef, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hpow : ∀ n : ℕ, f ϖ₀ ^ n ≠ 0 := by
    intro n h
    rw [← map_pow, ← map_zero f] at h
    exact pow_ne_zero n hϖ₀.ne_zero (hfinj h)
  haveI hdom : IsDomain V := isDomain_of_maximalIdeal_eq_span (hspan ϖ₀ hϖ₀) hpow
  have hirrV : Irreducible (f ϖ₀) := by
    have hprime : (Ideal.span {f ϖ₀}).IsPrime := by
      rw [← hspan ϖ₀ hϖ₀]; exact (maximalIdeal.isMaximal V).isPrime
    have hne : f ϖ₀ ≠ 0 := by simpa using hpow 1
    exact ((Ideal.span_singleton_prime hne).1 hprime).irreducible
  haveI hdvrV : IsDiscreteValuationRing V := by
    refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨f ϖ₀, hirrV, ?_⟩
    intro x hx
    obtain ⟨n, u, hu, rfl⟩ := exists_unit_mul_pow (hspan ϖ₀ hϖ₀) x hx
    exact ⟨n, hu.unit, by simp [mul_comm]⟩
  haveI hloc : IsLocalHom f := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have : f a ∈ maximalIdeal V := by
      rw [hmV]; exact Ideal.mem_map_of_mem f ((mem_maximalIdeal a).2 hna)
    exact (mem_maximalIdeal _).1 this ha
  haveI : IsAdicComplete mW W := hcomp
  have hcompV : IsAdicComplete (maximalIdeal V) V := by
    rw [hmV, hMdef]
    exact (IsAdicComplete.map_algebraMap_iff mW V).2 (isAdicComplete_of_finite_basis pbV.basis mW)
  haveI : CharZero W := hchar
  have hcharV : CharZero V := charZero_of_injective_ringHom hfinj

  letI : Algebra (ResidueField W) (ResidueField V) := (ResidueField.map f).toAlgebra
  have hroot : aeval (residue V (AdjoinRoot.root g)) gb = 0 := by
    rw [aeval_def, ← hgmap, eval₂_map]
    change eval₂ ((ResidueField.map f).comp (residue W)) _ g = 0
    rw [ResidueField.map_comp_residue, ← hom_eval₂, hfof, AdjoinRoot.eval₂_root, map_zero]
  let τ : L →ₐ[ResidueField W] ResidueField V := pb.lift _ hroot
  refine ⟨V, inferInstance, hdom, inferInstance, f, τ.toRingHom, (cDvr_iff V).2 ⟨hdvrV, hcompV, hcharV⟩,
    hfinj, hloc, fun ϖ hϖ => ?_, fun w => ?_⟩
  · exact (IsDiscreteValuationRing.irreducible_iff_uniformizer (f ϖ)).2 (hspan ϖ hϖ)
  · have := τ.commutes (residue W w)
    exact this.trans (ResidueField.map_residue f w)
end GlobalTheory
