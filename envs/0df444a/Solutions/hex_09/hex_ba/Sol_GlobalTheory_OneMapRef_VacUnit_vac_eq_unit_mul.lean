-- Prove2me | solution 1 for GlobalTheory.OneMapRef.VacUnit.vac_eq_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:33:02.046297+00:00
-- url     : https://prove2.me/submissions/66b93b47-5343-47a4-88ea-3373bb2415f0

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctions
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensity
import Definitions.hex_30.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpace
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Definitions.hex_2a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaInnerProductEqRealTorusMean
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeVacuaTensorCorrespondLine
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_12.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_NsmulMemHatA
import Definitions.hex_d4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSqGaussProd
import Theorems.hex_9e.hex_10.Thm_GlobalTheory_Dict_VacProd_prod_eq_mul_thA
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_Ker_LatTens_latO_eq_hatA
import Theorems.hex_c2.hex_06.Thm_GlobalTheory_Ker_ONBasis_isONFr_xB
import Theorems.hex_86.hex_41.Thm_GlobalTheory_Ker_ONBasis_mem_dom
import Theorems.hex_20.hex_6d.Thm_GlobalTheory_Ker_TorusMean_ipO_eq_mean
import Theorems.hex_9e.hex_fe.Thm_GlobalTheory_Ker_ZakEx_isZak_Th
import Theorems.hex_b5.hex_cd.Thm_GlobalTheory_Ker_latVac_th_line
import Theorems.hex_27.hex_28.Thm_GlobalTheory_Ker_zR_laws
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_OneMapRef_Flip_exists_flip_model
import Theorems.hex_8c.hex_66.Thm_GlobalTheory_OneMapRef_VacUnit_exists_nsmul_mem
import Theorems.hex_8c.hex_c5.Thm_GlobalTheory_OneMapRef_VacUnit_frOf_mem_dom
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_OneMapRef_VacUnit_integral_prod_eq
import Theorems.hex_e4.hex_ea.Thm_GlobalTheory_OneMapRef_VacUnit_norm_periodic
import Theorems.hex_78.hex_57.Thm_GlobalTheory_OneMapRef_VacUnit_norm_sq_gauss_prod
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_SW_Base_isIntegral_cc
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_SW_Base_mem_stdL
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.VacUnit
theorem solution : ∀ (D : D7) (S T : HSp D) (r g : ℕ) (hr : T.rank = r) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (X : Data D.host.E r) (eT : D.what₂.Tau ≃ X.Ψ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (hS : IsSet ψ θ S T hr X eT bas), ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → GlobalTheory.Ker.IdemTwo w → ∀ Z : Fam T, IsONeg T X.p0 Z → ∀ (LT : Lt D.host.E T.rank) (L : Lt D.host.E r), SelfD X L → GlobalTheory.Ker.IsAA (latW hr L) LT → ∀ f, IsVacO ψ θ S T (fun _ => 1) (cartZ T X.p0 Z) (stdL D.host.E S.rank : Set (Fin S.rank → D.host.E)) (LT : Set (Fin T.rank → D.host.E)) f → ∀ th : (Fin g → ℂ) → ℂ, IsTheta1 X bas idx w (frOf hr eT Z) L th → MeanOne X bas idx (frOf hr eT Z) L th → ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ p : WO S T, GlobalTheory.Ker.IsRealPt p → f p = a * (GlobalTheory.Ker.gaussR X bas idx (frOf hr eT Z) (GlobalTheory.Ker.zR X idx (frOf hr eT Z) (rePt θ hr eT p)) * ∏ b, th (GlobalTheory.Ker.zR X idx (frOf hr eT Z) (rePt θ hr eT p) b)) := by
  intro D S T r g hr ψ θ X eT bas idx hS w hw hw' hw2 Z hZ LT L hL hA f hf th hth hmean
  subst hr
  obtain ⟨X', m, hq', bas', idx', hs, π, hΛ, hEF, hhe, H⟩ :=
    GlobalTheory.OneMapRef.Flip.exists_flip_model D S T _ g rfl ψ θ X eT bas idx hS (T.rank - X.p0) (Nat.add_sub_cancel' X.p0_le)
  obtain ⟨hB, H⟩ := H Z
  obtain ⟨hsB, hZak, -⟩ := H hZ
  replace hB := hB.1 hZ
  set C := ctxOf hS.1 hS.2.1 hS.2.2.2.1 X' m hq' bas' idx' hs with hC
  set B : C.Bas := fun ρ => (Z ρ).submatrix id π with hBd
  have hsym := hS.2.2.2.2.2.2.2
  have hev := hS.2.2.2.1
  replace hEF : ∀ u v, EF X' u v = EF X u v := hEF
  replace hΛ : X'.Λ = X.Λ := hΛ.trans (Submodule.comap_id _)
  replace hA : Ker.IsAA L LT := hA
  replace hhe : ∀ y φ, heisG X' bas' y φ = heisG X bas y φ := hhe
  have hL' : SelfD X' L := ⟨hL.1, by simpa only [hEF] using hL.2⟩
  have hx' := frOf_mem_dom hS.2.2.2.2.1 hS.2.2.2.2.2.2.1 hZ
  set x := frOf rfl eT Z with hxd
  obtain ⟨-, hv⟩ := hf
  have hstar : ∀ v : Fin S.rank → D.host.E, v ∈ stdL D.host.E S.rank ↔ star v ∈ stdL D.host.E S.rank := by
    have : ∀ v : Fin S.rank → D.host.E, v ∈ stdL D.host.E S.rank → star v ∈ stdL D.host.E S.rank := fun v hv =>
      (SW.Base.mem_stdL _).2 fun a => SW.Base.isIntegral_cc ((SW.Base.mem_stdL _).1 hv a)
    exact fun v => ⟨this v, fun h => by simpa using this _ h⟩
  have hV := SW.Base.stdL_mem_Vset (E := D.host.E) S.rank 1
  obtain ⟨v, hvac⟩ := (TensVac.vacua _ _ X g bas idx S.rank hsym hev w hw hw' L hL 1 _ hV).1
  have hvac' : IsVac X' bas' w (tens (stdL D.host.E S.rank) L) v :=
    ⟨hvac.1, hvac.2.1, fun y hy => by simpa only [SW.epsW, hEF, hhe] using hvac.2.2 y hy⟩
  obtain ⟨t, ht⟩ := (Ker.latVac_th_line D S T C w hw hw' hw2 1 _ hV L hL').2 B hB v hvac' f hv.theta
    (fun τ => by rw [hsB]; exact hv.fock τ) (by rw [← Ker.LatTens.latO_eq_hatA D S T C _ _ LT _ hstar hA]; exact hv.lat)
  have hz := ((hZak v _).1 (Ker.ZakEx.isZak_Th D S T C _ (Ker.ONBasis.mem_dom _ (Ker.ONBasis.isONFr_xB C hB)) v
    hvac.1).1).2
  obtain ⟨κ, hκ⟩ := VacProd.prod_eq_mul_thA _ _ X g bas idx S.rank hsym hev w hw hw' L hL v hvac x hx' th hth
  obtain ⟨A, F, hAm, hF, hm⟩ := hmean
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ : ∃ z, th z ≠ 0 := by
      by_contra! h0
      simp [h0] at hm
    exact Finset.prod_ne_zero_iff.2 (fun _ _ => hz) ((hκ fun _ => z).trans (zero_mul _))
  have hfp : ∀ p : WO S T, Ker.IsRealPt p → f p = t / κ * (Ker.gaussR X bas idx x (Ker.zR X idx x (rePt θ rfl eT p)) *
      ∏ b, th (Ker.zR X idx x (rePt θ rfl eT p) b)) := fun p hp => by
    rw [ht, Pi.smul_apply, hz p hp, hκ, Ker.thR, smul_eq_mul]
    field_simp
  refine ⟨t / κ, ?_, hfp⟩
  generalize t / κ = a at hfp
  obtain ⟨⟨⟨μ, 𝓕⟩, hμ⟩, hn⟩ := hv.norm
  have h1 : nrm2 μ 𝓕 f = 1 := hn _ hμ
  obtain ⟨N₀, hN₀, hN⟩ := Ker.TorusMean.ipO_eq_mean D S T C μ 𝓕 hμ f f hv.theta hv.theta
  obtain ⟨N₁, hN₁, hN'⟩ := exists_nsmul_mem X.Λ_fg (TensLat.span_of_selfD X hL)
  obtain ⟨⟨Fd, hFd⟩, hN⟩ := hN (N₀ * N₁) (Nat.mul_pos hN₀ hN₁) (Dvd.intro _ rfl)
  obtain ⟨⟨e₀, he₀⟩, -⟩ := Ker.zR_laws _ _ X g _ (Nat.add_sub_cancel' X.p0_le) bas idx S.rank hsym hev x hx'
  let J := conjPt (eT.symm.trans m.e) S.rank
  let e := J.toContinuousLinearEquiv.trans e₀
  have hJ : ∀ p : WO S T, e (C.realPt p) = Ker.zR X idx x (rePt θ rfl eT p) := fun p => by
    rw [← he₀]
    refine congrArg e₀ ?_
    funext τ k a
    change conj (conj (compAt θ (m.e.symm (m.e (eT.symm τ))) p a k)) = _
    rw [Complex.conj_conj, Equiv.symm_apply_apply]
    rfl
  have hJ' : ∀ y, e (Ker.embR X' y) = Ker.zR X idx x (Ker.embR X y) := fun y => by
    rw [← he₀]
    refine congrArg e₀ ?_
    funext τ k a
    obtain ⟨ρ, rfl⟩ := eT.surjective τ
    change conj ((m.e (eT.symm (eT ρ))).1 (y k a)) = (eT ρ).1 (y k a)
    rw [Equiv.symm_apply_apply, m.e_emb, hS.2.2.2.2.2.2.1, ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj]
  let φ : (Fin g → ℂ) → ℝ := fun z => ‖th z‖ ^ 2 * Real.exp (-Real.pi * (hx X bas idx x z z).re)
  have hφ : Continuous φ := by
    have := hth.1.continuous
    simp only [φ, hx]
    fun_prop
  have : Countable D.host.E := (Module.finBasis ℚ D.host.E).equivFun.injective.countable
  have : Countable A := by
    have : (A : Set (Fin g → ℂ)) ⊆ Set.range (pv X idx x) := fun z hz => by
      obtain ⟨u, -, rfl⟩ := (hAm z).1 hz
      exact ⟨u, rfl⟩
    exact ((Set.countable_range _).mono this).to_subtype
  have : (volume : Measure (Fin T.rank → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (Fin S.rank → Fin T.rank → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (volume : Measure (Ker.WR X' S.rank)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have h2 := integral_prod_eq (volume : Measure (Ker.WR X' S.rank)) e hF hφ (fun z => by positivity)
    (fun p hp z => by
      obtain ⟨u, hu, rfl⟩ := (hAm p).1 hp
      exact norm_periodic hsym hx' hth hu z) hm (Γ := Ker.latR X' S.rank (N₀ * N₁)) (fun u hu => by
      induction hu using AddSubgroup.closure_induction with
      | mem u hu =>
        obtain ⟨y, hy, rfl⟩ := hu
        intro b
        have e1 : (N₀ * N₁) • Ker.embR X' y = Ker.embR X' ((N₀ * N₁) • y) := by
          funext τ k a
          simp [Ker.embR]
        rw [e1, hJ', hAm]
        refine ⟨(N₀ * N₁) • y b, ?_, rfl⟩
        rw [mul_smul]
        exact nsmul_mem (hN' _ (hΛ ▸ hy b)) _
      | zero => simp
      | add u u' _ _ hu hu' => exact fun b => by rw [map_add]; exact add_mem (hu b) (hu' b)
      | neg u _ hu => exact fun b => by rw [map_neg]; exact neg_mem (hu b)) hFd
  have h3 := hN Fd hFd (fun u => ((‖a‖ ^ 2 * ∏ b, φ (e u b) : ℝ) : ℂ)) fun p hp => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hfp p hp, norm_mul, mul_pow, norm_sq_gauss_prod, hJ]
  have h4 : Ker.ipO μ 𝓕 f f = 1 := by
    simp only [Ker.ipO, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal]
    exact_mod_cast h1
  rw [h4, integral_complex_ofReal, integral_const_mul] at h3
  erw [h2] at h3
  have h5 : (1 : ℝ) = (volume Fd).toReal⁻¹ * (‖a‖ ^ 2 * (volume Fd).toReal) := by exact_mod_cast h3
  have h6 : (volume Fd).toReal ≠ 0 := fun h => by simp [h] at h5
  rw [mul_comm, _root_.mul_assoc, mul_inv_cancel₀ h6, _root_.mul_one] at h5
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 h5.symm
