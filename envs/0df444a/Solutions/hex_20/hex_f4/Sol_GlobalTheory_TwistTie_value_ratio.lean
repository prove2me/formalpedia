-- Prove2me | solution 1 for GlobalTheory.TwistTie.value_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:29:59.721811+00:00
-- url     : https://prove2.me/submissions/0760b206-c86b-4ca7-a7b7-bafe30f50fc1

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_84.hex_5c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PerFrLact
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionShortThetaSeriesRootOfUnityMul
import Definitions.hex_7e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarkedLatticeIsometryDoubleCosetMove
import Definitions.hex_98.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAdelicElementOfMarkedComponentLattice
import Definitions.hex_1b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameFreeFiniteOrderRuleConstPeriodSpace
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_WeightZeroSectionValueConjPoint
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_bd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArchimedeanMatrixUnitaryContinuousMultiplicativeStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvarianceStatement
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_79.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MarkedIsometryHalf
import Theorems.hex_6e.hex_86.Thm_GlobalTheory_Dict_index_eq_of_marked_isometry
import Theorems.hex_85.hex_76.Thm_GlobalTheory_FiniteOrderConst_const_on_period_space
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_Frames_exists_complex_framed_pair
import Theorems.hex_63.hex_55.Thm_GlobalTheory_LevStab_exists_isometry_of_levAut
import Theorems.hex_bc.hex_10.Thm_GlobalTheory_LevStab_map_mem_smul_top
import Theorems.hex_5b.hex_b4.Thm_GlobalTheory_MarkCoset_rational_matrix
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_Relab_relab_good
import Theorems.hex_be.hex_cb.Thm_GlobalTheory_ShortMove_exists_eq_nsmul
import Theorems.hex_d2.hex_66.Thm_GlobalTheory_ShortMove_exists_marked_of_component
import Theorems.hex_70.hex_78.Thm_GlobalTheory_ShortMove_rdU_eq
import Theorems.hex_b0.hex_e2.Thm_GlobalTheory_TwistTie_exists_dict_over
import Theorems.hex_04.hex_b7.Thm_GlobalTheory_TwistTie_marked_isometry_half
import Theorems.hex_e8.hex_43.Thm_GlobalTheory_WeightZeroValue_evR_eq_of_same_point
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistTie
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Matrix
open GlobalTheory.ShortMove GlobalTheory.ShortMoveIso
variable {D : D7} (V : HSp D) {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
  (U : Unf Xo c σ V.rank) (dict : GA D V → Σ k, Frame (U.X k).Ψ V.rank)
  (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)) {g : ℕ} (e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin (Dw.mult τ))
  (F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1))
  (ik : U.Comp → Fin F.n) (φ : ∀ k, (F.Di (ik k)).La ≃ₗ[𝓞 D.host.E] (U.X k).Λ)
  (th : ∀ k, (U.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
  (x₀ : (D.host.E →+* ℂ) → Matrix (Fin V.rank) (Fin V.rank) ℂ)
set_option maxHeartbeats 1000000
theorem solution (hσ : σ = c.F.val.toRingHom) (hA : l.A = 1) (hpq : 1 ≤ Dw.p + Dw.q)
    (hU : IsUnf U) (hW : ∀ k, ModelW V rfl (U.X k)) (hD : DictLat U V rfl dict io e F ik φ th x₀)
    (hι : GlobalTheory.Member.IotaOK Dw V io) (hth : ∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) (hx₀ : ∀ k, IsOrthogonalFrame (U.X k) x₀)
    (f : Rul Xo c) (hf : f ∈ sec Xo c 0 0) (c0 : ℂ) (xi : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ →* ℂˣ)
    (N : ℕ) (hN : 0 < N) (hc0 : c0 ^ N = 1)
    (hxN : ∀ h : GA D V, xi (Matrix.GeneralLinearGroup.det (finHom V h)) ^ N = 1)
    (hval : ∀ h γ : GA D V, MarkBy U V rfl dict io F ik φ h γ → rdU U f (dict h).1 (dict h).2 =
      c0 * ((xi (Matrix.GeneralLinearGroup.det (finHom V (γ * h))) : ℂˣ) : ℂ))
    (hxi : ∀ γ ∈ GQ V, xi (Matrix.GeneralLinearGroup.det (finHom V γ)) = 1)
    (s : Sim Dw) (ρ : Xo.X ≅ Xo.X) (hρ : Xo.LevAut s ρ) (κ : GA D V) (hκ : latGHat V κ = latGHat V 1)
    (hκ' : ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 D.host.E) Dw.La), ∃ w ∈ latGHat V 1,
      (finHom V κ).1.mulVec (finVec V (io a)) = finVec V (io (s.f l.M a)) + l.M • w)
    (a : c.F) (ha : (a : ℂ) = (xi (Matrix.GeneralLinearGroup.det (finHom V κ)) : ℂˣ))
    (K : Type) [Field K] [Algebra c.F K] (y y' : FrPt Xo c K) (hy : y'.x = y.x ≫ ρ.hom) :
    evR Xo c f y' = algebraMap c.F K a * evR Xo c f y := by
  subst hσ
  have hσ : GoodEmb c c.F.val.toRingHom := rfl
  have hc0' : c0 ≠ 0 := by rintro rfl; rw [zero_pow hN.ne'] at hc0; exact zero_ne_one hc0
  have hty := (GlobalTheory.Relab.relab_good _ H l c _ hσ).2.2.2 Dw g e
  have hfree : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra c.F K] (y y' : FrPt Xo c K), y'.x = y.x →
      evR Xo c f y' = evR Xo c f y := fun K _ _ _ y y' h => by
    obtain ⟨z, z', hz, -, hz'⟩ := GlobalTheory.Frames.exists_complex_framed_pair _ _ _ _ Xo c K y y'
    have := hz' f hf 1 (by
      rw [map_one, one_mul]
      exact GlobalTheory.WeightZeroValue.evR_eq_of_same_point hf (by simpa using hz (𝟙 _) (by simpa using h)))
    rwa [map_one, one_mul] at this
  have val₀ : ∀ h : GA D V, ∃ hx : (dict h).2 ∈ (U.X (dict h).1).dom, toC (evR Xo c f (U.un _ ⟨_, hx⟩)) =
      c0 * ((xi (Matrix.GeneralLinearGroup.det (finHom V h)) : ℂˣ) : ℂ) := by
    intro h
    obtain ⟨γ, hγ, hΛ, hm, -⟩ := hD.2 h
    have hv := hval h γ ⟨hγ, hΛ, hm⟩
    rw [map_mul, map_mul, map_mul, hxi γ hγ, one_mul] at hv
    obtain ⟨hx, ex⟩ := rdU_eq U f _ _ (hv ▸ mul_ne_zero hc0' (Units.ne_zero _))
    exact ⟨hx, ex.symm.trans hv⟩
  choose hdom val₀ using val₀
  have hroot : ∃ N : ℕ, 0 < N ∧ ∀ y : FrPt Xo c (CAt c.F.val.toRingHom), evR Xo c f y ^ N = 1 := ⟨N, hN, fun y => by
    obtain ⟨h, hh⟩ := exists_dict_over V U dict io e F ik φ th x₀ hσ hA hpq hU hW hD hι hth hx₀ hdom y
    rw [GlobalTheory.WeightZeroValue.evR_eq_of_same_point hf hh]
    change toC (evR Xo c f _) ^ N = (1 : ℂ)
    rw [val₀, mul_pow, hc0, ← Units.val_pow_eq_pow_val, hxN, Units.val_one, one_mul]⟩
  have val : ∀ (h : GA D V) (i : Fin F.n) P (y : FrPt Xo c (CAt c.F.val.toRingHom)), i = ik (dict h).1 →
      IsPeriod (F.Di i) (fun j => relab c c.F.val.toRingHom (e j).1) P → y.x = F.u i P →
        toC (evR Xo c f y) = c0 * ((xi (Matrix.GeneralLinearGroup.det (finHom V h)) : ℂˣ) : ℂ) := by
    rintro h _ P y rfl hP hy
    obtain ⟨P₀, -, hP₀, hy₀, -⟩ := hD.1.2 (dict h).1 ⟨_, hdom h⟩
    rw [← val₀, GlobalTheory.FiniteOrderConst.const_on_period_space _ H Dw l Xo c _ f hf hfree hroot g _ F hty _ P P₀ y _ hP hP₀
      hy hy₀]
  have pt : ∀ y : FrPt Xo c (CAt c.F.val.toRingHom), ∃ k P,
      IsPeriod (F.Di (ik k)) (fun j => relab c c.F.val.toRingHom (e j).1) P ∧ y.x = F.u (ik k) P := by
    intro y
    obtain ⟨k, x, t, ht⟩ := hU.2.2.1 y
    obtain ⟨P, -, hP, hy, -⟩ := hD.1.2 k x
    exact ⟨k, P, hP, ht.1.trans hy⟩
  have hA' : ∀ {i i' : Fin F.n} (gam : (F.Di i).La ≃ₗ[𝓞 D.host.E] (F.Di i').La) a,
      ∃ x, gam (F.t i a) = F.t i' a + l.A • x := fun gam a =>
    ⟨gam (F.t _ a) - F.t _ a, by rw [hA, one_smul, add_sub_cancel]⟩
  obtain ⟨z, z', hz, -, hz'⟩ := GlobalTheory.Frames.exists_complex_framed_pair _ _ _ _ Xo c K y y'
  refine hz' f hf a ?_
  replace hz := hz _ hy
  obtain ⟨k, P, hP, hyP⟩ := pt z
  obtain ⟨k', P', hP', hyP'⟩ := pt z'
  obtain ⟨h, hh⟩ := GlobalTheory.ShortMove.exists_marked_of_component D V H Dw l Xo _ g _ F hty _ rfl (U.X k) (ik k) (φ k) io
    (hW k) (hD.1.1 k) hι.emb hι.isom
  obtain ⟨γ₁, hγ₁, hΛ₁, hm₁, -⟩ := hD.2 h
  obtain ⟨γ₂, hγ₂, hΛ₂, hm₂, -⟩ := hD.2 (h * κ)
  obtain ⟨δ₁, hδu₁, hδf₁, -⟩ := GlobalTheory.MarkCoset.rational_matrix V γ₁ hγ₁
  obtain ⟨δ₂, hδu₂, hδf₂, -⟩ := GlobalTheory.MarkCoset.rational_matrix V γ₂ hγ₂
  obtain ⟨g₁, e₁, t₁, -⟩ := marked_isometry_half V l io (U.X k) (U.X (dict h).1) _ _ (φ k) (φ _) (F.t _) (F.t _)
    LinearMap.id h γ₁ 1 (hW k) (hW _) (hD.1.1 k) (hD.1.1 _) δ₁ hδu₁ hδf₁ rfl (fun a _ => ⟨0, zero_mem _, by
      rw [map_one, Units.val_one, Matrix.one_mulVec, smul_zero, add_zero]; rfl⟩) hh
    (by rw [mul_one]; exact ⟨hΛ₁, hm₁⟩)
  obtain ⟨g₂, e₂, t₂, -⟩ := marked_isometry_half V l io (U.X k) (U.X (dict (h * κ)).1) _ _ (φ k) (φ _) (F.t _) (F.t _)
    (s.f l.M) h γ₂ κ (hW k) (hW _) (hD.1.1 k) (hD.1.1 _) δ₂ hδu₂ hδf₂ hκ hκ' hh
    (by rw [mul_assoc]; exact ⟨hΛ₂, hm₂⟩)
  obtain ⟨g₃, e₃, t₃⟩ := GlobalTheory.LevStab.exists_isometry_of_levAut F hρ hP hP' (hyP ▸ hz.symm.trans hyP')
  have i₁ : ik k = ik (dict h).1 := GlobalTheory.Dict.index_eq_of_marked_isometry F hpq hσ hty _ _ g₁ e₁ t₁ (hA' g₁)
  have i₂ : ik k' = ik (dict (h * κ)).1 := by
    refine GlobalTheory.Dict.index_eq_of_marked_isometry F hpq hσ hty _ _ (g₃.symm.trans g₂) (fun a b => ?_)
      (fun a ha => ?_) (hA' _)
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, e₂, ← e₃, g₃.apply_symm_apply, g₃.apply_symm_apply]
    · obtain ⟨x, hx⟩ := t₂ a ha
      obtain ⟨z, hz⟩ := exists_eq_nsmul l (t₃ a) (sub_mem
        (GlobalTheory.LevStab.map_mem_smul_top _ g₃.toLinearMap (GlobalTheory.LevStab.map_mem_smul_top _ _
          (GlobalTheory.LevStab.map_mem_smul_top _ _ ha))) (GlobalTheory.LevStab.map_mem_smul_top _ _ ha))
      refine ⟨x - g₂ (g₃.symm z), ?_⟩
      have : F.t (ik k') a = g₃ (F.t (ik k) (s.f l.M a)) - l.M • z := by rw [← hz, sub_sub_cancel]
      rw [LinearEquiv.trans_apply, this, map_sub, map_sub, g₃.symm_apply_apply, hx, map_nsmul, map_nsmul, smul_sub,
        add_sub_assoc]
  change toC (evR Xo c f z') = (a : ℂ) * toC (evR Xo c f z)
  rw [val _ _ P z i₁ hP hyP, val _ _ P' z' i₂ hP' hyP', ha, map_mul, map_mul, map_mul, Units.val_mul]
  ring
