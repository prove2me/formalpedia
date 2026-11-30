-- Prove2me | Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T01:11:48.985752+00:00
-- url     : https://prove2.me/theorems/49dd81b6-627f-5f9d-a61d-734af24156a5
-- title:
--   Exists Height Le Two Mul Quot Height
-- statement:
--   Definitions and structural lemmas for Exists Height Le Two Mul Quot Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ExistsHeightLeTwoMulQuotHeight.lean

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_ce.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_QuotIntegrableIffCutoff
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_AdelicU_absFin_add_le
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_AdelicU_absFin_le_normFin
import Theorems.hex_24.hex_51.Thm_GlobalTheory_AdelicU_absFin_sum_le
import Theorems.hex_64.hex_89.Thm_GlobalTheory_AdelicU_absFin_tmul_le
import Theorems.hex_b8.hex_7f.Thm_GlobalTheory_AdelicU_heightGL_eq_one_iff
import Theorems.hex_2e.hex_0c.Thm_GlobalTheory_AdelicU_heightGL_inv
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_AdelicU_heightGL_mul_le
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_1a.hex_9a.Thm_GlobalTheory_AdelicU_htOf_eq_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_AdelicU_le_htOf
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff
import Theorems.hex_d7.hex_5a.Thm_GlobalTheory_AdelicU_normFin_one_le
import Theorems.hex_09.hex_40.Thm_GlobalTheory_AdelicU_normInf_le_iff
import Theorems.hex_d4.hex_7e.Thm_GlobalTheory_AdelicU_one_le_heightGL
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_AdelicU_one_le_htOf
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Grow
open scoped TensorProduct NNReal ENNReal Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
theorem continuous_of_le_mul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {q h : G → ℝ}
    (hh : Tendsto h (𝓝 1) (𝓝 1)) (hpos : ∀ k, 0 < h k) (hinv : ∀ k, h k⁻¹ = h k)
    (hq : ∀ g k, q (g * k) ≤ q g * h k) : Continuous q := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have h1 : Tendsto (fun x => h (g⁻¹ * x)) (𝓝 g) (𝓝 1) :=
    hh.comp (Continuous.tendsto' (by fun_prop) g 1 (inv_mul_cancel g))
  have h2 : Tendsto (fun x => q g * h (g⁻¹ * x)) (𝓝 g) (𝓝 (q g)) := by simpa using h1.const_mul (q g)
  have h3 : Tendsto (fun x => q g / h (g⁻¹ * x)) (𝓝 g) (𝓝 (q g)) := by
    have := (tendsto_const_nhds (x := q g)).div h1 one_ne_zero
    rwa [div_one] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 h2 (fun x => ?_) fun x => ?_
  · have := hq x (g⁻¹ * x)⁻¹
    rw [hinv, mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
    exact (div_le_iff₀ (hpos _)).2 this
  · simpa using hq g (g⁻¹ * x)
section GeneralLinearIntegers
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
theorem eventually_absFin_tmul_le_one (x : E) :
    ∀ᶠ a in 𝓝 (0 : AF F), ∀ v, absFin F v (compFin F E v (a ⊗ₜ[F] x)) ≤ 1 := by
  obtain ⟨y, c, rfl⟩ : ∃ (y : 𝓞 E) (c : F), x = c • (y : E) := by
    obtain ⟨m, hm, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2
      (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
    refine ⟨⟨_, hi⟩, (m : F)⁻¹, ?_⟩
    change _ = (m : F)⁻¹ • (m • x)
    rw [← Int.cast_smul_eq_zsmul F, inv_smul_smul₀ (by exact_mod_cast hm)]
  have ho : IsOpen {a : Af F | ∀ v, a v ∈ v.adicCompletionIntegers F} :=
    RestrictedProduct.isOpen_forall_mem
      (A := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
      fun _ => Valued.isOpen_valuationSubring _
  have hs : Continuous (sndA F) := continuous_snd
  have hc : Continuous fun a : AF F => sndA F (algebraMap F (AF F) c * a) :=
    hs.comp (continuous_const.mul continuous_id)
  have h1 : {a : Af F | ∀ v, a v ∈ v.adicCompletionIntegers F} ∈ 𝓝 (0 : Af F) :=
    ho.mem_nhds fun v => zero_mem (v.adicCompletionIntegers F)
  refine Eventually.mono (hc.tendsto' 0 0 (by rw [mul_zero, map_zero]) h1) fun a ha v => ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def]
  refine (absFin_tmul_le F v (evFin F v (algebraMap F (AF F) c * a)) y).trans ?_
  exact Valued.toNormedField.norm_le_one_iff.2 (ha v)
theorem eventually_absFin_le_one_nhds :
    ∀ᶠ z in 𝓝 (0 : AF F ⊗[F] E), ∀ v, absFin F v (compFin F E v z) ≤ 1 := by
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  let b := Module.finBasis F E
  let e := (Algebra.TensorProduct.basis (AF F) b).equivFun
  have h1 : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have h2 : ∀ i, ∀ᶠ z in 𝓝 (0 : AF F ⊗[F] E), ∀ v, absFin F v (compFin F E v (e z i ⊗ₜ[F] b i)) ≤ 1 := fun i =>
    (Continuous.tendsto' ((continuous_apply i).comp h1) 0 0 (by simp)).eventually
      (eventually_absFin_tmul_le_one F (b i))
  refine (eventually_all.2 h2).mono fun z hz v => ?_
  have h3 : z = ∑ i, e z i ⊗ₜ[F] b i := by
    conv_lhs => rw [← (Algebra.TensorProduct.basis (AF F) b).sum_equivFun z]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [e, TensorProduct.smul_tmul']
  rw [h3, map_sum]
  exact absFin_sum_le F v _ _ fun i _ => hz i v
theorem continuous_infEmb_compInf (w : InfinitePlace F) (τ : EmbOver E w) :
    Continuous fun z : AF F ⊗[F] E => infEmb τ (compInf F E w z) := by
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  let b := Module.finBasis F E
  let e := (Algebra.TensorProduct.basis (AF F) b).equivFun
  have h1 : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have h2 : (fun z : AF F ⊗[F] E => infEmb τ (compInf F E w z)) =
      fun z => ∑ i, InfinitePlace.Completion.extensionEmbedding w ((e z i).1 w) * τ.1 (b i) := by
    funext z
    have h3 : z = ∑ i, e z i ⊗ₜ[F] b i := by
      conv_lhs => rw [← (Algebra.TensorProduct.basis (AF F) b).sum_equivFun z]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, TensorProduct.smul_tmul']
    conv_lhs => rw [h3, map_sum, map_sum]
    rfl
  rw [h2]
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const
  exact (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
    ((continuous_apply w).comp (continuous_fst.comp ((continuous_apply i).comp h1)))
variable {n : Type} [Fintype n] [DecidableEq n]
theorem continuous_opNorm : Continuous (opNorm : Matrix n n ℂ → ℝ≥0) :=
  continuous_nnnorm.comp
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
theorem continuous_htInf (w : InfinitePlace F) :
    Continuous fun g : GL n (AF F ⊗[F] E) => htInf F w (bc (compInf F E w) g) := by
  have h : Continuous fun y : Matrix n n (AF F ⊗[F] E) => normInf F w (y.map (compInf F E w)) := by
    classical
    exact Continuous.finset_sup_apply (s := Finset.univ)
      (f := fun (τ : EmbOver E w) (y : Matrix n n (AF F ⊗[F] E)) => opNorm ((y.map (compInf F E w)).map (infEmb τ)))
      fun τ _ => continuous_opNorm.comp (continuous_id.matrix_map (continuous_infEmb_compInf F w τ))
  exact continuous_const.max ((h.comp Units.continuous_val).max (h.comp Units.continuous_coe_inv))
theorem eventually_htFin_eq_one :
    ∀ᶠ g in 𝓝 (1 : GL n (AF F ⊗[F] E)), ∀ v, htFin F v (bc (compFin F E v) g) = 1 := by
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  have h : ∀ᶠ y in 𝓝 (1 : Matrix n n (AF F ⊗[F] E)), ∀ v, normFin F v (y.map (compFin F E v)) ≤ 1 := by
    have h1 : ∀ i j, ∀ᶠ y in 𝓝 (1 : Matrix n n (AF F ⊗[F] E)),
        ∀ v, absFin F v (compFin F E v ((y - 1) i j)) ≤ 1 := fun i j =>
      (Continuous.tendsto' (f := fun y : Matrix n n (AF F ⊗[F] E) => (y - 1) i j)
        ((continuous_id.sub continuous_const).matrix_elem i j) 1 0 (by simp)).eventually
        (eventually_absFin_le_one_nhds F)
    refine (eventually_all.2 fun i => eventually_all.2 (h1 i)).mono fun y hy v => (normFin_le_iff F v).2 fun i j => ?_
    have e : (y.map (compFin F E v)) i j = compFin F E v ((y - 1) i j) + (1 : Matrix n n (Fv F v ⊗[F] E)) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [e]
    exact (absFin_add_le F v _ _).trans (max_le (hy i j v) ((absFin_le_normFin F v _ i j).trans (normFin_one_le F v)))
  have h1 := (Units.continuous_val.tendsto' (1 : GL n (AF F ⊗[F] E)) 1 rfl).eventually h
  have h2 := (Units.continuous_coe_inv.tendsto' (1 : GL n (AF F ⊗[F] E)) 1 rfl).eventually h
  exact (h1.and h2).mono fun g hg v => htOf_eq_one.2 ⟨hg.1 v, hg.2 v⟩
theorem continuous_heightGL : Continuous (heightGL F : GL n (AF F ⊗[F] E) → ℝ≥0) := by
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  have h1 : Continuous fun g : GL n (AF F ⊗[F] E) => ∏ w, htInf F w (bc (compInf F E w) g) :=
    continuous_finsetProd _ fun w _ => continuous_htInf F w
  have h2 : Tendsto (heightGL F : GL n (AF F ⊗[F] E) → ℝ≥0) (𝓝 1) (𝓝 1) := by
    refine (h1.tendsto' 1 1 ?_).congr' ((eventually_htFin_eq_one F).mono fun g hg => ?_)
    · exact Finset.prod_eq_one fun w _ => ((heightGL_eq_one_iff F).1 (heightGL_one F)).1 w
    · simp [heightGL, hg]
  refine continuous_induced_rng.2 (continuous_of_le_mul (q := fun g => (heightGL F g : ℝ)) (h := fun g => (heightGL F g : ℝ))
    (NNReal.tendsto_coe.2 h2) (fun k => ?_) (fun k => by rw [heightGL_inv]) fun g k => ?_)
  · exact_mod_cast zero_lt_one.trans_le (one_le_heightGL F k)
  · exact_mod_cast heightGL_mul_le F g k
theorem htInf_le_heightGL (g : GL n (AF F ⊗[F] E)) (w : InfinitePlace F) :
    htInf F w (bc (compInf F E w) g) ≤ heightGL F g :=
  (Finset.single_le_prod' (f := fun w => htInf F w (bc (compInf F E w) g)) (fun _ _ => one_le_htOf _ _)
    (Finset.mem_univ w)).trans (le_mul_of_one_le_right' (one_le_finprod' fun _ => one_le_htOf _ _))
example : 2 ≤ heightGL F (Matrix.GeneralLinearGroup.scalar (Fin 1)
    (Units.map (inclR (F := F) (AF F) : E →+* _).toMonoidHom (Units.mk0 (2 : E) two_ne_zero))) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨τ⟩ : Nonempty (EmbOver E w) := inferInstance
  refine le_trans ?_ (((normInf_le_iff F w).1 (le_htOf _ _) τ).trans (htInf_le_heightGL F _ w))
  refine le_of_eq_of_le ?_ (le_of_eq (congrArg opNorm (a₁ := (2 : ℂ) • 1) ?_))
  · unfold opNorm
    rw [map_smul, map_one, nnnorm_smul]
    simp
  · ext i j
    obtain rfl := Subsingleton.elim i j
    change _ = infEmb τ (compInf F E w (Matrix.scalar (Fin 1) (inclR (F := F) (AF F) (2 : E)) i i))
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, map_ofNat, map_ofNat, map_ofNat]
    simp
end GeneralLinearIntegers
section Quot
variable {G : Type} [Group G] [MeasurableSpace G] {R : Subgroup G}
def IsQuotIntL1 (μR : Measure R) (μG : Measure G) (f : G → ℂ) (z : ℂ) : Prop :=
  ∃ F : G → ℂ, Integrable F μG ∧ (∀ h, Integrable (fun r : R => F (r * h)) μR) ∧
    (∀ h, f h = ∫ r : R, F (r * h) ∂μR) ∧ z = ∫ g, F g ∂μG
variable {μR : Measure R} {μG : Measure G} {f f' : G → ℂ} {z z' : ℂ}
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
variable [LocallyCompactSpace G] [T2Space G] [SFinite μG] [μG.IsMulLeftInvariant] [μR.IsHaarMeasure] [μR.IsInvInvariant]
end Quot
section Unitary
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V W : HSp D)
def height (g : GA D V) : ℝ := heightGL D.host.F (Formalism.L2.Theta.matHom V g)
theorem one_le_height (g : GA D V) : 1 ≤ height V g := by
  unfold height; exact_mod_cast one_le_heightGL _ _
theorem height_pos (g : GA D V) : 0 < height V g := zero_lt_one.trans_le (one_le_height V g)
@[simp] theorem height_one : height V 1 = 1 := by
  unfold height; rw [map_one, heightGL_one, NNReal.coe_one]
@[simp] theorem height_inv (g : GA D V) : height V g⁻¹ = height V g := by
  unfold height; rw [map_inv, heightGL_inv]
theorem height_mul_le (g h : GA D V) : height V (g * h) ≤ height V g * height V h := by
  unfold height; rw [map_mul]; exact_mod_cast heightGL_mul_le _ _ _
theorem continuous_height : Continuous (height V) :=
  NNReal.continuous_coe.comp ((continuous_heightGL _).comp continuous_subtype_val)
def quotHeight (g : GA D V) : ℝ := ⨅ γ : GQ V, height V (γ * g)
theorem quotHeight_le (g : GA D V) {γ : GA D V} (hγ : γ ∈ GQ V) : quotHeight V g ≤ height V (γ * g) :=
  ciInf_le (f := fun γ : GQ V => height V (γ * g)) ⟨1, by rintro _ ⟨_, rfl⟩; exact one_le_height V _⟩ ⟨γ, hγ⟩
theorem le_quotHeight_iff {g : GA D V} {c : ℝ} : c ≤ quotHeight V g ↔ ∀ γ ∈ GQ V, c ≤ height V (γ * g) :=
  ⟨fun h _ hγ => h.trans (quotHeight_le V g hγ), fun h => le_ciInf fun γ => h γ γ.2⟩
theorem one_le_quotHeight (g : GA D V) : 1 ≤ quotHeight V g := (le_quotHeight_iff V).2 fun _ _ => one_le_height V _
theorem quotHeight_pos (g : GA D V) : 0 < quotHeight V g := zero_lt_one.trans_le (one_le_quotHeight V g)
theorem quotHeight_left {γ : GA D V} (hγ : γ ∈ GQ V) (g : GA D V) : quotHeight V (γ * g) = quotHeight V g := by
  refine le_antisymm ((le_quotHeight_iff V).2 fun δ hδ => ?_) ((le_quotHeight_iff V).2 fun δ hδ => ?_)
  · simpa [mul_assoc] using quotHeight_le V (γ * g) (mul_mem hδ (inv_mem hγ))
  · simpa [mul_assoc] using quotHeight_le V g (mul_mem hδ hγ)
theorem quotHeight_of_mem {γ : GA D V} (hγ : γ ∈ GQ V) : quotHeight V γ = 1 :=
  le_antisymm (by simpa using quotHeight_le V γ (inv_mem hγ)) (one_le_quotHeight V γ)
theorem quotHeight_mul_le (g h : GA D V) : quotHeight V (g * h) ≤ quotHeight V g * height V h := by
  rw [← div_le_iff₀ (height_pos V h)]
  refine (le_quotHeight_iff V).2 fun γ hγ => (div_le_iff₀ (height_pos V h)).2 ?_
  exact (quotHeight_le V _ hγ).trans (by rw [← mul_assoc]; exact height_mul_le V _ _)
theorem continuous_quotHeight : Continuous (quotHeight V) :=
  continuous_of_le_mul ((continuous_height V).tendsto' 1 1 (height_one V)) (height_pos V) (height_inv V)
    (quotHeight_mul_le V)
variable {X : Type} [NormedAddCommGroup X]
def ModGrowthExp (A : ℕ) (f : GA D V → X) : Prop := ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C * height V g ^ A
def ModGrowth (f : GA D V → X) : Prop := ∃ (C : ℝ) (A : ℕ), ∀ g, ‖f g‖ ≤ C * height V g ^ A
def ModGrowth₂ (f : GA D V → GA D W → X) : Prop :=
  ∃ (C : ℝ) (A : ℕ), ∀ g h, ‖f g h‖ ≤ C * (height V g * height W h) ^ A
def UnifModGrowth (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (φ : GA D V → ℂ) : Prop :=
  ∃ A : ℕ, ∀ l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ), (∀ p ∈ l, p.2 ∈ lieAt V p.1) →
    ModGrowthExp V A (l.foldr (fun p f => Rder θ V p.1 p.2 f) φ)
variable {V W}
variable (V)
def RapidDec (Φ : GA D V → X) : Prop :=
  (∀ γ ∈ GQ V, ∀ g, Φ (γ * g) = Φ g) ∧ Continuous Φ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ g, ‖Φ g‖ * quotHeight V g ^ N ≤ C
def decaySize (N : ℕ) (Φ : GA D V → X) : ℝ≥0∞ := ⨆ g, ENNReal.ofReal (‖Φ g‖ * quotHeight V g ^ N)
theorem rapidDec_exp_neg : RapidDec V fun g => (Real.exp (-quotHeight V g) : ℂ) := by
  refine ⟨fun γ hγ g => by simp only [quotHeight_left V hγ],
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_quotHeight V).neg),
    fun N => ⟨N.factorial, fun g => ?_⟩⟩
  have h := Real.pow_div_factorial_le_exp _ (quotHeight_pos V g).le N
  rw [div_le_iff₀ (by positivity)] at h
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h
variable {V}
example : ModGrowthExp V 1 (height V) := ⟨1, fun g => by simp [abs_of_pos (height_pos V g)]⟩
example : ∃ Φ : GA D V → ℂ, RapidDec V Φ ∧ Φ 1 = Real.exp (-1) :=
  ⟨_, rapidDec_exp_neg V, by simp only [quotHeight_of_mem V (one_mem _)]⟩
end Unitary
example {G : Type} [Group G] [MeasurableSpace G] {R : Subgroup G} (μR : Measure R) (μG : Measure G)
    [IsProbabilityMeasure μR] [IsProbabilityMeasure μG] : IsQuotIntL1 μR μG 1 1 :=
  ⟨1, integrable_const _, fun _ => integrable_const _, fun _ => by simp, by simp⟩
end GlobalTheory.Grow
end


