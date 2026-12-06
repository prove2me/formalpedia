-- Prove2me | solution 1 for GlobalTheory.T.siegelWeilFree_of_congruent_matrix
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:22:35.184393+00:00
-- url     : https://prove2.me/submissions/36b72e23-8c33-43c0-ba9e-716411ceb167

import Mathlib
import Definitions.hex_4f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrix
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_47.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrixStatement
import Definitions.hex_92.hex_6d.Def_Formalism_UnipotentAdelicQuotients_SWXSDefs
import Theorems.hex_4d.hex_24.Thm_GlobalTheory_CompanionTheory_AdeleTop_adele_top
import Theorems.hex_de.hex_7f.Thm_GlobalTheory_CompanionTheory_SW_HaarCoord_conj_facts
import Theorems.hex_6b.hex_36.Thm_GlobalTheory_CompanionTheory_SW_LatRat_latV_rational
import Theorems.hex_28.hex_b0.Thm_GlobalTheory_CompanionTheory_SW_LatRat_rmul_one
import Theorems.hex_9e.hex_63.Thm_GlobalTheory_CompanionTheory_SW_LatRat_rmul_rmul
import Theorems.hex_f6.hex_3a.Thm_GlobalTheory_CompanionTheory_SW_LocFv_isLocR_Fv
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_Scale_measurable_rmul
import Theorems.hex_a7.hex_e3.Thm_GlobalTheory_CompanionTheory_SW_Scale_projInf_rmul
import Theorems.hex_a9.hex_88.Thm_GlobalTheory_CompanionTheory_SW_Scale_projV_rmul
import Theorems.hex_86.hex_2a.Thm_GlobalTheory_CompanionTheory_SW_TopK_topTens_props
import Theorems.hex_46.hex_81.Thm_GlobalTheory_CompanionTheory_SW_isLocR_Ainf
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Scale_coord_rescale
import Theorems.hex_ef.hex_80.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Scale_exists_den
import Theorems.hex_ec.hex_14.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Scale_isOpen_free
import Theorems.hex_b5.hex_97.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Scale_local_gram_fibration_scaling_free
import Theorems.hex_bf.hex_3f.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Scale_rmul_mem_scaleB
import Theorems.hex_bd.hex_55.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Scale_theta_map_free
import Theorems.hex_0c.hex_d8.Thm_GlobalTheory_T_adelic_tuple_projections
import Theorems.hex_7c.hex_fa.Thm_GlobalTheory_T_euler_product_measure_transport
import Theorems.hex_39.hex_8b.Thm_GlobalTheory_T_hermitian_matrix_euler_product
import Theorems.hex_8a.hex_61.Thm_GlobalTheory_T_right_multiplication_euler_product
import Theorems.hex_85.hex_2b.Thm_GlobalTheory_T_unit_product_closure_properties
import Theorems.hex_98.hex_f3.Thm_PI_VolStabSW_TensAllW_lip_field
import Theorems.hex_46.hex_f1.Thm_PI_VolStabSW_lip_ainf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
section Main
open GlobalTheory.CompanionTheory.SW.Scale
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem sw_free_scale : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) E) (hT : ∀ a b, σ (T b a) = T a b) (g : GL (Fin n) E) (T' : Matrix (Fin n) (Fin n) E) (hT' : ∀ a b, σ (T' b a) = T' a b), T' = cT (σ : E →+* E) (g : Matrix (Fin n) (Fin n) E) * T * g → SWFree σ J T' hT' → SWFree σ J T hT := by
  intro F E _ _ _ _ _ σ hcm M J hJ n T hT g T' hT' hrel hSW d b laminf lam hinf hv μ 𝓕 hH hF minf m
    hminf hm
  have hinv := (HaarCoord.conj_facts hcm).1
  haveI : Module.Finite F E := Module.finite_of_finrank_pos (by rw [hcm.2.2.1]; norm_num)
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin n) (Fin n) E, G = (g : Matrix (Fin n) (Fin n) E) := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : Matrix (Fin n) (Fin n) E, H = ((g⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) :=
    ⟨_, rfl⟩
  have hGH : G * H = 1 := by rw [hG, hHd]; exact Units.mul_inv g
  have hHG : H * G = 1 := by rw [hG, hHd]; exact Units.inv_mul g
  rw [← hG] at hrel
  have hdetH : H.det ≠ 0 := by
    intro h0
    have : H.det * G.det = 1 := by rw [← Matrix.det_mul, hHG, Matrix.det_one]
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hrel' : cT (σ : E →+* E) H * T' * H = T := by
    rw [hrel]
    calc cT (σ : E →+* E) H * (cT (σ : E →+* E) G * T * G) * H
        = (cT (σ : E →+* E) H * cT (σ : E →+* E) G) * T * (G * H) := by
          simp only [Matrix.mul_assoc]
      _ = T := by rw [← _root_.HeckeCharacterZeroLocus.SiegelWeilU.cT_mul, hGH, _root_.HeckeCharacterZeroLocus.SiegelWeilU.cT_one, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨ai, a, hau, hai, hav⟩ := GlobalTheory.T.right_multiplication_euler_product F E σ hcm n M H hdetH
  obtain ⟨ci, c, hcu, hci, hcv⟩ := GlobalTheory.T.hermitian_matrix_euler_product F E σ hcm n H hdetH
  obtain ⟨-, ha0, -, -, hq, -⟩ := GlobalTheory.T.unit_product_closure_properties F ai ci a c hau hcu
  obtain ⟨hci0, hc0, -⟩ := GlobalTheory.T.unit_product_closure_properties F ci ai c a hcu hau
  have hrI : IsLocR (Ainf F) := isLocR_Ainf F hcm.1
  have hrV : ∀ v, IsLocR (Fv F v) := fun v => LocFv.isLocR_Fv F v
  haveI : BorelSpace (Ainf F) := ⟨rfl⟩
  haveI : ∀ v, BorelSpace (Fv F v) := fun _ => ⟨rfl⟩
  have hfI : IsOpen {X : Fin n → Fin M → Ainf F ⊗[F] E | LinearIndependent (Ainf F ⊗[F] E) X} :=
    isOpen_free b (Ainf F) hrI (PI.VolStabSW.lip_ainf F)
  have hfV : ∀ v, IsOpen {X : Fin n → Fin M → Fv F v ⊗[F] E | LinearIndependent (Fv F v ⊗[F] E) X} :=
    fun v => isOpen_free b (Fv F v) (hrV v) (PI.VolStabSW.TensAllW.lip_field _)
  have sInf := local_gram_fibration_scaling_free σ hcm hinv J hJ (Ainf F) hrI b laminf hinf.1 minf hminf hfI H T T' hdetH hT
    hT' hrel' ai ci hci0 hai hci
  have sV := fun v => local_gram_fibration_scaling_free σ hcm hinv J hJ (Fv F v) (hrV v) b (lam v) (hv v).1 (m v) (hm v) (hfV v)
    H T T' hdetH hT hT' hrel' (a v) (c v) (hc0 v) (hav v) (hcv v)
  obtain ⟨⟨t1, t2, t3⟩, -⟩ := AdeleTop.adele_top F
  have me := measurable_rmul σ hcm (AF F) n M (H.map (inclR (F := F) (AF F)))
  have mi : Measurable fun X : Fin n → Fin M → Ainf F ⊗[F] E =>
      rmul (Ainf F) X (H.map (inclR (F := F) (Ainf F))) := by
    obtain ⟨r1, r2, r3, r4, -⟩ := hrI
    exact measurable_rmul σ hcm (Ainf F) n M _
  have mv : ∀ v, Measurable fun X : Fin n → Fin M → Fv F v ⊗[F] E =>
      rmul (Fv F v) X (H.map (inclR (F := F) (Fv F v))) := by
    intro v
    obtain ⟨r1, r2, r3, r4, -⟩ := hrV v
    exact measurable_rmul σ hcm (Fv F v) n M _
  have hE := hSW d b laminf lam hinf hv μ 𝓕 hH hF minf m hminf hm
  have hth := theta_map_free σ hcm J hJ μ 𝓕 hH hF G H T T' hGH hHG hrel' hrel.symm me
  have hlat := (GlobalTheory.T.adelic_tuple_projections F E σ hcm d b n M).2.2.2

  obtain ⟨c₀, hc₀, hden⟩ := exists_den b G
  obtain ⟨kinf, -, hkinf⟩ := coord_rescale σ hcm J (Ainf F) hrI b (scaleB b c₀ hc₀) laminf hinf.1 n minf hminf
  have hkv := fun v => coord_rescale σ hcm J (Fv F v) (hrV v) b (scaleB b c₀ hc₀) (lam v) (hv v).1 n (m v) (hm v)
  choose k hk0 hk using hkv
  have hE' := hSW d (scaleB b c₀ hc₀) laminf lam hinf hv μ 𝓕 hH hF (fun S => kinf • minf S)
    (fun v S => k v • m v S) hkinf hk
  have hfin : ∀ v, m v (hermOf (Fv F v) σ T hT) (latV b v) < ⊤ := by
    intro v
    obtain ⟨r1, r2, r3, r4, -⟩ := id (hrV v)
    obtain ⟨-, -, -, -, -, -, -, hBor, -, -⟩ := GlobalTheory.CompanionTheory.SW.TopK.topTens_props F E σ hcm (Fv F v)
    haveI := hBor n M
    have hL : MeasurableSet (latV b v : Set (Fin n → Fin M → Fv F v ⊗[F] E)) := (hlat.1 v).2.measurableSet
    have hs : ∀ (q : ℝ≥0) (ρ : Measure (Fin n → Fin M → Fv F v ⊗[F] E)) (s : Set _),
        (q • ρ) s = (q : ℝ≥0∞) * ρ s := fun q ρ s => by
      rw [Measure.smul_apply]
      rfl
    have h1 : (k v • m v (hermOf (Fv F v) σ T' hT')) (latV (scaleB b c₀ hc₀) v) < ⊤ := hE'.1 v
    have h2 : m v (hermOf (Fv F v) σ T' hT') (latV (scaleB b c₀ hc₀) v) < ⊤ := by
      by_contra hx
      rw [hs, not_lt_top_iff.1 hx, ENNReal.mul_top (by exact_mod_cast hk0 v)] at h1
      exact lt_irrefl _ h1
    have h3 : (fun X : Fin n → Fin M → Fv F v ⊗[F] E => rmul (Fv F v) X (H.map (inclR (F := F) (Fv F v)))) ⁻¹'
        (latV b v) ⊆ latV (scaleB b c₀ hc₀) v := by
      intro X hX
      have h4 := rmul_mem_scaleB b c₀ hc₀ G v (hden v) hX
      rwa [LatRat.rmul_rmul, ← Matrix.map_mul, hHG, Matrix.map_one _ (map_zero _) (map_one _),
        LatRat.rmul_one] at h4
    have e2 : ((m v (hermOf (Fv F v) σ T' hT')).map
        (fun X => rmul (Fv F v) X (H.map (inclR (F := F) (Fv F v))))) (latV b v) =
        ((a v / c v) • m v (hermOf (Fv F v) σ T hT)) (latV b v) := by rw [sV v]
    rw [Measure.map_apply (mv v) hL, hs] at e2
    by_contra hx
    rw [not_lt_top_iff.1 hx, ENNReal.mul_top (by exact_mod_cast div_ne_zero (ha0 v) (hc0 v))] at e2
    have h5 := (measure_mono h3).trans_lt h2
    rw [e2] at h5
    exact lt_irrefl _ h5
  rw [← hth]
  exact GlobalTheory.T.euler_product_measure_transport F E σ hcm d b n M _ (minf (hermOf (Ainf F) σ T' hT')) (minf (hermOf (Ainf F) σ T hT))
    (fun v => m v (hermOf (Fv F v) σ T' hT')) (fun v => m v (hermOf (Fv F v) σ T hT))
    (fun X => rmul (AF F) X (H.map (inclR (F := F) (AF F))))
    (fun X => rmul (Ainf F) X (H.map (inclR (F := F) (Ainf F))))
    (fun v X => rmul (Fv F v) X (H.map (inclR (F := F) (Fv F v)))) me mi mv
    (fun X => ⟨projInf_rmul X H, fun v => projV_rmul v X H⟩)
    ((LatRat.latV_rational F E σ hcm d b n M).1 H hdetH)
    (ai / ci) (fun v => a v / c v) hq sInf sV hfin hE
end Main
end GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) E) (hT : ∀ a b, σ (T b a) = T a b) (g : GL (Fin n) E) (T' : Matrix (Fin n) (Fin n) E) (hT' : ∀ a b, σ (T' b a) = T' a b), T' = cT (σ : E →+* E) (g : Matrix (Fin n) (Fin n) E) * T * g → SWFree σ J T' hT' → SWFree σ J T hT := by
  first | exact @GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale.sw_free_scale | exact GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale.sw_free_scale | (intros; apply GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale.sw_free_scale <;> assumption)
