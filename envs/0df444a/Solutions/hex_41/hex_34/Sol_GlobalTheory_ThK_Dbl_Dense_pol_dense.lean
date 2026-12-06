-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.pol_dense
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:44:45.249031+00:00
-- url     : https://prove2.me/submissions/0f10d3ce-76ac-4287-9501-9951183676c6

import Mathlib
import Definitions.hex_d3.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SchToPol
import Definitions.hex_89.hex_90.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseG
import Definitions.hex_fb.hex_89.Def_Development_WeilBound_ThetaLifts_LatticeBasics_DenseM
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Theorems.hex_77.hex_c5.Thm_GlobalTheory_ThK_Dbl_Dense_at_reAd
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_ThK_Dbl_Dense_dOp_apply__e56318
import Theorems.hex_83.hex_93.Thm_GlobalTheory_ThK_Dbl_Dense_eq_of_coord
import Theorems.hex_17.hex_42.Thm_GlobalTheory_ThK_Dbl_Dense_eq_of_piInf
import Theorems.hex_84.hex_63.Thm_GlobalTheory_ThK_Dbl_Dense_evI_mul
import Theorems.hex_3b.hex_b0.Thm_GlobalTheory_ThK_Dbl_Dense_evI_reAd
import Theorems.hex_04.hex_56.Thm_GlobalTheory_ThK_Dbl_Dense_evI_sum
import Theorems.hex_37.hex_23.Thm_GlobalTheory_ThK_Dbl_Dense_evI_zero
import Theorems.hex_35.hex_26.Thm_GlobalTheory_ThK_Dbl_Dense_exists_linForm_eq
import Theorems.hex_61.hex_7f.Thm_GlobalTheory_ThK_Dbl_Dense_exists_real_structure
import Theorems.hex_27.hex_bd.Thm_GlobalTheory_ThK_Dbl_Dense_exists_vacuum
import Theorems.hex_23.hex_27.Thm_GlobalTheory_ThK_Dbl_Dense_hasDerivAt_dOp
import Theorems.hex_4e.hex_5f.Thm_GlobalTheory_ThK_Dbl_Dense_hasDerivAt_line
import Theorems.hex_dd.hex_1b.Thm_GlobalTheory_ThK_Dbl_Dense_hf_cs
import Theorems.hex_4d.hex_5a.Thm_GlobalTheory_ThK_Dbl_Dense_hf_cs_cs
import Theorems.hex_58.hex_dd.Thm_GlobalTheory_ThK_Dbl_Dense_map_star_mul
import Theorems.hex_e2.hex_70.Thm_GlobalTheory_ThK_Dbl_Dense_pf_eq_prod
import Theorems.hex_ba.hex_f0.Thm_GlobalTheory_ThK_Dbl_Dense_pf_mem
import Theorems.hex_ed.hex_d9.Thm_GlobalTheory_ThK_Dbl_Dense_phase_line
import Theorems.hex_d7.hex_9b.Thm_GlobalTheory_ThK_Dbl_Dense_pureA_pt
import Theorems.hex_c4.hex_1f.Thm_GlobalTheory_ThK_Dbl_Dense_rOf_add
import Theorems.hex_fc.hex_45.Thm_GlobalTheory_ThK_Dbl_Dense_schwartz_functional_eq_zero_of_dense
import Theorems.hex_13.hex_ea.Thm_GlobalTheory_ThK_Dbl_Dense_star_cs
import Theorems.hex_a5.hex_b8.Thm_GlobalTheory_ThK_Dbl_Dense_stdF_mem
import Theorems.hex_c1.hex_4f.Thm_GlobalTheory_ThK_Dbl_Dense_tens_rOf
import Theorems.hex_97.hex_b4.Thm_GlobalTheory_ThK_Dbl_Dense_tr_apply
import Theorems.hex_c4.hex_73.Thm_GlobalTheory_ThK_Dbl_Dense_trace_symp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
section Tens
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem good_std : Good (stdF (F := F) κ) := ⟨stdF_mem, .of_forall fun _ => rfl⟩
end Tens
end GlobalTheory.ThK.Dbl.Dense
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section Uniq
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
open scoped Classical
theorem actsD_unique (M : Model σ X W) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ)
    {u : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evI F) u) {f f₁ : SInf F (Fin n × Fin d)}
    (h : ActsD (evI F) (M.heisLine ψ u) f f₁) :
    f₁ = dOp (fun i => evI F ((M.co.e u).1 i)) (fun i => evI F ((M.co.e u).2 i)) f := by
  have hg := pf_mem (good_std (F := F) (κ := Fin n × Fin d))
  have h0 : pf (stdF (F := F) (Fin n × Fin d)) 0 = 1 := by
    rw [pf_eq_prod ∅ 0 fun u _ => ⟨rfl, fun i => by simp⟩, Finset.prod_empty]
  ext x
  have hr : Rest (evI F) f (rOf (pf (stdF (Fin n × Fin d)))) :=
    ⟨fun x z hz => rOf_add _ x z hz, Submodule.subset_span ⟨f, _, hg, rfl⟩⟩
  have hab : ∀ t, evI F t = 0 → t • M.co.e u = 0 := fun t ht => by rw [← map_smul, hu t ht, map_zero]
  have h1 := h _ hr (pt x 0)
  have h2 := hasDerivAt_dOp ψ hψ _ _ (fun t ht => congrArg Prod.fst (hab t ht)) (fun t ht => congrArg Prod.snd (hab t ht))
    f _ hr (pt x 0)
  simp only [Model.heisLine, Darboux.rho, map_smul] at h1
  have := h1.unique h2
  simpa [tens_rOf, pureA_pt, h0] using this
end Uniq
end GlobalTheory.ThK.Dbl.Dense
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Dense
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ComplexOrder Kronecker
variable {n d : ℕ}
theorem posDef_cartan {M θ : Matrix (Fin n) (Fin n) ℂ} (hM : Mᴴ = M) (h : IsCartan M θ) : (M * θ.map star).PosDef := by
  obtain ⟨h1, h2, h3⟩ := h
  have hbar : θ.map star * θ.map star = 1 := by
    rw [← map_star_mul, h1, Matrix.map_one _ (by simp) (by simp)]
  have hcomm : θᵀ * M = M * θ.map star := by
    calc θᵀ * M = θᵀ * M * (θ.map star * θ.map star) := by rw [hbar, Matrix.mul_one]
      _ = (θᵀ * M * θ.map star) * θ.map star := by simp only [Matrix.mul_assoc]
      _ = M * θ.map star := by rw [h2]
  have hH : (M * θ.map star).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, hM, ← hcomm]
    congr 1
    ext i j
    simp [Matrix.conjTranspose_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
  have hy : θ *ᵥ star x ≠ 0 := by
    intro h0
    apply hx
    have h5 : θ *ᵥ (θ *ᵥ star x) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at h5
    simpa using h5
  have hs : star (θ *ᵥ star x) = θ.map star *ᵥ x := by
    ext i
    simp [Matrix.mulVec, dotProduct, star_sum, star_mul']
  have heq : (θ *ᵥ (θ *ᵥ star x)) ⬝ᵥ M *ᵥ star (θ *ᵥ star x) = star x ⬝ᵥ (M * θ.map star) *ᵥ x := by
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, hs, Matrix.mulVec_mulVec]
  have hpos := h3 _ hy
  rw [Complex.pos_iff]
  refine ⟨by rw [← heq]; exact hpos, ?_⟩
  have him := hH.im_star_dotProduct_mulVec_self x
  simp only [RCLike.im_to_complex] at him
  exact him.symm
end GlobalTheory.ThK.Dbl.Dense
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Dense
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ComplexOrder Kronecker
variable {n d : ℕ}
variable {A θ : Matrix (Fin n) (Fin n) ℂ} {C θ' : Matrix (Fin d) (Fin d) ℂ}
private theorem kroneckerMap_mul_mulVec_eq_mul_mul_transpose (P : Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ)
    (Z : Matrix (Fin n) (Fin d) ℂ) :
    Matrix.kroneckerMap (fun a b => a * b) P Q *ᵥ (fun p : Fin n × Fin d => Z p.1 p.2) =
      fun p => (P * Z * Qᵀ) p.1 p.2 := by
  funext p
  obtain ⟨i, a⟩ := p
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  ring
end GlobalTheory.ThK.Dbl.Dense
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Dense
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ComplexOrder Kronecker
variable {n d : ℕ}
variable {A θ : Matrix (Fin n) (Fin n) ℂ} {C θ' : Matrix (Fin d) (Fin d) ℂ}
private theorem trace_transpose_mul_eq_star_dotProduct (x W : Matrix (Fin n) (Fin d) ℂ) :
    trace (xᵀ * W) = star (fun p : Fin n × Fin d => x.map star p.1 p.2) ⬝ᵥ (fun p => W p.1 p.2) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Fintype.sum_prod_type, Pi.star_apply, Matrix.map_apply, star_star]
  exact Finset.sum_comm
end GlobalTheory.ThK.Dbl.Dense
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Dense
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ComplexOrder Kronecker
variable {n d : ℕ}
variable {A θ : Matrix (Fin n) (Fin n) ℂ} {C θ' : Matrix (Fin d) (Fin d) ℂ}
theorem hf_neg (hA : Aᴴ = A) (hC : (Complex.I • C)ᴴ = Complex.I • C) (h : IsCartan A θ) (h' : IsCartan (Complex.I • C) θ')
    {x : Matrix (Fin n) (Fin d) ℂ} (hx : x ≠ 0) : (hf A C x (cs θ θ' x)).re < 0 := by
  have hK := (posDef_cartan hA h).kronecker (posDef_cartan hC h')
  have key1 : hf A C x (cs θ θ' x) =
      -trace (xᵀ * (A * θ.map star * x.map star * (Complex.I • C * θ'.map star)ᵀ)) := by
    unfold hf
    rw [star_cs]
    simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.mul_assoc, neg_smul, Matrix.trace_neg, Matrix.mul_neg, Matrix.neg_mul]
  have hz : (fun p : Fin n × Fin d => x.map star p.1 p.2) ≠ 0 := by
    intro h0
    apply hx
    ext i a
    have := congrFun h0 (i, a)
    simpa using this
  have hpos := hK.re_dotProduct_pos hz
  rw [key1, trace_transpose_mul_eq_star_dotProduct, ← kroneckerMap_mul_mulVec_eq_mul_mul_transpose (A * θ.map star) (Complex.I • C * θ'.map star) (x.map star)]
  simp only [RCLike.re_to_complex] at hpos
  rw [Complex.neg_re]
  linarith
end GlobalTheory.ThK.Dbl.Dense
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace Dense
open GlobalTheory.CompanionTheory.CMAdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
theorem exists_isGauss {B : Base F E} (M : Model σ X W) {r s r' s' : ℕ} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s)
    (hW : W.IsSkew σ B r' s') :
    ∃ (Q Q' : (Fin n × Fin d → mixedEmbedding.mixedSpace F) →ₗ[ℝ] (Fin n × Fin d → mixedEmbedding.mixedSpace F) →ₗ[ℝ] ℝ)
      (f : SInf F (Fin n × Fin d)), (∀ x, x ≠ 0 → 0 < Q x x) ∧
      (∀ x, f x = 1 * Complex.exp (-(Q x x : ℂ) - Complex.I * (Q' x x : ℂ))) ∧ M.IsGauss B.ψ B.emb f := by
  have h := hB.cm
  obtain ⟨S, J, sAt, sev, sJ⟩ := exists_real_structure σ h B.emb M.co.e fun w => cs (X.θ w) (W.θ w)
  have hom : ∀ p q, om (tr (Fin n × Fin d)) p q = ∑ w, -(2 * (hf (X.J.map (B.emb w).1) (W.J.map (B.emb w).1)
      ((S p).map (piInf (B.emb w))) ((S q).map (piInf (B.emb w)))).re) := fun p q => by
    have es : ∀ a b : AF F, evI F (a - b) = evI F a - evI F b := fun a b =>
      map_sub (InfiniteAdeleRing.ringEquiv_mixedSpace F) a.1 b.1
    rw [← trace_symp h, M.co.form, es, map_sub, om, tr_apply, tr_apply]
    simp only [dotProduct, evI_sum, evI_mul, congrFun (sev _).1, congrFun (sev _).2]
  have hA : ∀ w, (X.J.map (B.emb w).1)ᴴ = X.J.map (B.emb w).1 := fun w => by
    ext i j
    rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, ← h.2.2.2, hX.herm]
  have hC : ∀ w, (Complex.I • W.J.map (B.emb w).1)ᴴ = Complex.I • W.J.map (B.emb w).1 := fun w => by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, star_mul', ← h.2.2.2, hW.skew]
    simp
  obtain ⟨Q, Q', f, pos, hf', hv⟩ := exists_vacuum (tr (F := F) (Fin n × Fin d))
    (fun x y => by simp only [tr_apply, mul_comm]) J
    (fun p q => by
      simp only [hom, sJ, hf_cs (hX.cartan _) (hW.cartan _), Complex.neg_re, ← Finset.sum_neg_distrib, mul_neg])
    (fun p q => by simp only [hom, sJ, hf_cs_cs (hX.cartan _) (hW.cartan _)])
    (fun p hp => by
      obtain ⟨w, hw⟩ : ∃ w, (S p).map (piInf (B.emb w)) ≠ 0 := by
        by_contra hn
        push Not at hn
        have : S p = 0 := eq_of_piInf h B.emb (sAt p) (fun c _ => smul_zero c) fun w => by rw [hn]; simp
        have e := sev p
        rw [this, map_zero] at e
        exact hp (Prod.ext (e.1.symm.trans (funext fun _ => evI_zero)) (e.2.symm.trans (funext fun _ => evI_zero)))
      simp only [hom, sJ]
      refine Finset.sum_pos' (fun v _ => ?_) ⟨w, Finset.mem_univ _, ?_⟩
      · by_cases hv : (S p).map (piInf (B.emb v)) = 0
        · simp [hv, hf]
        · linarith [hf_neg (hA v) (hC v) (hX.cartan v) (hW.cartan v) hv]
      · linarith [hf_neg (hA w) (hC w) (hX.cartan w) (hW.cartan w) hw])
  refine ⟨Q, Q', f, pos, hf', fun _ => 1, fun u u' hu hu' e g g' hg hg' => ?_⟩
  let p := (fun i => evI F ((M.co.e u).1 i), fun i => evI F ((M.co.e u).2 i))
  have e1 : S p = u := eq_of_coord M (sAt p) hu (sev p).1 (sev p).2
  have e2 : u' = S (J p) := eq_of_piInf h B.emb hu' (sAt _) fun w => by
    rw [e, sJ, e1]
    simp [cs]
  rw [actsD_unique M hB.std hu hg, actsD_unique M hB.std hu' hg']
  ext x
  rw [SchwartzMap.smul_apply, dOp_apply, dOp_apply, e2, (sev _).1, (sev _).2]
  exact hv p x
end Dense
end GlobalTheory.ThK.Dbl
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
theorem fock_mul_linear : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n d : ℕ)
    (Y : Spc F E n) (Z : Spc F E d) (Mo : Model σ Y Z)
    (ψ : AddChar (AF F) ℂ) (τ : ∀ w : InfinitePlace F, GlobalTheory.AdelicU.EmbOver E w), IsStd ψ →
    ∀ (l : (Fin n × Fin d → mixedEmbedding.mixedSpace F) →ₗ[ℝ] ℝ) (f f₁ : SInf F (Fin n × Fin d)),
      f ∈ Mo.Pol ψ τ → (∀ x, f₁ x = (l x : ℂ) * f x) → f₁ ∈ Mo.Pol ψ τ := by
  intro F E _ _ _ _ _ σ n d Y Z Mo ψ τ hψ l f f₁ hf h₁
  obtain ⟨B, hB⟩ := exists_linForm_eq l
  let b : Fin n × Fin d → AF F := fun i => reAd (B i)
  have hb : At (evI F) b := at_reAd B
  have hBe : (fun i => evI F (b i)) = B := funext fun i => evI_reAd (B i)
  let u := Mo.co.e.symm (0, b)
  have hu : At (evI F) u := by
    intro s hs
    show s • Mo.co.e.symm (0, b) = 0
    rw [← map_smul, Prod.smul_mk, smul_zero, hb s hs]
    exact map_zero _
  let c : ℂ := -(2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero]
  have hact : ActsD (evI F) (Mo.heisLine ψ u) f (c • f₁) := by
    intro r hr x
    have key : (fun t : ℝ => Mo.heisLine ψ u t (tens (evI F) f r) x) =
        fun t : ℝ => Complex.exp (-(2 * Real.pi * Complex.I) *
          ((t * linForm (fun i => evI F (b i)) (fun i => evI F (x i)) + t ^ 2 * 0 : ℝ) : ℂ)) *
          (f ((fun i => evI F (x i)) + t • (0 : Fin n × Fin d → mixedEmbedding.mixedSpace F)) * r x) := by
      funext t
      show GlobalTheory.WeilM.schr ψ (Mo.co.e (realAd F t • u)) _ x = _
      rw [map_smul, LinearEquiv.apply_symm_apply]
      show ψ (x ⬝ᵥ (realAd F t • b) + ⅟(2 : AF F) * ((realAd F t • (0 : Fin n × Fin d → AF F)) ⬝ᵥ (realAd F t • b))) *
        tens (evI F) f r (x + realAd F t • (0 : Fin n × Fin d → AF F)) = _
      rw [phase_line ψ hψ 0 b x hb t]
      simp [tens, evI_zero]
    rw [key]
    refine (hasDerivAt_line f _ _ _ _ (r x)).congr_deriv ?_
    show _ = (c • f₁) (fun i => evI F (x i)) * r x
    rw [SchwartzMap.smul_apply, h₁, hBe, ← hB, map_zero, zero_add, smul_eq_mul]
    simp only [c]
    ring
  have hmem : c • f₁ ∈ Mo.Pol ψ τ := by
    refine Submodule.mem_sInf.mpr fun N hN => hN.2 u hu f (Submodule.mem_sInf.mp hf N hN) _ hact
  have := (Mo.Pol ψ τ).smul_mem c⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
end GlobalTheory.ThK.Dbl.Dense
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ThK.Dbl.Dense
open GlobalTheory.CompanionTheory.CMAdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
theorem solution {B : Base F E} (M : Model σ X W) {r s r' s' : ℕ} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s)
    (hW : W.IsSkew σ B r' s') (T : SInf F (Fin n × Fin d) →L[ℂ] ℂ) (hT : ∀ f ∈ M.Pol B.ψ B.emb, T f = 0) : T = 0 := by
  obtain ⟨Q, Q', f, pos, hf', hG⟩ := exists_isGauss M hB hX hW
  exact schwartz_functional_eq_zero_of_dense Q Q' 1 f one_ne_zero pos hf' _ (Submodule.mem_sInf.2 fun _ hN => hN.1 _ hG)
    (fock_mul_linear F E σ n d X W M B.ψ B.emb hB.std) T hT
