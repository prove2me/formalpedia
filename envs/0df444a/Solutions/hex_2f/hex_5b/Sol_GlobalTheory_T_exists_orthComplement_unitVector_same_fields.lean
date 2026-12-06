-- Prove2me | solution 1 for GlobalTheory.T.exists_orthComplement_unitVector_same_fields
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:09:34.129731+00:00
-- url     : https://prove2.me/submissions/ce661e16-37e2-449a-8610-f6170a51d9f3

import Mathlib
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthComplementUnitVectorSameFields
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_3d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthComplementUnitVectorSameFieldsStatement
import Theorems.hex_67.hex_d8.Thm_Formalism_UG_P_csScale_sigR_mem
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx
import Theorems.hex_32.hex_85.Thm_GlobalTheory_AdelicUnimod_adelic_unimodular
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_d1.hex_38.Thm_GlobalTheory_GaugeTransport_adele_hom_ext
import Theorems.hex_3a.hex_c4.Thm_GlobalTheory_GaugeTransport_covol_map
import Theorems.hex_6e.hex_5e.Thm_GlobalTheory_GaugeTransport_covol_smul
import Theorems.hex_47.hex_c9.Thm_GlobalTheory_GaugeTransport_exists_adele_equiv
import Theorems.hex_49.hex_b7.Thm_GlobalTheory_GaugeTransport_exists_inv
import Theorems.hex_0a.hex_05.Thm_GlobalTheory_GaugeTransport_exists_place_equiv
import Theorems.hex_22.hex_2a.Thm_GlobalTheory_GaugeTransport_exists_unitary_equiv
import Theorems.hex_48.hex_6d.Thm_GlobalTheory_GaugeTransport_map_pi_smul
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_GaugeTransport_mem_of_mem_span
import Theorems.hex_32.hex_6a.Thm_GlobalTheory_GaugeTransport_pos_of_isGauge
import Theorems.hex_15.hex_e4.Thm_GlobalTheory_GaugeTransport_stab_and_cong
import Theorems.hex_3b.hex_3f.Thm_GlobalTheory_GaussMean_Test_lamX_one
import Theorems.hex_ee.hex_a4.Thm_GlobalTheory_PointEquivariance_lamX_eq
import Theorems.hex_83.hex_79.Thm_GlobalTheory_StabUnfold_isClosedEmbedding_of_conj_Kg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.PerpReduce
section Lat
variable {E E' : Type} [Field E] [Field E'] {n : ℕ} (e : E' ≃+* E)
end Lat
end GlobalTheory.PerpReduce
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.PerpReduce
section Lat
variable {E E' : Type} [Field E] [Field E'] {n : ℕ} (e : E' ≃+* E)
end Lat
end GlobalTheory.PerpReduce
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
namespace GlobalTheory.GaugeTransport
section Finite
open Formalism.UG
theorem exists_fin_equiv (I I' : AutInst) (e : I'.E ≃+* I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E)
    (A' : Matrix (Fin I'.n) (Fin I.n) I.E) (xf : I.Gf) (he : ∀ y, e (star y) = star (e y))
    (h1 : A * A' = 1) (h2 : A' * A = 1) (hA : Aᴴ * I.J * A = I'.J.map e)
    (hL : ∀ y : Fin I'.n → I'.E, y ∈ I'.L ↔ A *ᵥ (fun i => e (y i)) ∈ lamX I (1, xf)) :
    ∃ T : I'.Gf ≃ₜ* I.Gf, (∀ g, g ∈ I'.Kset ↔ xf⁻¹ * T g * xf ∈ I.Kset) ∧
      ∀ (g : I'.Gf) (γ : Matrix (Fin I'.n) (Fin I'.n) I'.E),
        I'.fmat g = γ.map (inclE (F := I'.F) (Af I'.F)) ↔
          I.fmat (T g) = (A * γ.map e * A').map (inclE (F := I.F) (Af I.F)) := by
  obtain ⟨ρ, r1, r2⟩ := exists_adele_equiv (F := I.F) (F' := I'.F) e
  set ι := inclE (F := I.F) (E := I.E) (Af I.F) with hι
  set ι' := inclE (F := I'.F) (E := I'.E) (Af I'.F) with hι'
  have s1 : ∀ x, sigR I.cm.sig (Af I.F) (ι x) = ι (star x) := fun x => rfl
  have s2 : ∀ x, sigR I'.cm.sig (Af I'.F) (ι' x) = ι' (star x) := fun x => rfl
  have r3 : ∀ y, ρ (sigR I'.cm.sig (Af I'.F) y) = sigR I.cm.sig (Af I.F) (ρ y) :=
    adele_hom_ext (ρ.toRingHom.comp (sigR I'.cm.sig (Af I'.F))) ((sigR I.cm.sig (Af I.F)).comp ρ.toRingHom)
      (fun y hy => (r2 _).1 (Formalism.UG.P.csScale_sigR_mem _ hy))
      (fun y hy => Formalism.UG.P.csScale_sigR_mem _ ((r2 _).1 hy))
      (fun x => by
        change ρ (sigR _ _ (ι' x)) = sigR _ _ (ρ (ι' x))
        rw [s2, r1, r1, s1, he])
  have k1 : A.map ι * A'.map ι = 1 := by rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have k2 : A'.map ι * A.map ι = 1 := by rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  have k3 : ∀ γ : Matrix (Fin I'.n) (Fin I'.n) I'.E, (γ.map ι').map ρ = (γ.map e).map ι := fun γ => by
    ext i j; exact r1 _
  obtain ⟨T₀, hT₀⟩ := exists_unitary_equiv ρ _ _ r3 (I'.J.map ι') (I.J.map ι) (A.map ι) (A'.map ι) k1 k2 (by
    rw [k3, ← hA, Matrix.map_mul, Matrix.map_mul]
    rfl)
  let T₁ : I'.Gf ≃* I.Gf := T₀
  have hT₁ : ∀ g, I.fmat (T₁ g) = A.map ι * (I'.fmat g).map ρ * A'.map ι := hT₀
  have hLf : I.Lf = latS (F := I.F) (Af I.F) (IntAf I.F I.E) I.L := by
    unfold AutInst.Lf lamAf latS
    rw [Set.image_eq_range]
    rfl
  have hR : ∀ z : Fin I.n → I.E ⊗[I.F] Af I.F, I.fmat xf⁻¹ *ᵥ z ∈ I.Lf ↔
      z ∈ Submodule.span (IntAf I.F I.E)
        ((fun x i => ι (x i)) '' (lamX I (1, xf) : Set (Fin I.n → I.E))) := by
    intro z
    rw [GlobalTheory.PointEquivariance.lamX_eq, hLf]
    exact (Formalism.UG.P.span_recovery_of_integral_adelic_approx Formalism.UG.P.integral_adele_approximation_holds I.F I.E (Fin I.n) I.L
      (Module.Finite.iff_fg.2 I.L_fg) I.L_span _ z).symm
  let Ψ : (Fin I'.n → I'.E ⊗[I'.F] Af I'.F) →+ (Fin I.n → I.E ⊗[I.F] Af I.F) :=
    { toFun := fun w => A.map ι *ᵥ fun i => ρ (w i)
      map_zero' := by
        have : (fun i => ρ ((0 : Fin I'.n → _) i)) = 0 := by funext i; simp
        rw [this, Matrix.mulVec_zero]
      map_add' := fun a b => by
        rw [← Matrix.mulVec_add]
        congr 1
        funext i; simp }
  let Ψ' : (Fin I.n → I.E ⊗[I.F] Af I.F) →+ (Fin I'.n → I'.E ⊗[I'.F] Af I'.F) :=
    { toFun := fun z i => ρ.symm ((A'.map ι *ᵥ z) i)
      map_zero' := by funext i; simp
      map_add' := fun a b => by funext i; simp [Matrix.mulVec_add] }
  have p1 : ∀ w, Ψ' (Ψ w) = w := fun w => by
    funext i
    change ρ.symm ((A'.map ι *ᵥ (A.map ι *ᵥ fun i => ρ (w i))) i) = w i
    rw [Matrix.mulVec_mulVec, k2, Matrix.one_mulVec, ρ.symm_apply_apply]
  have p2 : ∀ z, Ψ (Ψ' z) = z := fun z => by
    change (A.map ι *ᵥ fun i => ρ (ρ.symm ((A'.map ι *ᵥ z) i))) = z
    simp only [ρ.apply_symm_apply]
    rw [Matrix.mulVec_mulVec, k1, Matrix.one_mulVec]
  have p3 : ∀ y : Fin I'.n → I'.E, Ψ (fun i => ι' (y i)) = fun i => ι ((A *ᵥ fun i => e (y i)) i) := by
    intro y
    funext i
    rw [RingHom.map_mulVec]
    change (A.map ι *ᵥ fun i => ρ (ι' (y i))) i = _
    simp only [r1]
    rfl
  have p4 : ∀ r w, Ψ (r • w) = ρ r • Ψ w := fun r w => by
    change (A.map ι *ᵥ fun i => ρ (r * w i)) = ρ r • (A.map ι *ᵥ fun i => ρ (w i))
    rw [← Matrix.mulVec_smul]
    congr 1
    funext i; simp
  have p5 : ∀ r z, Ψ' (r • z) = ρ.symm r • Ψ' z := fun r z => by
    rw [← p1 (ρ.symm r • Ψ' z), p4, p2, ρ.apply_symm_apply]
  have hX : I.fmat xf * I.fmat xf⁻¹ = 1 := Units.mul_inv _
  have hXi : I.fmat xf⁻¹ * I.fmat xf = 1 := Units.inv_mul _
  let Φ := (Matrix.mulVecLin (I.fmat xf⁻¹)).toAddMonoidHom.comp Ψ
  have hΦ : ∀ w, Φ w = I.fmat xf⁻¹ *ᵥ Ψ w := fun w => rfl
  have hb : Function.Bijective Φ := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun z => Ψ' (I.fmat xf *ᵥ z), fun w => ?_, fun z => ?_⟩
    · simp only [hΦ]
      rw [Matrix.mulVec_mulVec, hX, Matrix.one_mulVec, p1]
    · simp only [hΦ]
      rw [p2, Matrix.mulVec_mulVec, hXi, Matrix.one_mulVec]
  have hmem : ∀ w, w ∈ I'.Lf ↔ Φ w ∈ I.Lf := by
    intro w
    rw [hΦ, hR]
    constructor
    · refine mem_of_mem_span _ _ Ψ ρ (fun s hs => (r2 s).1 hs) p4 ?_ w
      rintro _ ⟨y, rfl⟩
      exact Submodule.subset_span ⟨_, (hL y).1 y.2, (p3 y).symm⟩
    · intro h
      rw [← p1 w]
      refine mem_of_mem_span _ _ Ψ' ρ.symm (fun s hs => (r2 _).2 (by rwa [ρ.apply_symm_apply])) p5 ?_ _ h
      rintro _ ⟨y, hy, rfl⟩
      have e1 : (A *ᵥ fun i => e (e.symm ((A' *ᵥ y) i))) = y := by
        simp only [e.apply_symm_apply]
        rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      have e2 := p3 fun i => e.symm ((A' *ᵥ y) i)
      rw [e1] at e2
      beta_reduce
      rw [← e2, p1]
      exact Submodule.subset_span ⟨⟨_, (hL _).2 (by rwa [e1])⟩, rfl⟩
  have key := fun g : I'.Gf => stab_and_cong I.Lf I'.Lf Φ hb hmem (I'.fmat g)
    (I.fmat xf⁻¹ * I.fmat (T₁ g) * I.fmat xf) (fun w => by
      rw [hΦ, hΦ, Matrix.mulVec_mulVec, Matrix.mul_assoc, hX, Matrix.mul_one, ← Matrix.mulVec_mulVec, hT₁]
      congr 1
      change _ *ᵥ (A.map ι *ᵥ fun i => ρ (w i)) = A.map ι *ᵥ fun i => ρ ((I'.fmat g *ᵥ w) i)
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, k2, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      congr 1
      funext i
      exact (RingHom.map_mulVec ρ.toRingHom _ _ i).symm)
  have hK : ∀ g, g ∈ I'.Kset ↔ xf⁻¹ * T₁ g * xf ∈ I.Kset := fun g => (key g).1
  have hE := GlobalTheory.StabUnfold.isClosedEmbedding_of_conj_Kg I I' T₁.toMonoidHom xf
    fun N g => and_congr (hK g) ((key g).2 N)
  have c2 : Continuous T₁.symm := hE.isInducing.continuous_iff.2 (by
    have : (T₁.toMonoidHom : I'.Gf → I.Gf) ∘ T₁.symm = id := funext T₁.apply_symm_apply
    rw [this]
    exact continuous_id)
  refine ⟨{ T₁ with continuous_toFun := hE.continuous, continuous_invFun := c2 }, hK, fun g γ => ?_⟩
  change _ ↔ I.fmat (T₁ g) = _
  rw [hT₁, Matrix.map_mul, Matrix.map_mul, ← k3]
  exact (conjMat ρ (A.map ι) (A'.map ι) k1 k2).injective.eq_iff.symm
end Finite
end GlobalTheory.GaugeTransport
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
namespace GlobalTheory.GaugeTransport
theorem gaugeVol_transport : ∀ (I I' : AutInst) (e : I'.E ≃+* I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E) (xf : I.Gf), (∀ y, e (star y) = star (e y)) → I'.n = I.n → Aᴴ * I.J * A = I'.J.map e → (∀ y : Fin I'.n → I'.E, y ∈ I'.L ↔ A *ᵥ (fun i => e (y i)) ∈ lamX I (1, xf)) → ∀ (c : InfinitePlace I.F → ℝ) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (c' : InfinitePlace I'.F → ℝ) (μf' : Measure I'.Gf) [SigmaFinite μf'] [μf'.IsHaarMeasure], IsGaugeAll I c → IsGaugeAll I' c' → gaugeVol I c μf = gaugeVol I' c' μf' := by
  intro I I' e A xf he hn hA hL c μf _ _ c' μf' _ _ hc hc'
  obtain ⟨A', h1, h2⟩ := exists_inv hn hA (by
    have := (IsUnit.mk0 _ I'.J_det).map (e : I'.E →+* I.E)
    rw [RingHom.map_det] at this
    exact this.ne_zero)
  obtain ⟨Tf, hK, hf⟩ := exists_fin_equiv I I' e A A' xf he h1 h2 hA hL
  choose Tv hv hm using exists_place_equiv I I' e A A' hn h1 h2 hA
  obtain ⟨Tq, hq⟩ := exists_unitary_equiv e (starRingEnd I'.E) (starRingEnd I.E) he I'.J I.J A A' h1 h2 hA
  obtain ⟨Φ, hΦ, hΦm⟩ := map_pi_smul (fun v => Formalism.REAL.muG (I.ε v)) (fun v => Formalism.REAL.muG (I'.ε v))
    (fun v => (c v).toNNReal) (fun v => (c' v).toNNReal) (placeEquiv I I' e)
    (fun v => (Tv v).toHomeomorph.toMeasurableEquiv) (fun v => hm v _ _ (hc v) (hc' _))
  obtain ⟨-, hlc, hsc, hcK, hoK, -⟩ := GlobalTheory.CongTop.adelic_topology I
  let Ψ : I'.Gf ≃ᵐ I.Gf := Tf.toHomeomorph.toMeasurableEquiv
  have hΨ : ∀ g, Ψ g = Tf g := fun _ => rfl
  haveI : (μf'.map Ψ).IsHaarMeasure := Tf.isHaarMeasure_map μf'
  have ha := Measure.isMulLeftInvariant_eq_smul (μf'.map Ψ) μf
  have ha0 := Measure.haarScalarFactor_pos_of_isHaarMeasure (μf'.map Ψ) μf
  generalize Measure.haarScalarFactor (μf'.map Ψ) μf = a at ha ha0
  have hKm : μf' I'.Kset = a * μf I.Kset := by
    have e1 : I'.Kset = Ψ ⁻¹' ((fun x => xf⁻¹ * x) ⁻¹' ((fun x => x * xf) ⁻¹' I.Kset)) := Set.ext hK
    rw [e1, ← Ψ.map_apply, measure_preimage_mul, ha, Measure.coe_nnreal_smul_apply,
      ← Measure.map_apply (measurable_mul_const xf) hoK.measurableSet,
      (GlobalTheory.AdelicUnimod.adelic_unimodular I μf).2.2.2.1 xf]
  let T : I'.GA ≃ᵐ I.GA := Φ.prodCongr Ψ
  have hT : ∀ x, T x = (Φ x.1, Tf x.2) := fun _ => rfl
  have hmul : ∀ x y, T (x * y) = T x * T y := by
    intro x y
    refine Prod.ext (funext fun v => ?_) (map_mul Tf _ _)
    change Φ (x.1 * y.1) v = Φ x.1 v * Φ y.1 v
    rw [hΦ, hΦ, hΦ]
    exact map_mul (Tv v) _ _
  have hΓ : ∀ x, x ∈ I'.GFset ↔ T x ∈ I.GFset := by
    intro x
    have key : ∀ γ : Formalism.UG.UJ (starRingEnd I'.E) I'.J,
        ((∀ v, uMat (x.1 v) = (I'.P v)⁻¹ * γ.1.1.map (I'.φ v) * I'.P v) ∧
          I'.fmat x.2 = γ.1.1.map (Formalism.UG.inclE (F := I'.F) (Af I'.F))) ↔
        ((∀ v, uMat ((T x).1 v) = (I.P v)⁻¹ * (Tq γ).1.1.map (I.φ v) * I.P v) ∧
          I.fmat (T x).2 = (Tq γ).1.1.map (Formalism.UG.inclE (F := I.F) (Af I.F))) := by
      intro γ
      rw [hq, (placeEquiv I I' e).surjective.forall]
      refine and_congr (forall_congr' fun v => ?_) (hf _ _)
      rw [hv, show (T x).1 v = Tv v (x.1 (placeEquiv I I' e v)) from hΦ x.1 v]
    constructor
    · rintro ⟨γ, hγ, h⟩
      exact ⟨_, (Tq ⟨γ, hγ⟩).2, (key ⟨γ, hγ⟩).1 h⟩
    · rintro ⟨γ, hγ, h⟩
      refine ⟨_, (Tq.symm ⟨γ, hγ⟩).2, (key _).2 ?_⟩
      rw [Tq.apply_symm_apply]
      exact h
  have hC : ∀ (I : AutInst) (c : InfinitePlace I.F → ℝ), IsGaugeAll I c →
      ENNReal.ofReal (∏ v, c v) = ((∏ v, (c v).toNNReal : ℝ≥0) : ENNReal) ∧
        ((∏ v, (c v).toNNReal : ℝ≥0) : ENNReal) ≠ 0 := by
    intro I c hc
    have e1 : ENNReal.ofReal (∏ v, c v) = ((∏ v, (c v).toNNReal : ℝ≥0) : ENNReal) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun v _ => (pos_of_isGauge (hc v)).le, ENNReal.coe_finset_prod]
      rfl
    exact ⟨e1, e1 ▸ (ENNReal.ofReal_pos.2 (Finset.prod_pos fun v _ => pos_of_isGauge (hc v))).ne'⟩
  obtain ⟨e1, n1⟩ := hC I c hc
  obtain ⟨e2, n2⟩ := hC I' c' hc'
  have a0 : (a : ENNReal) ≠ 0 := ENNReal.coe_ne_zero.2 ha0.ne'
  unfold gaugeVol
  rw [e1, e2]
  generalize ∏ v, (c v).toNNReal = C at hΦm n1 ⊢
  generalize ∏ v, (c' v).toNNReal = C' at hΦm n2 ⊢
  have hμ : ((C' : ENNReal) • I'.muA μf').map T = ((a : ENNReal) * C) • I.muA μf := by
    unfold AutInst.muA
    rw [← Measure.prod_smul_left]
    refine (Measure.map_prod_map _ _ Φ.measurable Ψ.measurable).symm.trans ?_
    have : Measure.map Φ ((C' : ENNReal) • Measure.pi fun v => Formalism.REAL.muG (I'.ε v)) =
      (C : ENNReal) • Measure.pi fun v => Formalism.REAL.muG (I.ε v) := hΦm
    rw [this, ha, Measure.prod_smul_left, Measure.prod_smul_right, mul_comm, mul_smul]
    rfl
  rw [← covol_smul _ _ _ _ n2 ENNReal.coe_ne_top, ← covol_map T hmul I.GFset I'.GFset hΓ, hμ,
    covol_smul _ _ _ _ (mul_ne_zero a0 n1) (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top), hKm,
    mul_assoc, ENNReal.mul_div_mul_left _ _ a0 ENNReal.coe_ne_top]
end GlobalTheory.GaugeTransport
end
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.gaugeVolume_eq_of_semilinear_isometry_genus : ∀ (I I' : AutInst) (e : I'.E ≃+* I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E) (xf : I.Gf), (∀ y, e (star y) = star (e y)) → I'.n = I.n → Aᴴ * I.J * A = I'.J.map e → (∀ y : Fin I'.n → I'.E, y ∈ I'.L ↔ A *ᵥ (fun i => e (y i)) ∈ lamX I (1, xf)) → ∀ (c : InfinitePlace I.F → ℝ) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] (c' : InfinitePlace I'.F → ℝ) (μf' : Measure I'.Gf) [SigmaFinite μf'] [μf'.IsHaarMeasure], IsGaugeAll I c → IsGaugeAll I' c' → gaugeVol I c μf = gaugeVol I' c' μf' := by
  first | exact @GlobalTheory.GaugeTransport.gaugeVol_transport | exact GlobalTheory.GaugeTransport.gaugeVol_transport | (intros; apply GlobalTheory.GaugeTransport.gaugeVol_transport <;> assumption)
end
section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.PerpReduce
theorem exists_sib : ∀ (I I' : AutInst) (e : I'.E ≃+* I.E) (s : Bool) (x : Fin I.n → I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E) (xf : I.Gf), IsPerpInst I I' e s x A xf → ∃ (D : Sib I) (B : Matrix (Fin I.n) (Fin D.n) I.E), IsPerp D s x B xf ∧ ∀ (c : InfinitePlace I.F → ℝ) (μ : Measure D.inst.Gf) [SigmaFinite μ] [μ.IsHaarMeasure] (c' : InfinitePlace I'.F → ℝ) (μ' : Measure I'.Gf) [SigmaFinite μ'] [μ'.IsHaarMeasure], IsGaugeAll D.inst c → IsGaugeAll I' c' → gaugeVol D.inst c μ = gaugeVol I' c' μ' := by
  intro I I' e s x A xf ⟨he, hn, hx, hxA, hA, hxL, hL⟩
  refine ⟨sibOf I I' e he, A, ⟨hn, hx, hxA, hA, hxL, fun y => ?_⟩, ?_⟩
  · obtain ⟨y, rfl⟩ := exists_vec (n := I'.n) e y
    exact (mem_latMap e I'.L y).trans (hL y)
  · intro c μ _ _ c' μ' _ _ hc hc'
    refine GlobalTheory.T.gaugeVolume_eq_of_semilinear_isometry_genus (sibOf I I' e he).inst I' e (1 : Matrix (Fin I'.n) (Fin I'.n) I.E) 1 he rfl ?_
      (fun y => ?_) c μ c' μ' hc hc'
    · show (1 : Matrix (Fin I'.n) (Fin I'.n) I.E)ᴴ * I'.J.map e * (1 : Matrix (Fin I'.n) (Fin I'.n) I.E) =
        I'.J.map e
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    · rw [GlobalTheory.GaussMean.Test.lamX_one]
      show _ ↔ (1 : Matrix (Fin I'.n) (Fin I'.n) I.E) *ᵥ (fun i => e (y i)) ∈ latMap e I'.L
      rw [Matrix.one_mulVec, mem_latMap]
end GlobalTheory.PerpReduce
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (I I' : AutInst) (e : I'.E ≃+* I.E) (s : Bool) (x : Fin I.n → I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E) (xf : I.Gf), IsPerpInst I I' e s x A xf → ∃ (D : Sib I) (B : Matrix (Fin I.n) (Fin D.n) I.E), IsPerp D s x B xf ∧ ∀ (c : InfinitePlace I.F → ℝ) (μ : Measure D.inst.Gf) [SigmaFinite μ] [μ.IsHaarMeasure] (c' : InfinitePlace I'.F → ℝ) (μ' : Measure I'.Gf) [SigmaFinite μ'] [μ'.IsHaarMeasure], IsGaugeAll D.inst c → IsGaugeAll I' c' → gaugeVol D.inst c μ = gaugeVol I' c' μ' := by
  first | exact @GlobalTheory.PerpReduce.exists_sib | exact GlobalTheory.PerpReduce.exists_sib | (intros; apply GlobalTheory.PerpReduce.exists_sib <;> assumption)
