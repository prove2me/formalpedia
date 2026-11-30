-- Prove2me | solution 1 for FirstPrice.affine_procurement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:11.363491+00:00
-- url     : https://prove2.me/submissions/085dbac4-66da-4ea7-8cec-4b9b5f03ec7f

import Mathlib
import Definitions.hex_4e.hex_5c.Def_FirstPrice_ValueAuction
import Definitions.hex_fc.hex_70.Def_ProcurementPoA_DeterministicCap_Supplement_StandardAuction

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace APAux
open ProcurementPoA.DeterministicCap

noncomputable def fE (U A : ℝ) (hA : 0 < A) : ℝ ≃ᵐ ℝ where
  toFun v := U - A * v
  invFun c := (U - c) / A
  left_inv v := by simp only; field_simp; ring
  right_inv c := by simp only; field_simp; ring
  measurable_toFun := by show Measurable (fun v : ℝ => U - A * v); fun_prop
  measurable_invFun := by show Measurable (fun c : ℝ => (U - c) / A); fun_prop

lemma fE_apply (U A : ℝ) (hA : 0 < A) (v : ℝ) : fE U A hA v = U - A * v := rfl
lemma fE_symm_apply (U A : ℝ) (hA : 0 < A) (c : ℝ) : (fE U A hA).symm c = (U - c) / A := rfl

noncomputable def pTypes {n : ℕ} (U A : ℝ) (hA : 0 < A) (D : IndependentTypes n) :
    IndependentTypes n where
  types i := (fE U A hA).symm ⁻¹' D.types i
  measurable_types i := (fE U A hA).symm.measurable (D.measurable_types i)
  law i := (D.law i).map (fE U A hA)
  probability i := Measure.isProbabilityMeasure_map (fE U A hA).measurable.aemeasurable
  concentrated i := by
    rw [MeasurableEquiv.map_apply]
    have : (fE U A hA) ⁻¹' ((fE U A hA).symm ⁻¹' D.types i)ᶜ = (D.types i)ᶜ := by
      ext x; simp
    rw [this]; exact D.concentrated i

noncomputable def pProf {n : ℕ} (U A : ℝ) (hA : 0 < A) (σ : MixedProfile n) : MixedProfile n where
  bid i := Kernel.map (Kernel.comap (σ.bid i) (fE U A hA).symm (fE U A hA).symm.measurable)
    (fE U A hA)
  markov i := Kernel.IsMarkovKernel.map _ (fE U A hA).measurable

noncomputable def hmap {n : ℕ} (U A : ℝ) (hA : 0 < A) (p : Suppliers n → ℝ) : Suppliers n → ℝ :=
  fun j => -((fE U A hA).symm (p j))

lemma hmap_meas {n : ℕ} (U A : ℝ) (hA : 0 < A) : Measurable (hmap (n := n) U A hA) := by
  unfold hmap; rw [measurable_pi_iff]; intro j
  exact ((fE U A hA).symm.measurable.comp (measurable_pi_apply j)).neg

noncomputable def pTie {n : ℕ} (U A : ℝ) (hA : 0 < A) (τ : TieRule n) : TieRule n where
  select := Kernel.comap τ.select (hmap U A hA) (hmap_meas U A hA)
  markov := by infer_instance
  lowest_only p := by
    have h := τ.lowest_only (hmap U A hA p)
    rw [Kernel.comap_apply]
    filter_upwards [h] with i hi j
    have := hi j
    simp only [hmap, fE_symm_apply, neg_le_neg_iff] at this
    rw [div_le_div_iff_of_pos_right hA] at this
    linarith

lemma pProf_apply {n : ℕ} (U A : ℝ) (hA : 0 < A) (σ : MixedProfile n) (i : Suppliers n) (c : ℝ) :
    (pProf U A hA σ).bid i c = (σ.bid i ((fE U A hA).symm c)).map (fE U A hA) := by
  simp [pProf, Kernel.map_apply _ (fE U A hA).measurable, Kernel.comap_apply]

/-- bind/map compatibility -/
lemma bind_map_eq (U A : ℝ) (hA : 0 < A) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    (Kernel.map (Kernel.comap κ (fE U A hA).symm (fE U A hA).symm.measurable) (fE U A hA))
      ∘ₘ (μ.map (fE U A hA)) = (κ ∘ₘ μ).map (fE U A hA) := by
  set e := fE U A hA
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), MeasurableEquiv.map_apply,
    Measure.bind_apply (e.measurable hs) (Kernel.aemeasurable _), lintegral_map_equiv]
  congr 1; funext v
  rw [Kernel.map_apply' _ e.measurable _ hs, Kernel.comap_apply]
  simp

lemma compProd_map_eq (U A : ℝ) (hA : 0 < A) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    (μ.map (fE U A hA)) ⊗ₘ
      (Kernel.map (Kernel.comap κ (fE U A hA).symm (fE U A hA).symm.measurable) (fE U A hA))
      = (μ ⊗ₘ κ).map ((fE U A hA).prodCongr (fE U A hA)) := by
  set e := fE U A hA
  have : IsMarkovKernel (Kernel.map (Kernel.comap κ e.symm e.symm.measurable) e) :=
    Kernel.IsMarkovKernel.map _ e.measurable
  ext s hs
  rw [Measure.compProd_apply hs, MeasurableEquiv.map_apply, Measure.compProd_apply
    ((e.prodCongr e).measurable hs), lintegral_map_equiv]
  congr 1; funext v
  rw [Kernel.map_apply' _ e.measurable _ (measurable_prodMk_left hs), Kernel.comap_apply]
  simp only [MeasurableEquiv.symm_apply_apply]
  congr 1

lemma marg_eq {n : ℕ} (U A : ℝ) (hA : 0 < A) (D : IndependentTypes n) (σ : MixedProfile n)
    (i : Suppliers n) :
    marginalBidLaw (pTypes U A hA D) (pProf U A hA σ) i = (marginalBidLaw D σ i).map (fE U A hA) := by
  unfold marginalBidLaw
  exact bind_map_eq U A hA (D.law i) (σ.bid i)

lemma pi_map_equiv {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Suppliers n → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (e : X ≃ᵐ X) :
    Measure.pi (fun i => (μ i).map e) = (Measure.pi μ).map (MeasurableEquiv.piCongrRight fun _ => e) := by
  have : ∀ i, SigmaFinite ((μ i).map e) := fun i => by
    have := Measure.isProbabilityMeasure_map (μ := μ i) e.measurable.aemeasurable; infer_instance
  rw [← Measure.pi_map_pi (fun i => e.measurable.aemeasurable)]
  rfl

lemma interimWin_eq {n : ℕ} (U A : ℝ) (hA : 0 < A) (D : IndependentTypes n) (τ : TieRule n)
    (σ : MixedProfile n) (i : Suppliers n) (p : ℝ) :
    interimWin (pTypes U A hA D) (pTie U A hA τ) (pProf U A hA σ) i p =
      FirstPrice.win D τ σ i ((fE U A hA).symm p) := by
  unfold interimWin FirstPrice.win
  have hm : marginalBidLaw (pTypes U A hA D) (pProf U A hA σ) =
      fun j => (marginalBidLaw D σ j).map (fE U A hA) := funext (marg_eq U A hA D σ)
  rw [hm]
  rw [pi_map_equiv, lintegral_map_equiv]
  congr 1; funext ys
  show τ.select (hmap U A hA _) {i} = _
  congr 2; funext j
  by_cases hj : j = i
  · subst hj; simp [hmap]
  · simp [hmap, Function.update_of_ne hj, MeasurableEquiv.piCongrRight]

lemma play_eq {n : ℕ} (U A : ℝ) (hA : 0 < A) (D : IndependentTypes n) (σ : MixedProfile n) :
    playLaw (pTypes U A hA D) (pProf U A hA σ) =
      (playLaw D σ).map (MeasurableEquiv.piCongrRight fun _ => (fE U A hA).prodCongr (fE U A hA)) := by
  unfold playLaw
  have : ∀ i, (pTypes U A hA D).law i ⊗ₘ (pProf U A hA σ).bid i =
      (D.law i ⊗ₘ σ.bid i).map ((fE U A hA).prodCongr (fE U A hA)) := fun i =>
    compProd_map_eq U A hA (D.law i) (σ.bid i)
  simp_rw [this]
  exact pi_map_equiv _ _

lemma type_eq {n : ℕ} (U A : ℝ) (hA : 0 < A) (D : IndependentTypes n) :
    typeLaw (pTypes U A hA D) = (typeLaw D).map (MeasurableEquiv.piCongrRight fun _ => fE U A hA) := by
  unfold typeLaw
  exact pi_map_equiv _ _

lemma util_eq {n : ℕ} (U A : ℝ) (hA : 0 < A) (D : IndependentTypes n) (τ : TieRule n)
    (σ : MixedProfile n) (i : Suppliers n) (c a : ℝ) :
    Supplement.standardUtility (pTypes U A hA D) (pTie U A hA τ) (pProf U A hA σ) i c a =
      A * FirstPrice.utility D τ σ i ((fE U A hA).symm c) ((fE U A hA).symm a) := by
  unfold Supplement.standardUtility FirstPrice.utility
  rw [interimWin_eq, fE_symm_apply, fE_symm_apply]
  have : a - c = A * ((U - c) / A - (U - a) / A) := by field_simp; ring
  rw [this, mul_assoc]

lemma bne {n : ℕ} (U A : ℝ) (hA : 0 < A) (hAU : A ≤ U) (D : IndependentTypes n) (τ : TieRule n)
    (σ : MixedProfile n) (hval : ∀ i, D.types i ⊆ Set.Icc 0 1) (heq : FirstPrice.IsBNE D τ σ) :
    Supplement.IsBidSetBNE (pTypes U A hA D) (pTie U A hA τ) (pProf U A hA σ)
      (Set.Icc (U - A) U) := by
  set e := fE U A hA with he
  have key : ∀ i, ∀ c ∈ (pTypes U A hA D).types i, ∀ᵐ b ∂((pProf U A hA σ).bid i c),
      ∃ y, b = e y ∧ 0 ≤ y ∧ y ≤ e.symm c ∧ e.symm c ≤ 1 ∧
        ∀ a, 0 ≤ a → FirstPrice.utility D τ σ i (e.symm c) a ≤
          FirstPrice.utility D τ σ i (e.symm c) y := by
    intro i c hc
    rw [pProf_apply, e.measurableEmbedding.ae_map_iff]
    have hc' : e.symm c ∈ D.types i := hc
    filter_upwards [heq i (e.symm c) hc'] with y ⟨h0, hyv, hbr⟩
    exact ⟨y, rfl, h0, hyv, (hval i hc').2, hbr⟩
  have hce : ∀ c, c = U - A * e.symm c := fun c => by
    rw [fE_symm_apply]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · intro i c hc
    filter_upwards [key i c hc] with b ⟨y, hb, h0, hyv, h1, _⟩
    subst hb
    rw [he, fE_apply]
    have := hce c
    nlinarith
  · intro i c hc
    filter_upwards [key i c hc] with b ⟨y, hb, h0, hyv, h1, _⟩
    subst hb
    rw [he, fE_apply]
    constructor <;> nlinarith
  · intro i c hc
    filter_upwards [key i c hc] with b ⟨y, hb, h0, hyv, h1, hbr⟩ a ha
    subst hb
    rw [util_eq, util_eq]
    have hy : e.symm (e y) = y := e.symm_apply_apply y
    rw [hy]
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply hbr
    rw [fE_symm_apply]
    exact div_nonneg (by linarith [ha.2]) hA.le

lemma sum_ofReal_mul {ι : Type*} [Fintype ι] (r : ι → ℝ) (s : ι → ENNReal) (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ i, s i ≠ ⊤) : ∑ i, ENNReal.ofReal (r i) * s i = ENNReal.ofReal (∑ i, r i * (s i).toReal) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hr i) ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (hr i), ENNReal.ofReal_toReal (hs i)]

lemma sel_sum {n : ℕ} (τ : TieRule n) (b : Suppliers n → ℝ) : ∑ i, (τ.select b {i}).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), sum_measure_singleton]
  simp

lemma low_eq {n : ℕ} (U A : ℝ) (hA : 0 < A) (v : Suppliers n → ℝ) :
    lowest (fun i => U - A * v i) = U - A * FirstPrice.highest v := by
  unfold lowest FirstPrice.highest
  apply le_antisymm
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    rw [hi]; exact Finset.inf'_le _ (Finset.mem_univ i)
  · apply Finset.le_inf'; intro i _
    have := Finset.le_sup' v (Finset.mem_univ i)
    nlinarith

lemma ae_types {n : ℕ} (D : IndependentTypes n) : ∀ᵐ v ∂(typeLaw D), ∀ i, v i ∈ D.types i := by
  rw [ae_all_iff]; intro i
  exact (Measure.quasiMeasurePreserving_eval _ i).ae ((mem_ae_iff).2 (D.concentrated i))

lemma ae_play {n : ℕ} (D : IndependentTypes n) (σ : MixedProfile n) :
    ∀ᵐ x ∂(playLaw D σ), ∀ i, (x i).1 ∈ D.types i := by
  rw [ae_all_iff]; intro i
  unfold playLaw
  have hmp : MeasurePreserving Prod.fst (D.law i ⊗ₘ σ.bid i) (D.law i) :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  exact (Measure.quasiMeasurePreserving_eval (fun i => D.law i ⊗ₘ σ.bid i) i).ae
    (p := fun z : ℝ × ℝ => z.1 ∈ D.types i)
    (hmp.quasiMeasurePreserving.ae (p := fun v => v ∈ D.types i) ((mem_ae_iff).2 (D.concentrated i)))

lemma gen_toReal {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (W : α → ℝ) (hW : Measurable W) (hb : ∀ᵐ x ∂P, 0 ≤ W x ∧ W x ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (W x) ∂P).toReal = ∫ x, W x ∂P ∧ 0 ≤ ∫ x, W x ∂P ∧ ∫ x, W x ∂P ≤ 1 := by
  have hint : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable 1
    (by filter_upwards [hb] with x hx; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])
  have hnn : 0 ≤ᵐ[P] W := by filter_upwards [hb] with x hx; exact hx.1
  refine ⟨?_, integral_nonneg_of_ae hnn, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  · have : ∫ x, W x ∂P ≤ ∫ _x, (1 : ℝ) ∂P := integral_mono_ae hint (integrable_const 1)
      (by filter_upwards [hb] with x hx; exact hx.2)
    simpa using this

lemma gen_affine {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    (W : α → ℝ) (hW : Measurable W) (hb : ∀ᵐ x ∂P, 0 ≤ W x ∧ W x ≤ 1) (U A : ℝ) (hA : 0 ≤ A)
    (hAU : A ≤ U) :
    ∫⁻ x, ENNReal.ofReal (U - A * W x) ∂P = ENNReal.ofReal (U - A * ∫ x, W x ∂P) := by
  have hint : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable 1
    (by filter_upwards [hb] with x hx; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])
  have hint2 : Integrable (fun x => U - A * W x) P := (integrable_const U).sub (hint.const_mul A)
  have hnn : 0 ≤ᵐ[P] (fun x => U - A * W x) := by
    filter_upwards [hb] with x hx; show (0:ℝ) ≤ U - A * W x; nlinarith [hx.1, hx.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 hnn, integral_sub (integrable_const U)
    (hint.const_mul A), integral_const, integral_const_mul]
  simp

instance playProb {n : ℕ} (D : IndependentTypes n) (σ : MixedProfile n) :
    IsProbabilityMeasure (playLaw D σ) := by unfold playLaw; infer_instance

instance typeProb {n : ℕ} (D : IndependentTypes n) : IsProbabilityMeasure (typeLaw D) := by
  unfold typeLaw; infer_instance

noncomputable def Wf {n : ℕ} (τ : TieRule n) (x : Suppliers n → ℝ × ℝ) : ℝ :=
  ∑ i, (x i).1 * (τ.select (fun j => -(x j).2) {i}).toReal

lemma Wf_meas {n : ℕ} (τ : TieRule n) : Measurable (Wf τ) := by
  unfold Wf
  refine Finset.measurable_sum _ fun i _ => ?_
  refine (measurable_pi_apply i).fst.mul ?_
  refine ((Kernel.measurable_coe _ (measurableSet_singleton i)).comp ?_).ennreal_toReal
  exact measurable_pi_lambda _ fun j => (measurable_pi_apply j).snd.neg

lemma Wf_bd {n : ℕ} (τ : TieRule n) (x : Suppliers n → ℝ × ℝ) (hx : ∀ i, (x i).1 ∈ Set.Icc 0 1) :
    0 ≤ Wf τ x ∧ Wf τ x ≤ 1 := by
  unfold Wf
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i).1 ENNReal.toReal_nonneg
  · calc ∑ i, (x i).1 * (τ.select (fun j => -(x j).2) {i}).toReal
        ≤ ∑ i, (τ.select (fun j => -(x j).2) {i}).toReal :=
          Finset.sum_le_sum fun i _ => by
            have := (hx i).2; have := ENNReal.toReal_nonneg (a := τ.select (fun j => -(x j).2) {i})
            nlinarith
      _ = 1 := sel_sum τ _

lemma ae_play01 {n : ℕ} (D : IndependentTypes n) (σ : MixedProfile n)
    (hval : ∀ i, D.types i ⊆ Set.Icc 0 1) :
    ∀ᵐ x ∂(playLaw D σ), ∀ i, (x i).1 ∈ Set.Icc 0 1 := by
  filter_upwards [ae_play D σ] with x hx i using hval i (hx i)

lemma sc_eq {n : ℕ} (U A : ℝ) (hA : 0 < A) (hAU : A ≤ U) (D : IndependentTypes n) (τ : TieRule n)
    (σ : MixedProfile n) (hval : ∀ i, D.types i ⊆ Set.Icc 0 1) :
    Supplement.standardSocialCost (pTypes U A hA D) (pTie U A hA τ) (pProf U A hA σ) =
      ∫⁻ x, ENNReal.ofReal (U - A * Wf τ x) ∂(playLaw D σ) := by
  unfold Supplement.standardSocialCost
  rw [play_eq, lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [ae_play01 D σ hval] with x hx
  have hh : hmap U A hA (fun j => (fE U A hA) (x j).2) = fun j => -(x j).2 := by
    funext j; simp [hmap]
  show ∑ i, ENNReal.ofReal ((fE U A hA) (x i).1) *
      τ.select (hmap U A hA (fun j => (fE U A hA) (x j).2)) {i} = _
  rw [hh, sum_ofReal_mul _ _ (fun i => by rw [fE_apply]; nlinarith [(hx i).1, (hx i).2])
    (fun i => measure_ne_top _ _)]
  congr 1
  simp only [fE_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sel_sum, Wf, mul_assoc]
  ring

lemma wel_eq {n : ℕ} (D : IndependentTypes n) (τ : TieRule n)
    (σ : MixedProfile n) (hval : ∀ i, D.types i ⊆ Set.Icc 0 1) :
    FirstPrice.welfare D τ σ = ∫⁻ x, ENNReal.ofReal (Wf τ x) ∂(playLaw D σ) := by
  unfold FirstPrice.welfare
  apply lintegral_congr_ae
  filter_upwards [ae_play01 D σ hval] with x hx
  exact sum_ofReal_mul _ _ (fun i => (hx i).1) (fun i => measure_ne_top _ _)

lemma highest_meas {n : ℕ} : Measurable (FirstPrice.highest (n := n)) := by
  have := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty
    (f := fun i (v : Suppliers n → ℝ) => v i) (fun i _ => measurable_pi_apply i)
  convert this using 1; funext v; simp [FirstPrice.highest, Finset.sup'_apply]

lemma opt_eq {n : ℕ} (U A : ℝ) (hA : 0 < A) (D : IndependentTypes n) :
    optimalSocialCost (pTypes U A hA D) =
      ∫⁻ v, ENNReal.ofReal (U - A * FirstPrice.highest v) ∂(typeLaw D) := by
  unfold optimalSocialCost
  rw [type_eq, lintegral_map_equiv]
  congr 1; funext v
  exact congrArg ENNReal.ofReal (low_eq U A hA v)

lemma high_bd {n : ℕ} (v : Suppliers n → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 1) :
    0 ≤ FirstPrice.highest v ∧ FirstPrice.highest v ≤ 1 := by
  unfold FirstPrice.highest
  constructor
  · exact le_trans (hv 0).1 (Finset.le_sup' v (Finset.mem_univ 0))
  · exact Finset.sup'_le _ _ fun i _ => (hv i).2

end APAux

open ProcurementPoA.DeterministicCap in
theorem solution (L U : ℝ) (hL : 0 < L) (hLU : L < U) {n : ℕ}
    (D : ProcurementPoA.DeterministicCap.IndependentTypes n)
    (τ : ProcurementPoA.DeterministicCap.TieRule n)
    (σ : ProcurementPoA.DeterministicCap.MixedProfile n)
    (hval : ∀ i, D.types i ⊆ Set.Icc 0 1) (heq : FirstPrice.IsBNE D τ σ) :
    ∃ (Dp : ProcurementPoA.DeterministicCap.IndependentTypes n)
      (τp : ProcurementPoA.DeterministicCap.TieRule n)
      (σp : ProcurementPoA.DeterministicCap.MixedProfile n),
      ProcurementPoA.DeterministicCap.InCostInterval Dp L U ∧
      ProcurementPoA.DeterministicCap.Supplement.IsBidSetBNE Dp τp σp (Set.Icc L U) ∧
      ProcurementPoA.DeterministicCap.Supplement.standardSocialCost Dp τp σp ≠ ⊤ ∧
      ProcurementPoA.DeterministicCap.optimalSocialCost Dp ≠ ⊤ ∧
      0 < (ProcurementPoA.DeterministicCap.optimalSocialCost Dp).toReal ∧
      (ProcurementPoA.DeterministicCap.Supplement.standardSocialCost Dp τp σp).toReal =
        U - (U - L) * (FirstPrice.welfare D τ σ).toReal ∧
      (ProcurementPoA.DeterministicCap.optimalSocialCost Dp).toReal =
        U - (U - L) * (FirstPrice.optimalWelfare D).toReal := by
  have hA : 0 < U - L := by linarith
  have hAU : U - L ≤ U := by linarith
  set A := U - L with hAdef
  -- welfare facts
  have hWb : ∀ᵐ x ∂(playLaw D σ), 0 ≤ APAux.Wf τ x ∧ APAux.Wf τ x ≤ 1 := by
    filter_upwards [APAux.ae_play01 D σ hval] with x hx using APAux.Wf_bd τ x hx
  obtain ⟨hW1, hW2, hW3⟩ := APAux.gen_toReal (playLaw D σ) (APAux.Wf τ) (APAux.Wf_meas τ) hWb
  have hHb : ∀ᵐ v ∂(typeLaw D), 0 ≤ FirstPrice.highest v ∧ FirstPrice.highest v ≤ 1 := by
    filter_upwards [APAux.ae_types D] with v hv using APAux.high_bd v (fun i => hval i (hv i))
  obtain ⟨hH1, hH2, hH3⟩ := APAux.gen_toReal (typeLaw D) FirstPrice.highest APAux.highest_meas hHb
  have hSC := APAux.sc_eq U A hA hAU D τ σ hval
  rw [APAux.gen_affine _ _ (APAux.Wf_meas τ) hWb U A hA.le hAU] at hSC
  have hOPT := APAux.opt_eq U A hA D
  rw [APAux.gen_affine _ _ APAux.highest_meas hHb U A hA.le hAU] at hOPT
  refine ⟨APAux.pTypes U A hA D, APAux.pTie U A hA τ, APAux.pProf U A hA σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c hc
    have hc' : (APAux.fE U A hA).symm c ∈ D.types i := hc
    have h01 := hval i hc'
    rw [APAux.fE_symm_apply] at h01
    obtain ⟨h0, h1⟩ := h01
    rw [le_div_iff₀ hA] at h0; rw [div_le_iff₀ hA] at h1
    constructor <;> linarith
  · have hUA : U - A = L := by rw [hAdef]; ring
    have := APAux.bne U A hA hAU D τ σ hval heq
    rwa [hUA] at this
  · rw [hSC]; exact ENNReal.ofReal_ne_top
  · rw [hOPT]; exact ENNReal.ofReal_ne_top
  · rw [hOPT, ENNReal.toReal_ofReal (by nlinarith)]; nlinarith
  · rw [hSC, ENNReal.toReal_ofReal (by nlinarith), APAux.wel_eq D τ σ hval, hW1]
  · rw [hOPT, ENNReal.toReal_ofReal (by nlinarith)]
    unfold FirstPrice.optimalWelfare
    rw [hH1]
