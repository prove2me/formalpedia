-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P16.lemma2_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T08:37:19.343927+00:00
-- url     : https://prove2.me/submissions/b1c91290-ae16-4748-9a92-97778b0edb2b

import Definitions.hex_3e.hex_71.Def_QAlgorithms_Papers_Independent_Next46_P16
noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate
namespace PolyAdj
variable {n : ℕ}
abbrev J (n : ℕ) : Schwartz n →L[ℂ] CanonicalHilbert n := SchwartzMap.toLpCLM ℂ ℂ 2 volume

lemma pos_symm (i : Fin n) (f g : Schwartz n) :
    inner ℂ (J n (position i f)) (J n g) = inner ℂ (J n f) (J n (position i g)) := by
  by_cases h : Function.HasTemperateGrowth (fun y : Configuration n => (y i : ℂ))
  · simp only [J, SchwartzMap.toLpCLM_apply, SchwartzMap.inner_toL2_toL2_eq]
    apply integral_congr_ae
    filter_upwards with x
    simp [position, SchwartzMap.smulLeftCLM_apply_apply h]; ring
  · simp [position, SchwartzMap.smulLeftCLM, h]

lemma mom_symm (i : Fin n) (f g : Schwartz n) :
    inner ℂ (J n (momentum i f)) (J n g) = inner ℂ (J n f) (J n (momentum i g)) := by
  let v : Configuration n := Pi.single i 1
  have hm (u : Schwartz n) : momentum i u = (-Complex.I) • (∂_{v} u) := by rfl
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).comp
    Complex.conjCLE.toContinuousLinearMap
  have hh := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f g L v
  have he (z w : ℂ) : L z w = inner ℂ z w := by
    change conj z * w = _
    rw [RCLike.inner_apply, mul_comm]
  simp only [he] at hh
  rw [hm, hm, map_smul, map_smul, inner_smul_left, inner_smul_right]
  simp only [J, SchwartzMap.toLpCLM_apply, SchwartzMap.inner_toL2_toL2_eq, hh]
  simp

def Good (A : Schwartz n → Schwartz n) : Prop :=
  ∃ L R : Schwartz n →L[ℂ] Schwartz n, (∀ f, L f = A f) ∧
    ∀ f g, inner ℂ (J n (A f)) (J n g) = inner ℂ (J n f) (J n (R g))
lemma ident : Good (n:=n) id := ⟨.id ℂ _,.id ℂ _,fun _ => rfl,fun _ _ => rfl⟩
lemma comp {A B : Schwartz n → Schwartz n} (ha : Good A) (hb : Good B) : Good (A ∘ B) := by
  obtain ⟨L,R,e,h⟩ := ha
  obtain ⟨M,N,d,j⟩ := hb
  refine ⟨L.comp M, N.comp R, ?_, ?_⟩
  · intro f; simp [d,e]
  · intro f g; simp only [Function.comp_apply, h, j, ContinuousLinearMap.comp_apply]
lemma iter {A : Schwartz n → Schwartz n} (h : Good A) (k : ℕ) : Good (A^[k]) := by
  induction k with
  | zero => exact ident
  | succ k ih => rw [Function.iterate_succ]; exact comp ih h
lemma multi (A : Fin n → Schwartz n →L[ℂ] Schwartz n) (h : ∀ i, Good (A i)) (a : MultiIndex n) :
    Good (multiAction A a) := by
  unfold multiAction
  induction List.finRange n with
  | nil => exact ident
  | cons i l ih => exact comp (iter (h i) (a i)) ih
lemma test (a b : MultiIndex n) : Good (testAction a b) := by
  exact comp (multi momentum (fun i => ⟨_,momentum i,fun _ => rfl,mom_symm i⟩) b)
    (multi position (fun i => ⟨_,position i,fun _ => rfl,pos_symm i⟩) a)
end PolyAdj
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate
namespace PolyAdj
variable {n : ℕ}

lemma pos_comm (i j : Fin n) :
    Function.Commute (position i) (position j) := by
  intro f
  by_cases hi : Function.HasTemperateGrowth (fun y : Configuration n => (y i : ℂ))
  · by_cases hj : Function.HasTemperateGrowth (fun y : Configuration n => (y j : ℂ))
    · ext x
      simp [position, SchwartzMap.smulLeftCLM_apply_apply hi, SchwartzMap.smulLeftCLM_apply_apply hj]
      all_goals ring
    · simp [position, SchwartzMap.smulLeftCLM, hj]
  · simp [position, SchwartzMap.smulLeftCLM, hi]

lemma deriv_comm (f : Schwartz n) (u v : Configuration n) :
    ∂_{u} (∂_{v} f) = ∂_{v} (∂_{u} f) := by
  ext x
  have h (w z : Configuration n) :
      ∂_{w} (∂_{z} f) x = fderiv ℝ (fderiv ℝ f) x w z := by
    have hd := (((f.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) x).hasFDerivAt
    have he := hd.clm_apply (hasFDerivAt_const z x (𝕜 := ℝ))
    change fderiv ℝ (fun y => fderiv ℝ f y z) x w = _
    rw [he.fderiv]
    simp
  rw [h, h]
  exact ((f.smooth 2).contDiffAt.isSymmSndFDerivAt (by norm_num)) u v

lemma mom_comm (i j : Fin n) :
    Function.Commute (momentum i) (momentum j) := by
  intro f
  let e : Fin n → Configuration n := fun k => Pi.single k 1
  have h (k : Fin n) (u : Schwartz n) :
      momentum k u = (-Complex.I) • (∂_{e k} u) := rfl
  rw [h j f, h i f, map_smul, map_smul, h, h, deriv_comm]

def Sym (A : Schwartz n → Schwartz n) : Prop :=
  ∀ f g, inner ℂ (J n (A f)) (J n g) = inner ℂ (J n f) (J n (A g))

lemma iter_sym {A : Schwartz n → Schwartz n} (h : Sym A) (k : ℕ) : Sym (A^[k]) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro f g
    rw [Function.iterate_succ_apply', h, ih, Function.iterate_succ_apply]

lemma fold_sym (A : Fin n → Schwartz n → Schwartz n) (hs : ∀ i, Sym (A i))
    (hc : ∀ i j, Function.Commute (A i) (A j)) (l : List (Fin n)) :
    Sym (fun f => l.foldr A f) ∧ ∀ i, Function.Commute (A i) (fun f => l.foldr A f) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons j l ih =>
    constructor
    · intro f g
      simp only [List.foldr_cons]
      rw [hs j, ih.1, (ih.2 j) g]
    · intro i f
      simp only [List.foldr_cons]
      rw [hc i j, ih.2 i]

lemma multi_sym (A : Fin n → Schwartz n →L[ℂ] Schwartz n) (hs : ∀ i, Sym (A i))
    (hc : ∀ i j, Function.Commute (A i) (A j)) (a : MultiIndex n) :
    Sym (multiAction A a) :=
  (fold_sym (fun i => (A i : Schwartz n → Schwartz n)^[a i])
    (fun i => iter_sym (hs i) _) (fun i j => (hc i j).iterate_iterate _ _) (List.finRange n)).1

lemma duality (a b : MultiIndex n) (f g : Schwartz n) :
    inner ℂ (J n (testAction a b f)) (J n g) =
      inner ℂ (J n f) (J n (vectorAction a b g)) := by
  unfold testAction vectorAction
  rw [multi_sym momentum mom_symm mom_comm, multi_sym position pos_symm pos_comm]

lemma direct (a b : MultiIndex n) (g : Schwartz n) :
    BddAbove (vectorFormValues (J n g) a b) ∧
    vectorFormBound (J n g) a b = ‖J n (vectorAction a b g)‖ := by
  let y := J n (vectorAction a b g)
  let D := vectorFormValues (J n g) a b
  have hm : ‖y‖ ∈ upperBounds D := by
    rintro _ ⟨f,hf,rfl⟩
    change ‖inner ℂ (J n (testAction a b f)) (J n g)‖ ≤ ‖y‖
    rw [duality]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  have hz : ‖J n 0‖ ≤ 1 := by rw [map_zero,norm_zero]; exact zero_le_one
  have h0 : 0 ≤ sSup D := (norm_nonneg _).trans (le_csSup ⟨_,hm⟩
    (show ‖inner ℂ (J n (testAction a b 0)) (J n g)‖ ∈ D from ⟨0,hz,rfl⟩))
  refine ⟨⟨_,hm⟩, le_antisymm (csSup_le ⟨_,0,hz,rfl⟩ hm) ?_⟩
  change ‖y‖ ≤ sSup D
  by_cases hy : y = 0
  · rwa [hy, norm_zero]
  have hn := norm_pos_iff.mpr hy
  let f := (‖y‖ : ℂ)⁻¹ • vectorAction a b g
  have he : J n f = (‖y‖ : ℂ)⁻¹ • y := map_smul _ _ _
  have hf : ‖J n f‖ ≤ 1 := by
    rw [he,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  have h := le_csSup ⟨_,hm⟩ (show ‖inner ℂ (J n (testAction a b f)) (J n g)‖ ∈ D from ⟨f,hf,rfl⟩)
  rw [duality, he] at h
  change ‖inner ℂ ((‖y‖ : ℂ)⁻¹ • y) y‖ ≤ sSup D at h
  rwa [norm_inner_symm, inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hn.le, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg hn.le, sq, inv_mul_cancel_left₀ hn.ne'] at h
end PolyAdj
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate
namespace PolyAdj
variable {n : ℕ}

def Rep (v w : CanonicalHilbert n) (a b : MultiIndex n) :=
  ∀ f : Schwartz n, inner ℂ (J n (testAction a b f)) v = inner ℂ (J n f) w

lemma riesz (v : CanonicalHilbert n) (a b : MultiIndex n)
    (h : BddAbove (vectorFormValues v a b)) :
    ∃ w, Rep v w a b := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨L,_,e,_⟩ := test a b
  let W := (innerSL ℂ v).comp ((J n).comp L)
  have hh (f : Schwartz n) : ‖W f‖ ≤ C * ‖J n f‖ := by
    by_cases hf : f = 0
    · simp only [hf, map_zero, norm_zero, mul_zero, le_refl]
    have hn : 0 < ‖J n f‖ := by
      have inj : Function.Injective (J n) := SchwartzMap.injective_toLp 2 volume
      exact norm_pos_iff.mpr (fun h0 => hf (inj (h0.trans (map_zero _).symm)))
    let g := (‖J n f‖ : ℂ)⁻¹ • f
    have hg : ‖J n g‖ ≤ 1 := by
      rw [show J n g = _ from map_smul (J n) _ f, norm_smul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']
    have hw : ‖W g‖ ≤ C := by
      change ‖inner ℂ v (J n (L g))‖ ≤ C
      rw [e,norm_inner_symm]
      exact hC ⟨g,hg,rfl⟩
    unfold g at hw
    rwa [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le,
      inv_mul_eq_div, div_le_iff₀ hn] at hw
  let E := (J n).toLinearMap
  have inj : Function.Injective E := SchwartzMap.injective_toLp 2 volume
  let I := LinearEquiv.ofInjective E inj
  let F := (W.toLinearMap.comp I.symm.toLinearMap)
  have hb (x : LinearMap.range E) : ‖F x‖ ≤ C * ‖x‖ := by
    obtain ⟨f,rfl⟩ := I.surjective x
    change ‖W (I.symm (I f))‖ ≤ C * ‖J n f‖
    rw [I.symm_apply_apply]
    exact hh f
  obtain ⟨G,hG,_⟩ := exists_extension_norm_eq (LinearMap.range E) (F.mkContinuous C hb)
  obtain ⟨w,hw⟩ := (InnerProductSpace.toDual ℂ (CanonicalHilbert n)).surjective G
  refine ⟨w,fun f => ?_⟩
  have ht := hG (I f)
  rw [← hw] at ht
  change inner ℂ w (J n f) = W (I.symm (I f)) at ht
  rw [I.symm_apply_apply] at ht
  change inner ℂ w (J n f) = inner ℂ v (J n (L f)) at ht
  rw [e] at ht
  rw [← inner_conj_symm (𝕜 := ℂ) (J n f) w, ht, inner_conj_symm]

end PolyAdj
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate SchwartzMap ContDiff
namespace PolyAdj
variable {n : ℕ}

lemma fold_one {X : Type*} (A : Fin n → X → X) (i : Fin n) (k : ℕ) (l : List (Fin n))
    (hl : l.Nodup) (x : X) :
    l.foldr (fun j => (A j)^[(Pi.single i k : MultiIndex n) j]) x =
      if i ∈ l then (A i)^[k] x else x := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2]
    by_cases h : j = i
    · subst j; simp [hl.1]
    · simp [Ne.symm h]

lemma one (A : Fin n → Schwartz n →L[ℂ] Schwartz n) (i : Fin n) (k : ℕ) (f : Schwartz n) :
    multiAction A (Pi.single i k) f = (A i : Schwartz n → Schwartz n)^[k] f := by
  simpa only [List.mem_finRange, if_true] using!
    fold_one (fun j => (A j : Schwartz n → Schwartz n)) i k _ (List.nodup_finRange n) f

lemma zero (A : Fin n → Schwartz n →L[ℂ] Schwartz n) (f : Schwartz n) :
    multiAction A 0 f = f := by
  unfold multiAction
  induction List.finRange n with
  | nil => rfl
  | cons i l ih => simp

lemma pos_pow (f : Schwartz n) (x : Configuration n) (i : Fin n) (k : ℕ) :
    multiAction position (Pi.single i k) f x = (x i ^ k : ℝ) • f x := by
  have h : Function.HasTemperateGrowth (fun y : Configuration n => (y i : ℂ)) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : Configuration n →L[ℝ] ℝ)).hasTemperateGrowth
  rw [one]
  induction k with
  | zero => simp
  | succ k ih =>
    unfold position at ih
    rw [Function.iterate_succ_apply', position, SchwartzMap.smulLeftCLM_apply_apply h, ih]
    simp [Complex.real_smul, pow_succ']
    ring

lemma eq_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {v w : E → ℂ} (hv : LocallyIntegrable v μ) (hw : LocallyIntegrable w μ)
    (he : ∀ g : 𝓢(E,ℂ), ∫ x, inner ℂ (g x) (v x) ∂μ = ∫ x, inner ℂ (g x) (w x) ∂μ) :
    v =ᵐ[μ] w := by
  apply ae_eq_of_integral_contDiff_smul_eq hv hw
  intro f hf hc
  let g : 𝓢(E,ℂ) := (hc.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)
  have h := he g
  change (∫ x, inner ℂ (↑(f x)) (v x) ∂μ) = ∫ x, inner ℂ (↑(f x)) (w x) ∂μ at h
  simpa only [RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm] using h

lemma pair (v : CanonicalHilbert n) (f : Schwartz n) :
    inner ℂ (J n f) v = ∫ x, inner ℂ (f x) (v x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  rw [show J n f x = f x from hx]

def Regular (v : CanonicalHilbert n) : Prop := ∀ a b, BddAbove (vectorFormValues v a b)

lemma weighted (v : CanonicalHilbert n) (h : Regular v) (b : MultiIndex n)
    (w : CanonicalHilbert n) (hw : Rep v w 0 b) (i : Fin n) (k : ℕ) :
    MemLp (fun x => (x i ^ k : ℝ) • w x) 2 volume := by
  obtain ⟨u,hu⟩ := riesz v (Pi.single i k) b (h _ _)
  have eq : u =ᵐ[volume] (fun x => (x i ^ k : ℝ) • w x) := by
    apply eq_test ((Lp.memLp u).locallyIntegrable (by norm_num))
      (LocallyIntegrable.continuous_smul (by fun_prop) ((Lp.memLp w).locallyIntegrable (by norm_num)))
    intro g
    rw [← pair, ← hu]
    have he := hw (multiAction position (Pi.single i k) g)
    rw [testAction, zero] at he
    rw [testAction, he, pair]
    apply integral_congr_ae
    filter_upwards with x
    rw [pos_pow]; simp [RCLike.inner_apply, Complex.real_smul]; ring
  exact (Lp.memLp u).ae_eq eq
end PolyAdj
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate SchwartzMap ContDiff
namespace PolyAdj
variable {n : ℕ}

lemma maxcoord (hn : 0 < n) (x : Configuration n) : ∃ i, ‖x‖ = ‖x i‖ := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  exact ⟨i, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun j => hi j (Finset.mem_univ _)) (norm_le_pi_norm x i)⟩

lemma mass (hn : 0 < n) (v : CanonicalHilbert n) (h : Regular v) (b : MultiIndex n)
    (w : CanonicalHilbert n) (hw : Rep v w 0 b) (k : ℕ) :
    Integrable (fun x => ‖x‖ ^ k * ‖w x‖) volume := by
  have base (l : ℕ) : MemLp (fun x => ‖x‖ ^ l * ‖w x‖) 2 volume := by
    have hm := memLp_finsetSum Finset.univ (f := fun (i : Fin n) (x : Configuration n) =>
      ‖(x i ^ l : ℝ) • w x‖) (fun i _ => (weighted v h b w hw i l).norm)
    apply hm.mono' ((show Continuous (fun x : Configuration n => ‖x‖ ^ l) by
      fun_prop).aestronglyMeasurable.mul (Lp.memLp w).norm.aestronglyMeasurable)
    filter_upwards with x
    obtain ⟨i,hi⟩ := maxcoord hn x
    change ‖‖x‖ ^ l * ‖w x‖‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity),hi, ← norm_pow, ← norm_smul]
    exact Finset.single_le_sum (f := fun j => ‖(x j ^ l : ℝ) • w x‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have grow (m l : ℕ) :
      MemLp (fun x => (1 + ‖x‖) ^ m * (‖x‖ ^ l * ‖w x‖)) 2 volume := by
    induction m generalizing l with
    | zero => simpa using base l
    | succ m ih =>
      convert (ih l).add (ih (l+1)) using 1
      funext x
      simp only [Pi.add_apply, pow_succ]; ring
  let m := Module.finrank ℝ (Configuration n) + 1
  have small : MemLp (fun x : Configuration n => ((1 + ‖x‖) ^ m)⁻¹) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop (disch:=intro; positivity)))]
    have hm : (Module.finrank ℝ (Configuration n) : ℝ) < ↑(m*2 : ℕ) := by
      exact_mod_cast (show Module.finrank ℝ (Configuration n) < m * 2 by unfold m; omega)
    apply (integrable_one_add_norm (μ := volume) hm).congr
    filter_upwards with x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_mul, Real.norm_of_nonneg (by positivity), inv_pow]
  apply (small.integrable_mul (grow m k)).congr
  filter_upwards with x
  exact inv_mul_cancel_left₀ (by positivity : (1+‖x‖)^m ≠ 0) _

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev E (n : ℕ) : V n ≃L[ℝ] Configuration n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
def pull (w : CanonicalHilbert n) := fun x : V n => w (E n x)

lemma moments (hn : 0 < n) (v : CanonicalHilbert n) (h : Regular v) (b : MultiIndex n)
    (w : CanonicalHilbert n) (hw : Rep v w 0 b) (k : ℕ) :
    Integrable (fun x => ‖x‖ ^ k * ‖pull w x‖) volume := by
  have hm : MeasurePreserving (E n) volume volume := PiLp.volume_preserving_ofLp (Fin n)
  have hi := (hm.integrable_comp (mass hn v h b w hw k).aestronglyMeasurable).mpr (mass hn v h b w hw k)
  let L := (E n).symm.toContinuousLinearMap
  apply (hi.const_mul (‖L‖ ^ k)).mono'
    ((show Continuous (fun x : V n => ‖x‖ ^ k) by fun_prop).aestronglyMeasurable.mul
      ((Lp.memLp w).norm.aestronglyMeasurable.comp_measurePreserving hm))
  filter_upwards with x
  have hx : ‖x‖ ≤ ‖L‖ * ‖E n x‖ := by simpa [L] using L.le_opNorm (E n x)
  change ‖‖x‖ ^ k * ‖pull w x‖‖ ≤ ‖L‖ ^ k * (‖E n x‖ ^ k * ‖pull w x‖)
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
  gcongr
end PolyAdj
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate SchwartzMap ContDiff
namespace PolyAdj
variable {X G H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

def Nice (f : X → G) := ContDiff ℝ ∞ f ∧
  ∀ j : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ C
def Weights (D : X →L[ℝ] ℝ) (f : X → G) :=
  ∀ k : ℕ, Nice (fun x => (D x)^k • f x)

lemma Nice.sub {f g : X → G} (hf : Nice f) (hg : Nice g) : Nice (f-g) := by
  refine ⟨hf.1.sub hg.1, fun j => ?_⟩
  obtain ⟨C,hC⟩ := hf.2 j
  obtain ⟨B,hB⟩ := hg.2 j
  refine ⟨C+B,fun x => ?_⟩
  rw [iteratedFDeriv_sub_apply (hf.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hg.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (hC x) (hB x))

lemma Nice.post {f : X → G} (hf : Nice f) (L : G →L[ℝ] H) : Nice (L ∘ f) := by
  refine ⟨L.contDiff.comp hf.1, fun j => ?_⟩
  obtain ⟨C,hC⟩ := hf.2 j
  exact ⟨‖L‖*C, fun x => (L.norm_iteratedFDeriv_comp_left hf.1.contDiffAt
    (n:=j) (WithTop.coe_le_coe.mpr le_top)).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))⟩

lemma Nice.der {f : X → G} (hf : Nice f) : Nice (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by simp), fun j => ?_⟩
  obtain ⟨C,hC⟩ := hf.2 (j+1)
  exact ⟨C, fun x => norm_iteratedFDeriv_fderiv.le.trans (hC x)⟩

lemma Weights.base {D : X →L[ℝ] ℝ} {f : X → G} (hf : Weights D f) : Nice f := by
  simpa using hf 0

lemma Weights.der {D : X →L[ℝ] ℝ} {f : X → G} (hf : Weights D f) :
    Weights D (fderiv ℝ f) := by
  intro k
  induction k generalizing f with
  | zero => simpa using hf.base.der
  | succ k ih =>
    have hs : Weights D (fun x => D x • f x) := by
      intro l
      simpa only [pow_succ,mul_smul] using hf (l+1)
    let L := ContinuousLinearMap.smulRightL ℝ X G D
    convert (ih hs).sub ((hf k).post L) using 1
    funext x
    have hd := (D.hasFDerivAt (x:=x)).smul (hf.base.1.differentiable (by simp) x).hasFDerivAt
    simp only [Pi.sub_apply, Function.comp_apply, pow_succ, mul_smul]
    rw [show (fun x => D x • f x) = (⇑D • f) from rfl, hd.fderiv, smul_add]
    rw [show L (D x ^ k • f x) = D x ^ k • D.smulRight (f x) from map_smul L _ _, add_sub_cancel_right]

lemma decay (D : X →L[ℝ] ℝ) (k j : ℕ) :
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y}, Weights D f →
    ∃ C : ℝ, ∀ x, ‖D x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  induction j with
  | zero =>
    intro Y _ _ f hf
    simpa only [norm_iteratedFDeriv_zero, norm_smul, norm_pow] using (hf k).2 0
  | succ j ih =>
    intro Y _ _ f hf
    simpa only [norm_iteratedFDeriv_fderiv] using ih hf.der
end PolyAdj
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate SchwartzMap ContDiff
namespace PolyAdj
variable {n : ℕ}
open Real
open scoped FourierTransform
def F (w : CanonicalHilbert n) : V n → ℂ := 𝓕 (pull w)
def back (g : 𝓢(V n,ℂ)) : Schwartz n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (E n).symm (𝓕⁻ g)

lemma back_pair (w : CanonicalHilbert n) (g : 𝓢(V n,ℂ)) :
    inner ℂ (J n (back g)) w = ∫ x, inner ℂ (𝓕⁻ g x) (pull w x) := by
  have hm : MeasurePreserving (E n) volume volume := PiLp.volume_preserving_ofLp (Fin n)
  rw [pair, ← hm.integral_comp (E n).toHomeomorph.measurableEmbedding]
  simp [back, pull]

lemma transform (w : CanonicalHilbert n) (hw : Integrable (pull w) volume) (g : 𝓢(V n,ℂ)) :
    inner ℂ (J n (back g)) w = ∫ y, inner ℂ (g y) (F w y) := by
  have eq : (∫ y, inner ℂ (F w y) (g y)) = ∫ x, inner ℂ (pull w x) (𝓕⁻ g x) := by
    simpa [SchwartzMap.fourierInv_coe, F] using!
      VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
        (L:=innerₗ (V n)) continuous_fourierChar continuous_inner hw g.integrable
  rw [back_pair]
  simpa only [← integral_conj, inner_conj_symm] using congrArg (starRingEnd ℂ) eq.symm

def D (i : Fin n) : V n →L[ℝ] ℝ :=
  (2 * π) • (ContinuousLinearMap.proj i : Configuration n →L[ℝ] ℝ).comp (E n).toContinuousLinearMap
def dir (i : Fin n) := (E n).symm (Pi.single i 1)
def mult (i : Fin n) (g : 𝓢(V n,ℂ)) :=
  -Complex.I • ((2 * π * Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun x => inner ℝ x (dir i)) g)

lemma mom_back (i : Fin n) (g : 𝓢(V n,ℂ)) : momentum i (back g) = back (mult i g) := by
  let L := (E n).symm
  ext x : 1
  have hc := ((𝓕⁻ g).hasFDerivAt (L x)).comp x L.hasFDerivAt
  change -Complex.I • (fderiv ℝ ((fun y => (𝓕⁻ g) y) ∘ L) x) (Pi.single i 1) = 𝓕⁻ (mult i g) (L x)
  rw [hc.fderiv, mult, FourierTransform.fourierInv_smul, ← SchwartzMap.lineDerivOp_fourierInv_eq]
  rfl

lemma mult_apply (i : Fin n) (g : 𝓢(V n,ℂ)) (x : V n) :
    mult i g x = D i x • g x := by
  have ht : Function.HasTemperateGrowth (fun y => inner ℝ y (dir i)) := by
    rw [show (fun y => inner ℝ y (dir i)) = ⇑(innerSL ℝ (dir i)) from funext fun y => real_inner_comm _ _]
    exact (innerSL ℝ (dir i)).hasTemperateGrowth
  have e : dir i = EuclideanSpace.single i 1 := by
    ext j
    change (Pi.single i (1 : ℝ) : Configuration n) j = _
    by_cases h : j = i <;> simp [h]
  unfold mult
  rw [smul_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, e, EuclideanSpace.inner_single_right]
  change _ = (2 * π * x i : ℝ) • g x
  simp [Complex.real_smul]
  ring_nf
  simp
end PolyAdj
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate SchwartzMap ContDiff
namespace PolyAdj
variable {n : ℕ}
open Real
open scoped FourierTransform
lemma control (hn : 0 < n) (v : CanonicalHilbert n) (h : Regular v) (b : MultiIndex n)
    (w : CanonicalHilbert n) (hw : Rep v w 0 b) :
    Integrable (pull w) volume ∧ Nice (F w) := by
  have hi (k : ℕ) (_ : (k : ℕ∞) ≤ ⊤) := moments hn v h b w hw k
  have hm : MeasurePreserving (E n) volume volume := PiLp.volume_preserving_ofLp (Fin n)
  have meas : AEStronglyMeasurable (pull w) volume :=
    (Lp.memLp w).aestronglyMeasurable.comp_measurePreserving hm
  refine ⟨(integrable_norm_iff meas).mp (by simpa using hi 0 le_top),
    Real.contDiff_fourier hi, fun j => ?_⟩
  unfold F
  rw [Real.iteratedFDeriv_fourier hi meas le_top]
  let g := fun x => VectorFourier.fourierPowSMulRight (innerSL ℝ) (pull w) x j
  exact ⟨∫ x, ‖g x‖, fun y => VectorFourier.norm_fourierIntegral_le_integral_norm
    fourierChar volume (innerₗ (V n)) g y⟩

lemma identity_rep (v : CanonicalHilbert n) : Rep v v 0 0 := by
  intro g
  rw [testAction,zero,zero]

lemma ladder (hn : 0 < n) (v : CanonicalHilbert n) (h : Regular v) (i : Fin n) :
    Weights (D i) (F v) := by
  have aux (k : ℕ) : ∃ w, Rep v w 0 (Pi.single i k) ∧
      (fun x => (D i x) ^ k • F v x) = F w := by
    induction k with
    | zero => exact ⟨v, by simpa using identity_rep v, by simp⟩
    | succ k ih =>
      obtain ⟨w,hw,ew⟩ := ih
      obtain ⟨u,hu⟩ := riesz v 0 (Pi.single i (k+1)) (h _ _)
      obtain ⟨iw,cw⟩ := control hn v h _ w hw
      obtain ⟨iu,cu⟩ := control hn v h _ u hu
      refine ⟨u,hu,?_⟩
      have step : (fun x => D i x • F w x) = F u := by
        have ct := (D i).continuous.smul cw.1.continuous
        apply (ct.ae_eq_iff_eq volume cu.1.continuous).mp
        apply eq_test ct.locallyIntegrable cu.1.continuous.locallyIntegrable
        intro g
        have link : inner ℂ (J n (momentum i (back g))) w = inner ℂ (J n (back g)) u := by
          rw [← hw, ← hu, testAction,testAction,zero,zero,one,one, Function.iterate_succ_apply]
        rw [mom_back,transform w iw,transform u iu] at link
        refine Eq.trans ?_ link
        apply integral_congr_ae
        filter_upwards with x
        rw [mult_apply]
        simp [RCLike.inner_apply,Complex.real_smul]; ring
      rw [← step,← ew]
      simp only [pow_succ',mul_smul]
  intro k
  obtain ⟨w,hw,ew⟩ := aux k
  rw [ew]
  exact (control hn v h _ w hw).2
end PolyAdj
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped ENNReal LineDeriv ComplexConjugate SchwartzMap ContDiff
namespace PolyAdj
variable {n : ℕ}
open Real
open scoped FourierTransform
lemma rapidly (hn : 0 < n) (v : CanonicalHilbert n) (h : Regular v) :
    ∃ s : 𝓢(V n,ℂ), ⇑s = F v := by
  refine ⟨⟨F v, (control hn v h _ v (identity_rep v)).2.1,?_⟩,rfl⟩
  intro k j
  choose C hC using fun i : Fin n => decay (D i) k j (ladder hn v h i)
  let L := (E n).symm.toContinuousLinearMap
  refine ⟨‖L‖ ^ k * ∑ i, |C i|, fun x => ?_⟩
  obtain ⟨i,hi⟩ := maxcoord hn (E n x)
  have hx : ‖x‖ ≤ ‖L‖ * ‖D i x‖ := by
    have ht : ‖x‖ ≤ ‖L‖ * ‖E n x‖ := by simpa [L] using L.le_opNorm (E n x)
    apply ht.trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [hi]
    change ‖x i‖ ≤ ‖(2*π : ℝ) * x i‖
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx k) (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ((hC i x).trans (le_abs_self _)).trans (Finset.single_le_sum (f:=fun j => |C j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma converse (hn : 0 < n) (v : CanonicalHilbert n) (h : Regular v) : IsSchwartzVector v := by
  obtain ⟨s,hs⟩ := rapidly hn v h
  have hi := (control hn v h _ v (identity_rep v)).1
  refine ⟨back s,?_⟩
  change J n (back s) = v
  have dense : DenseRange (J n) := SchwartzMap.denseRange_toLpCLM (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  apply ext_inner_left ℂ
  intro y
  refine dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  let t : 𝓢(V n,ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (E n) f
  have e : back (𝓕 t) = f := by
    ext x : 1
    simp [back,t]
    rfl
  rw [← e,transform v hi,← hs]
  have hm : MeasurePreserving (E n) volume volume := PiLp.volume_preserving_ofLp (Fin n)
  change inner ℂ ((back (𝓕 t)).toLp 2 volume) ((back s).toLp 2 volume) = _
  rw [SchwartzMap.inner_toL2_toL2_eq (μ := volume), ← hm.integral_comp (E n).toHomeomorph.measurableEmbedding]
  simpa [back] using (SchwartzMap.integral_inner_fourier_fourier t (𝓕⁻ s)).symm
end PolyAdj
end


noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16

theorem solution (n : ℕ) (hn : 0 < n) :
    (∀ v : CanonicalHilbert n, IsSchwartzVector v ↔
      ∀ a b : MultiIndex n, BddAbove (vectorFormValues v a b)) ∧
    (∀ (f : Schwartz n) (a b : MultiIndex n),
      vectorFormBound (schwartzToHilbert f) a b =
        ‖schwartzToHilbert (vectorAction a b f)‖) := by
  refine ⟨fun v => ⟨?_, PolyAdj.converse hn v⟩,fun f a b => (PolyAdj.direct a b f).2⟩
  rintro ⟨f,rfl⟩ a b
  exact (PolyAdj.direct a b f).1

end
