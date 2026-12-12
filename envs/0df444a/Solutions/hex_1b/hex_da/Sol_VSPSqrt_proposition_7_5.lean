-- Prove2me | solution 1 for VSPSqrt.proposition_7_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:42:34.522554+00:00
-- url     : https://prove2.me/submissions/18e633f2-354d-4af5-b05d-956d88e5ce50
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk
import Theorems.hex_3f.hex_4a.Thm_VSPSqrt_theorem_6_4
import Theorems.hex_08.hex_1a.Thm_VSPSqrt_lemma_6_5
import Theorems.hex_ca.hex_46.Thm_VSPSqrt_corollary_7_2
import Theorems.hex_df.hex_fb.Thm_VSPSqrt_corollary_7_3

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal RealInnerProductSpace

namespace VSPSqrt.Prop75Aux
open VSPSqrt

/-! ### Index bookkeeping

The Gaussian pair `(G, g) ∼ GOE(N) ⊗ γ_D` is realized from one standard Gaussian
`x ∈ ℝ^{N*N + D}`: the first `N*N` coordinates form the raw array of `G`, the last `D`
coordinates form `g`. -/

/-- The raw-array coordinate `(a, b)`. -/
def rawI (N D : ℕ) (e : Fin N × Fin N) : Fin (N * N + D) := Fin.castAdd D (finProdFinEquiv e)

/-- The vector coordinate `d`. -/
def vecI (N D : ℕ) (d : Fin D) : Fin (N * N + D) := Fin.natAdd (N * N) d

/-- The raw array of `x`. -/
def rawOf {N D : ℕ} (x : Vec (N * N + D)) : Fin N → Fin N → ℝ := fun a b => x (rawI N D (a, b))

/-- The vector part of `x`. -/
def vecOf {N D : ℕ} (x : Vec (N * N + D)) : Vec D := WithLp.toLp 2 (fun d => x (vecI N D d))

/-- `x ↦ (G, g)`. -/
noncomputable def Psi (N D : ℕ) (x : Vec (N * N + D)) : Mat N × Vec D :=
  (symOfRaw N (rawOf x), vecOf x)

/-- Complex version of `symOfRaw`. -/
noncomputable def symC (N : ℕ) (u : Fin N → Fin N → ℂ) (a b : Fin N) : ℂ :=
  if a = b then (Real.sqrt 2 : ℂ) * u a a else if a < b then u a b else u b a

/-- Kernel of a matrix slot: `∑_κ Smat x κ w_κ = symC (w ∘ raw) x.1 x.2`. -/
noncomputable def Smat (N D : ℕ) (x : Fin N × Fin N) : Fin (N * N + D) → ℂ :=
  Fin.append (fun p => symC N (fun a b => if finProdFinEquiv (a, b) = p then 1 else 0) x.1 x.2)
    (fun _ => 0)

/-- Kernel of a vector slot: `∑_κ Lvec i κ w_κ = ∑_d L_{i d} w_{vec d}`. -/
noncomputable def Lvec {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (i : Fin N) : Fin (N * N + D) → ℂ :=
  Fin.append (fun _ => 0) (fun d => linEntry L i d)

/-- The slot kernels (slots `< m` are matrix slots, the others vector slots). -/
noncomputable def Mk {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (m c : ℕ) (t : Fin (m + c)) (x : Fin N × Fin N) (κ : Fin (N * N + D)) : ℂ :=
  if t.val < m then Smat N D x κ else if x.1 = x.2 then Lvec L x.1 κ else 0

/-- The slot of `A` that owns the slot `b` of `M_r`. -/
def own (m c : ℕ) (b : Fin (2 * m + c)) : Fin (m + c) :=
  if b.val < 2 * m then ⟨b.val / 2, by omega⟩ else ⟨b.val - m, by omega⟩

/-- The `M_r`-indices read by slot `t` of `A`. -/
def piK {N : ℕ} (m c : ℕ) (t : Fin (m + c)) (i : Fin (2 * m + c) → Fin N) : Fin N × Fin N :=
  if h : t.val < m then (i ⟨2 * t.val, by omega⟩, i ⟨2 * t.val + 1, by omega⟩)
  else (i ⟨t.val + m, by omega⟩, i ⟨t.val + m, by omega⟩)

/-- The coefficient tensor `A_L` in the coordinates of `ℝ^{N*N + D}`. -/
noncomputable def Acoef {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ) :
    Tensor ℂ (m + c) (fun _ => N * N + D) :=
  fun k => ∑ i : Fin (2 * m + c) → Fin N,
    wick N (2 * m + c) φ i * ∏ t, Mk L m c t (piK m c t i) (k t)

/-! ### Constants -/

/-- The constant for `q ≥ 2`. -/
noncomputable def B0 : ℝ := 2 ^ 24

/-! ### Gaussian part (to be proved) -/

lemma measurable_symOfRaw (N : ℕ) : Measurable (symOfRaw N) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  unfold symOfRaw
  split_ifs <;> fun_prop

instance instProbGoe (N : ℕ) : IsProbabilityMeasure (goe N) := by
  unfold goe; exact Measure.isProbabilityMeasure_map (measurable_symOfRaw N).aemeasurable

instance instProbGauss (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instGaussGauss (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

lemma measurable_entry (N : ℕ) (a b : Fin N) : Measurable (fun G : Mat N => G a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

lemma measurable_rawOf (N D : ℕ) : Measurable (rawOf (N := N) (D := D)) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  unfold rawOf; fun_prop

lemma measurable_vecOf (N D : ℕ) : Measurable (vecOf (N := N) (D := D)) := by
  unfold vecOf; fun_prop

lemma measurable_Psi (N D : ℕ) : Measurable (Psi N D) := by
  unfold Psi
  exact ((measurable_symOfRaw N).comp (measurable_rawOf N D)).prodMk (measurable_vecOf N D)

/-- Concatenation `ℝ^P × ℝ^D → ℝ^{P+D}`. -/
noncomputable def concat2 (P D : ℕ) (p : Vec P × Vec D) : Vec (P + D) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2))

lemma concat2_left (P D : ℕ) (p : Vec P × Vec D) (j : Fin P) :
    concat2 P D p (Fin.castAdd D j) = p.1 j := Fin.append_left _ _ _

lemma concat2_right (P D : ℕ) (p : Vec P × Vec D) (j : Fin D) :
    concat2 P D p (Fin.natAdd P j) = p.2 j := Fin.append_right _ _ _

lemma measurable_concat2 (P D : ℕ) : Measurable (concat2 P D) := by
  have h1 : Measurable fun p : Vec P × Vec D => Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2) := by
    rw [measurable_pi_iff]
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  unfold concat2
  fun_prop

lemma charFun_gaussVec (n : ℕ) (t : Vec n) :
    charFun (gaussVec n) t = Complex.exp (-‖t‖ ^ 2 / 2) := charFun_stdGaussian t

lemma map_concat2 (P D : ℕ) :
    ((gaussVec P).prod (gaussVec D)).map (concat2 P D) = gaussVec (P + D) := by
  have : IsProbabilityMeasure (((gaussVec P).prod (gaussVec D)).map (concat2 P D)) :=
    Measure.isProbabilityMeasure_map (measurable_concat2 P D).aemeasurable
  apply Measure.ext_of_charFun
  funext u
  set u1 : Vec P := WithLp.toLp 2 (fun j => u (Fin.castAdd D j))
  set u2 : Vec D := WithLp.toLp 2 (fun j => u (Fin.natAdd P j))
  rw [charFun_apply, integral_map (measurable_concat2 P D).aemeasurable (by fun_prop)]
  have h : ∀ p : Vec P × Vec D, cexp (⟪concat2 P D p, u⟫ * I) =
      cexp (⟪p.1, u1⟫ * I) * cexp (⟪p.2, u2⟫ * I) := by
    intro p
    rw [← Complex.exp_add]; congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_add, concat2_left, concat2_right, u1, u2]
    push_cast
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : Vec P => cexp (⟪x, u1⟫ * I)) (fun x : Vec D => cexp (⟪x, u2⟫ * I))]
  simp_rw [← charFun_apply, charFun_gaussVec]
  rw [← Complex.exp_add]
  congr 1
  have keyR : ‖u1‖ ^ 2 + ‖u2‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have key : (‖u1‖ : ℂ) ^ 2 + (‖u2‖ : ℂ) ^ 2 = (‖u‖ : ℂ) ^ 2 := by exact_mod_cast keyR
  linear_combination (-1 / 2 : ℂ) * key

lemma map_ofLp_gauss (P : ℕ) :
    (gaussVec P).map WithLp.ofLp = Measure.pi (fun _ : Fin P => gaussianReal 0 1) := by
  have : IsProbabilityMeasure ((gaussVec P).map WithLp.ofLp) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [← charFun_eq_pi_iff]
  intro t
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : Vec P → Vec P) = id := by
    funext x; simp
  rw [this, Measure.map_id, charFun_gaussVec]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have hn : ((‖t‖ : ℝ) : ℂ) ^ 2 = ∑ x, ((t x : ℝ) : ℂ) ^ 2 := by
    rw [← ofReal_pow, EuclideanSpace.real_norm_sq_eq]; push_cast; rfl
  rw [hn, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- Reshape `ℝ^{N*N}` into an array. -/
noncomputable def reshape (N : ℕ) (v : Vec (N * N)) : Fin N → Fin N → ℝ :=
  fun a b => v (finProdFinEquiv (a, b))

lemma map_reshape (N : ℕ) :
    (gaussVec (N * N)).map (reshape N) =
      Measure.pi (fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin N × Fin N => gaussianReal 0 1)
    (finProdFinEquiv (m := N) (n := N)).symm
  have hcoe : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N × Fin N => ℝ)
      (finProdFinEquiv (m := N) (n := N)).symm) =
      fun (f : Fin (N * N) → ℝ) (p : Fin N × Fin N) => f (finProdFinEquiv p) := by
    funext f p
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  have hre : reshape N = (MeasurableEquiv.curry (Fin N) (Fin N) ℝ) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N × Fin N => ℝ)
        (finProdFinEquiv (m := N) (n := N)).symm) ∘ WithLp.ofLp := by
    rw [hcoe]; rfl
  rw [hre, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop)
    (by fun_prop), map_ofLp_gauss, hmp.map_eq]
  have hc := Measure.infinitePi_map_curry (X := ℝ)
    (fun (_ : Fin N) (_ : Fin N) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at hc
  exact hc

lemma law (N D : ℕ) : (gaussVec (N * N + D)).map (Psi N D) = (goe N).prod (gaussVec D) := by
  have hc : Psi N D ∘ concat2 (N * N) D = Prod.map (symOfRaw N ∘ reshape N) id := by
    funext p
    simp only [Function.comp_apply, Psi]
    congr 1
    · congr 1
      funext a b
      exact concat2_left _ _ p _
    · ext d
      exact concat2_right _ _ p d
  rw [← map_concat2, Measure.map_map (measurable_Psi N D) (measurable_concat2 _ _), hc,
    ← Measure.map_prod_map _ _ ((measurable_symOfRaw N).comp (by unfold reshape; fun_prop))
      measurable_id, Measure.map_id, ← Measure.map_map (measurable_symOfRaw N)
      (by unfold reshape; fun_prop), map_reshape]
  rfl

section AllLp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- All finite moments. -/
def AllLp (P : Measure Ω) (f : Ω → ℂ) : Prop := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p P

lemma holder_two (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p := by
  constructor
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

lemma AllLp.mul {f g : Ω → ℂ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x * g x) := by
  intro p hp
  have h2 : (2 * p) ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have := holder_two p
  exact (hg (2 * p) h2).mul' (hf (2 * p) h2)

lemma AllLp.add {f g : Ω → ℂ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x + g x) := fun p hp => (hf p hp).add (hg p hp)

lemma AllLp.const_mul {f : Ω → ℂ} (hf : AllLp P f) (c : ℂ) :
    AllLp P (fun x => c * f x) := fun p hp => (hf p hp).const_mul c

lemma AllLp.const [IsFiniteMeasure P] (c : ℂ) : AllLp P (fun _ => c) :=
  fun _ _ => memLp_const c

lemma AllLp.prod [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, AllLp P (f i)) : AllLp P (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllLp.const (P := P) 1
  | insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma AllLp.integrable {f : Ω → ℂ} (hf : AllLp P f) : Integrable f P :=
  memLp_one_iff_integrable.1 (hf 1 ENNReal.one_ne_top)

end AllLp

lemma allLp_coord (n : ℕ) (κ : Fin n) : AllLp (gaussVec n) (fun v => ((v κ : ℝ) : ℂ)) := by
  intro p hp
  have := IsGaussian.memLp_dual (gaussVec n) (EuclideanSpace.proj κ) p hp
  exact this.ofReal

/-- `w = x + i z`. -/
noncomputable def wv {n : ℕ} (x z : Vec n) (κ : Fin n) : ℂ := (x κ : ℂ) + I * (z κ : ℂ)

lemma allLp_wv {n : ℕ} (x : Vec n) (κ : Fin n) : AllLp (gaussVec n) (fun z => wv x z κ) :=
  (AllLp.const _).add ((allLp_coord n κ).const_mul I)

lemma allLp_symC (N D : ℕ) (x : Vec (N * N + D)) (a b : Fin N) :
    AllLp (gaussVec (N * N + D)) (fun z => symC N (fun a' b' => wv x z (rawI N D (a', b'))) a b) := by
  unfold symC
  split_ifs
  · exact (allLp_wv x _).const_mul _
  · exact allLp_wv x _
  · exact allLp_wv x _

lemma measurable_herm (n j : ℕ) (k : Fin j → Fin n) :
    Measurable (fun x : Vec n => hermiteTensor n j x k) := by
  unfold hermiteTensor
  have hc : Continuous (fun p : Vec n × Vec n =>
      ∏ t, ((p.1 (k t) : ℂ) + I * (p.2 (k t) : ℂ))) := by
    refine continuous_finsetProd _ fun t _ => ?_
    have h1 : Continuous fun p : Vec n × Vec n => p.1 (k t) :=
      (PiLp.continuous_apply 2 _ (k t)).comp continuous_fst
    have h2 : Continuous fun p : Vec n × Vec n => p.2 (k t) :=
      (PiLp.continuous_apply 2 _ (k t)).comp continuous_snd
    exact (continuous_ofReal.comp h1).add (continuous_const.mul (continuous_ofReal.comp h2))
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := gaussVec n)).measurable

lemma measurable_goeHT (N m : ℕ) (e : Fin m → Fin N × Fin N) :
    Measurable (fun G : Mat N => goeHermiteTensor N m G e) := by
  unfold goeHermiteTensor
  have hm : Measurable (fun p : Mat N × Mat N =>
      ∏ t, ((p.1 (e t).1 (e t).2 : ℂ) + I * (p.2 (e t).1 (e t).2 : ℂ))) := by
    refine Finset.measurable_prod _ fun t _ => ?_
    have h1 : Measurable fun p : Mat N × Mat N => p.1 (e t).1 (e t).2 :=
      (measurable_entry N _ _).comp measurable_fst
    have h2 : Measurable fun p : Mat N × Mat N => p.2 (e t).1 (e t).2 :=
      (measurable_entry N _ _).comp measurable_snd
    exact (Complex.measurable_ofReal.comp h1).add
      (measurable_const.mul (Complex.measurable_ofReal.comp h2))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := goe N)).measurable

lemma aesm_mixedChaos {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ) :
    AEStronglyMeasurable (fun p : Mat N × Vec D => mixedChaos φ L m c p.1 p.2)
      ((goe N).prod (gaussVec D)) := by
  refine Measurable.aestronglyMeasurable ?_
  unfold mixedChaos Jsym linPowHermite
  refine Finset.measurable_sum _ fun i _ => ?_
  refine (measurable_const.mul ?_).mul ?_
  · refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)
    exact (measurable_goeHT N m _).comp measurable_fst
  · refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    exact (measurable_herm D c a).comp measurable_snd

lemma aesm_herm {n j : ℕ} (A : (Fin j → Fin n) → ℂ) :
    AEStronglyMeasurable (fun x : Vec n => ∑ k, A k * hermiteTensor n j x k) (gaussVec n) :=
  (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_herm n j k)).aestronglyMeasurable

/-- Law of the normalized sum. -/
lemma map_sum_eq (N r : ℕ) (hr : 1 ≤ r) :
    (Measure.pi (fun _ : Fin r => gaussVec N)).map
      (fun X : Fin r → Vec N => (Real.sqrt r)⁻¹ • ∑ i, X i) = gaussVec N := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have key : ∀ X : Fin r → Vec N,
      cexp (((inner ℝ ((Real.sqrt r)⁻¹ • ∑ i, X i) t : ℝ) : ℂ) * I) =
        ∏ i, cexp (((inner ℝ (X i) ((Real.sqrt r)⁻¹ • t) : ℝ) : ℂ) * I) := by
    intro X
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 3
    rw [real_inner_smul_left, sum_inner, Finset.mul_sum]
    simp_rw [real_inner_smul_right]
  simp_rw [key]
  rw [integral_fintype_prod_eq_prod
    (f := fun _ x => cexp (((inner ℝ x ((Real.sqrt r)⁻¹ • t) : ℝ) : ℂ) * I))]
  simp only [← charFun_apply, gaussVec, charFun_stdGaussian, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.exp_nat_mul]
  congr 1
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  push_cast
  rw [mul_pow, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr'.le]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  push_cast
  field_simp

lemma decouple {n j : ℕ} (hj : 1 ≤ j) (A : Tensor ℝ j (fun _ => n)) (q : ℝ) (hq : 1 ≤ q) :
    eLpNorm (fun x : Vec n => ∑ k, (A k : ℂ) * hermiteTensor n j x k) (ENNReal.ofReal q)
        (gaussVec n) ≤
      ENNReal.ofReal ((j : ℝ) ^ ((j : ℝ) / 2)) *
        eLpNorm (evalT A) (ENNReal.ofReal q) (slotLaw fun _ => n) := by
  have hmp : MeasurePreserving (fun X : Fin j → Vec n => (Real.sqrt j)⁻¹ • ∑ i, X i)
      (Measure.pi fun _ => gaussVec n) (gaussVec n) := ⟨by fun_prop, map_sum_eq n j hj⟩
  rw [← eLpNorm_comp_measurePreserving (aesm_herm _) hmp]
  exact (lemma_6_5 n j hj).2.1 A q hq

/-- The case `N = 0` or (`L = 0` and `c ≥ 1`): the chaos vanishes. -/
lemma mixedChaos_trivial {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ) (hj : 1 ≤ m + c)
    (h : N = 0 ∨ (‖L‖ = 0 ∧ 1 ≤ c)) (G : Mat N) (g : Vec D) : mixedChaos φ L m c G g = 0 := by
  unfold mixedChaos
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h with h | ⟨hL, hc⟩
  · subst h
    exact (i ⟨0, by omega⟩).elim0
  · have hL0 : L = 0 := norm_eq_zero.1 hL
    have : linPowHermite L c g (fun t => i (Fin.natAdd (2 * m) t)) = 0 := by
      unfold linPowHermite
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.prod_eq_zero (i := ⟨0, by omega⟩) (Finset.mem_univ _)]
      · simp
      · simp [linEntry, hL0]
    rw [this, mul_zero]

/-! ### The Hermite identity -/

lemma wick_perm (N r : ℕ) (φ : Vec N → ℝ) (τ : Equiv.Perm (Fin r)) (i : Fin r → Fin N) :
    wick N r φ (i ∘ τ) = wick N r φ i := by
  unfold wick
  congr 1
  funext q
  exact Equiv.prod_comp τ (fun j => ((q.1 (i j) : ℂ) + I * (q.2 (i j) : ℂ)))

/-- Extend a permutation of the first `2m` slots by the identity. -/
def extPerm (m c : ℕ) (σ : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin (2 * m + c)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin c))).trans finSumFinEquiv)

lemma extPerm_castAdd (m c : ℕ) (σ : Equiv.Perm (Fin (2 * m))) (t : Fin (2 * m)) :
    extPerm m c σ (Fin.castAdd c t) = Fin.castAdd c (σ t) := by
  simp [extPerm]

lemma extPerm_natAdd (m c : ℕ) (σ : Equiv.Perm (Fin (2 * m))) (t : Fin c) :
    extPerm m c σ (Fin.natAdd (2 * m) t) = Fin.natAdd (2 * m) t := by
  simp [extPerm]

lemma drop_Jsym {N m c : ℕ} (W : (Fin (2 * m + c) → Fin N) → ℂ)
    (hW : ∀ (τ : Equiv.Perm (Fin (2 * m + c))) i, W (i ∘ τ) = W i)
    (T : (Fin m → Fin N × Fin N) → ℂ) (V : (Fin c → Fin N) → ℂ) :
    ∑ i : Fin (2 * m + c) → Fin N, W i * Jsym N m T (fun t => i (Fin.castAdd c t)) *
        V (fun t => i (Fin.natAdd (2 * m) t)) =
      ∑ i : Fin (2 * m + c) → Fin N, W i * T (pairIdx (fun t => i (Fin.castAdd c t))) *
        V (fun t => i (Fin.natAdd (2 * m) t)) := by
  have key : ∀ σ : Equiv.Perm (Fin (2 * m)),
      ∑ i : Fin (2 * m + c) → Fin N, W i * T (pairIdx ((fun t => i (Fin.castAdd c t)) ∘ σ)) *
        V (fun t => i (Fin.natAdd (2 * m) t)) =
      ∑ i : Fin (2 * m + c) → Fin N, W i * T (pairIdx (fun t => i (Fin.castAdd c t))) *
        V (fun t => i (Fin.natAdd (2 * m) t)) := by
    intro σ
    set τ := extPerm m c σ
    rw [← Equiv.sum_comp (Equiv.arrowCongr τ (Equiv.refl (Fin N)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∀ t, (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) (Fin.castAdd c (σ t)) =
        i (Fin.castAdd c t) := by
      intro t
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
      congr 1
      rw [Equiv.symm_apply_eq]
      exact (extPerm_castAdd m c σ t).symm
    have e2 : ∀ t, (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) (Fin.natAdd (2 * m) t) =
        i (Fin.natAdd (2 * m) t) := by
      intro t
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
      congr 1
      rw [Equiv.symm_apply_eq]
      exact (extPerm_natAdd m c σ t).symm
    have e3 : W (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) = W i := by
      have : (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) = i ∘ τ.symm := by
        funext b; simp [Equiv.arrowCongr_apply]
      rw [this, hW]
    have e1' : ((fun t => (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) (Fin.castAdd c t)) ∘ σ) =
        fun t => i (Fin.castAdd c t) := funext fun t => e1 t
    simp only [e2, e3]
    rw [e1']
  unfold Jsym
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key' : ∀ σ : Equiv.Perm (Fin (2 * m)),
      ∑ i : Fin (2 * m + c) → Fin N, W i * ((((2 * m).factorial : ℕ) : ℂ)⁻¹ *
        T (pairIdx ((fun t => i (Fin.castAdd c t)) ∘ σ))) * V (fun t => i (Fin.natAdd (2 * m) t)) =
      (((2 * m).factorial : ℕ) : ℂ)⁻¹ * ∑ i : Fin (2 * m + c) → Fin N, W i *
        T (pairIdx (fun t => i (Fin.castAdd c t))) * V (fun t => i (Fin.natAdd (2 * m) t)) := by
    intro σ
    rw [← key σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [key']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_pos _).ne'), one_mul]

lemma sym_entry (N D : ℕ) (x z : Vec (N * N + D)) (a b : Fin N) :
    ((symOfRaw N (rawOf x) a b : ℝ) : ℂ) + I * ((symOfRaw N (rawOf z) a b : ℝ) : ℂ) =
      symC N (fun a' b' => wv x z (rawI N D (a', b'))) a b := by
  unfold symOfRaw symC rawOf wv
  split_ifs <;> push_cast <;> ring

lemma sum_Smat (N D : ℕ) (e : Fin N × Fin N) (w : Fin (N * N + D) → ℂ) :
    ∑ κ, Smat N D e κ * w κ = symC N (fun a b => w (rawI N D (a, b))) e.1 e.2 := by
  rw [Fin.sum_univ_add]
  simp only [Smat, Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]
  unfold symC rawI
  split_ifs <;> simp [mul_ite, ite_mul, Finset.sum_ite_eq]

lemma sum_Lvec {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (i : Fin N) (w : Fin (N * N + D) → ℂ) :
    ∑ κ, Lvec L i κ * w κ = ∑ d, linEntry L i d * w (vecI N D d) := by
  rw [Fin.sum_univ_add]
  simp [Lvec, vecI]

/-- The polynomial identity behind the Hermite identity. -/
lemma poly_identity {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (w : Fin (N * N + D) → ℂ) :
    ∑ k, Acoef φ L m c k * ∏ t, w (k t) =
      ∑ i : Fin (2 * m + c) → Fin N, wick N (2 * m + c) φ i *
        ((∏ s : Fin m, symC N (fun a b => w (rawI N D (a, b)))
            (pairIdx (fun t => i (Fin.castAdd c t)) s).1
            (pairIdx (fun t => i (Fin.castAdd c t)) s).2) *
          ∏ s : Fin c, ∑ d, linEntry L (i (Fin.natAdd (2 * m) s)) d * w (vecI N D d)) := by
  simp only [Acoef, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t κ => Mk L m c t (piK m c t i) κ * w κ), Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    have h1 : ((Fin.castAdd c s : Fin (m + c)) : ℕ) < m := by simp
    simp only [Mk, h1, if_true, piK, ↓reduceDIte, sum_Smat]
    rfl
  · refine Finset.prod_congr rfl fun s _ => ?_
    have h1 : ¬ ((Fin.natAdd m s : Fin (m + c)) : ℕ) < m := by simp
    simp only [Mk, h1, piK, ↓reduceDIte, ↓reduceIte, sum_Lvec]
    have h2 : (⟨(Fin.natAdd m s : ℕ) + m, by omega⟩ : Fin (2 * m + c)) = Fin.natAdd (2 * m) s := by
      ext; simp; omega
    rw [h2]

lemma herm_identity {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (x : Vec (N * N + D)) :
    mixedChaos φ L m c (Psi N D x).1 (Psi N D x).2 =
      ∑ k, Acoef φ L m c k * hermiteTensor (N * N + D) (m + c) x k := by
  set W := wick N (2 * m + c) φ
  -- the integrand
  set Fz : (Fin (2 * m + c) → Fin N) → (Fin c → Fin D) → Vec (N * N + D) → ℂ := fun i a z =>
    (∏ s : Fin m, symC N (fun a' b' => wv x z (rawI N D (a', b')))
        (pairIdx (fun t => i (Fin.castAdd c t)) s).1
        (pairIdx (fun t => i (Fin.castAdd c t)) s).2) *
      ∏ t, wv x z (vecI N D (a t)) with hFz
  have hFint : ∀ i a, Integrable (Fz i a) (gaussVec (N * N + D)) := by
    intro i a
    refine AllLp.integrable ?_
    exact (AllLp.prod _ fun s _ => allLp_symC N D x _ _).mul
      (AllLp.prod _ fun t _ => allLp_wv x _)
  -- product of the two Gaussian integrals
  have hprod : ∀ i a, goeHermiteTensor N m (Psi N D x).1
        (pairIdx (fun t => i (Fin.castAdd c t))) * hermiteTensor D c (Psi N D x).2 a =
      ∫ z, Fz i a z ∂(gaussVec (N * N + D)) := by
    intro i a
    set e := pairIdx (fun t => i (Fin.castAdd c t))
    unfold goeHermiteTensor hermiteTensor
    rw [← integral_prod_mul (μ := goe N) (ν := gaussVec D)
      (fun G' : Mat N => ∏ t, ((((Psi N D x).1 (e t).1 (e t).2 : ℝ) : ℂ) +
        I * ((G' (e t).1 (e t).2 : ℝ) : ℂ)))
      (fun g' : Vec D => ∏ t, (((((Psi N D x).2 (a t)) : ℝ) : ℂ) + I * ((g' (a t) : ℝ) : ℂ)))]
    rw [← law N D, integral_map (measurable_Psi N D).aemeasurable]
    · refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [hFz]
      congr 1
      · refine Finset.prod_congr rfl fun s _ => ?_
        exact sym_entry N D x z _ _
    · refine Measurable.aestronglyMeasurable ?_
      refine (Finset.measurable_prod _ fun t _ => ?_).mul (Finset.measurable_prod _ fun t _ => ?_)
      · exact measurable_const.add (measurable_const.mul (Complex.measurable_ofReal.comp
          ((measurable_entry N _ _).comp measurable_fst)))
      · have : Measurable fun p : Mat N × Vec D => p.2 (a t) :=
          (by fun_prop : Measurable fun v : Vec D => v (a t)).comp measurable_snd
        exact measurable_const.add (measurable_const.mul (Complex.measurable_ofReal.comp this))
  -- left side
  have hL : mixedChaos φ L m c (Psi N D x).1 (Psi N D x).2 =
      ∫ z, ∑ i : Fin (2 * m + c) → Fin N, ∑ a : Fin c → Fin D,
        W i * (∏ t, linEntry L (i (Fin.natAdd (2 * m) t)) (a t)) * Fz i a z ∂(gaussVec (N * N + D)) := by
    unfold mixedChaos
    rw [drop_Jsym W (fun τ i => wick_perm N _ φ τ i)]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
      (hFint i a).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun a _ => (hFint i a).const_mul _]
    unfold linPowHermite
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, ← hprod i a]
    ring
  -- right side
  have hR : ∑ k, Acoef φ L m c k * hermiteTensor (N * N + D) (m + c) x k =
      ∫ z, ∑ k, Acoef φ L m c k * ∏ t, wv x z (k t) ∂(gaussVec (N * N + D)) := by
    rw [integral_finsetSum _ fun k _ => (AllLp.integrable
      (AllLp.prod _ fun t _ => allLp_wv x _)).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    rfl
  rw [hL, hR]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [poly_identity φ L m c (wv x z)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hFz]
  rw [Fintype.prod_sum (fun (s : Fin c) (d : Fin D) =>
    linEntry L (i (Fin.natAdd (2 * m) s)) d * wv x z (vecI N D d)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-! ### Partition norms: helpers -/

lemma pn_L_apply {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (w : EuclideanSpace ℂ (Fin D)) (i : Fin N) :
    L w i = ∑ d, linEntry L i d * w d := by
  have hw : w = ∑ d, w d • EuclideanSpace.single d (1 : ℂ) := by
    ext d'
    simp [Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul, linEntry, mul_comm]

lemma pn_Lvec_bound {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (v : Fin (N * N + D) → ℂ) :
    ∑ x : Fin N × Fin N, ‖∑ κ, (if x.1 = x.2 then Lvec L x.1 κ else 0) * v κ‖ ^ 2 ≤
      ‖L‖ ^ 2 * ∑ κ, ‖v κ‖ ^ 2 := by
  set w : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 (fun d => v (Fin.natAdd (N * N) d)) with hw
  have h1 : ∀ i : Fin N, ∑ κ, Lvec L i κ * v κ = L w i := by
    intro i
    rw [pn_L_apply, Fin.sum_univ_add]
    simp [Lvec, hw]
  have h2 : ∑ x : Fin N × Fin N, ‖∑ κ, (if x.1 = x.2 then Lvec L x.1 κ else 0) * v κ‖ ^ 2 =
      ∑ i, ‖L w i‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp [h1]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have h3 : ∑ i, ‖L w i‖ ^ 2 = ‖L w‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
  have h4 : ‖w‖ ^ 2 ≤ ∑ κ, ‖v κ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add (fun κ => ‖v κ‖ ^ 2)]
    simp only [hw]
    have : 0 ≤ ∑ p : Fin (N * N), ‖v (Fin.castAdd D p)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    simp
    linarith
  rw [h2, h3]
  calc ‖L w‖ ^ 2 ≤ (‖L‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm w) 2
    _ = ‖L‖ ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

lemma pn_Smat_sum (N D : ℕ) (x : Fin N × Fin N) (v : Fin (N * N + D) → ℂ) :
    ∑ κ, Smat N D x κ * v κ = symC N (fun a b => v (rawI N D (a, b))) x.1 x.2 := by
  rw [Fin.sum_univ_add]
  by_cases h1 : x.1 = x.2
  · simp [Smat, symC, h1, rawI]
  · by_cases h2 : x.1 < x.2
    · simp [Smat, symC, h1, h2, rawI]
    · simp [Smat, symC, h1, h2, rawI]

lemma pn_symC_sq (N : ℕ) (u : Fin N → Fin N → ℂ) (a b : Fin N) :
    ‖symC N u a b‖ ^ 2 ≤ 2 * (‖u a b‖ ^ 2 + ‖u b a‖ ^ 2) := by
  unfold symC
  have h0 := sq_nonneg ‖u a b‖
  have h0' := sq_nonneg ‖u b a‖
  split_ifs with h1 h2
  · subst h1
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num)]
    linarith
  · linarith
  · linarith

lemma pn_Smat_bound (N D : ℕ) (v : Fin (N * N + D) → ℂ) :
    ∑ x : Fin N × Fin N, ‖∑ κ, Smat N D x κ * v κ‖ ^ 2 ≤ 2 ^ 2 * ∑ κ, ‖v κ‖ ^ 2 := by
  set u : Fin N → Fin N → ℂ := fun a b => v (rawI N D (a, b)) with hu
  simp_rw [pn_Smat_sum]
  have hS : ∑ x : Fin N × Fin N, ‖u x.1 x.2‖ ^ 2 ≤ ∑ κ, ‖v κ‖ ^ 2 := by
    rw [Fin.sum_univ_add (fun κ => ‖v κ‖ ^ 2)]
    have : ∑ x : Fin N × Fin N, ‖u x.1 x.2‖ ^ 2 = ∑ p : Fin (N * N), ‖v (Fin.castAdd D p)‖ ^ 2 := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      rfl
    rw [this]
    have : 0 ≤ ∑ d : Fin D, ‖v (Fin.natAdd (N * N) d)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hT : ∑ x : Fin N × Fin N, ‖u x.2 x.1‖ ^ 2 = ∑ x : Fin N × Fin N, ‖u x.1 x.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ x : Fin N × Fin N, ‖symC N u x.1 x.2‖ ^ 2
      ≤ ∑ x : Fin N × Fin N, 2 * (‖u x.1 x.2‖ ^ 2 + ‖u x.2 x.1‖ ^ 2) :=
        Finset.sum_le_sum fun x _ => pn_symC_sq N u x.1 x.2
    _ = 2 * (∑ x : Fin N × Fin N, ‖u x.1 x.2‖ ^ 2 + ∑ x : Fin N × Fin N, ‖u x.2 x.1‖ ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by rw [hT]; linarith

lemma pn_sum_cons {β R : Type*} [Fintype β] [AddCommMonoid R] {k : ℕ}
    (f : (Fin (k + 1) → β) → R) :
    ∑ κ, f κ = ∑ b, ∑ κ' : Fin k → β, f (Fin.cons b κ') := by
  rw [← Fintype.sum_prod_type' (f := fun b κ' => f (Fin.cons b κ'))]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ (fun p => rfl)).symm

/-- Slotwise operator bound on `Fin k`. -/
lemma pn_slot_fin {X β : Type*} [Fintype X] [Fintype β] :
    ∀ (k : ℕ) (M : Fin k → X → β → ℂ) (C : Fin k → ℝ), (∀ a, 0 ≤ C a) →
    (∀ a (v : β → ℂ), ∑ x, ‖∑ κ, M a x κ * v κ‖ ^ 2 ≤ C a ^ 2 * ∑ κ, ‖v κ‖ ^ 2) →
    ∀ y : (Fin k → β) → ℂ,
      ∑ x : Fin k → X, ‖∑ κ : Fin k → β, (∏ a, M a (x a) (κ a)) * y κ‖ ^ 2 ≤
        (∏ a, C a) ^ 2 * ∑ κ, ‖y κ‖ ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro M C _ _ y
    simp
  | succ k ih =>
    intro M C hC hM y
    set Z : β → (Fin k → X) → ℂ := fun b x' => ∑ κ' : Fin k → β,
      (∏ a, M a.succ (x' a) (κ' a)) * y (Fin.cons b κ') with hZ
    have hF : ∀ x : Fin (k + 1) → X,
        ∑ κ : Fin (k + 1) → β, (∏ a, M a (x a) (κ a)) * y κ =
          ∑ b, M 0 (x 0) b * Z b (Fin.tail x) := by
      intro x
      rw [pn_sum_cons]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ' _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
      ring
    have hIH : ∀ b, ∑ x' : Fin k → X, ‖Z b x'‖ ^ 2 ≤
        (∏ a : Fin k, C a.succ) ^ 2 * ∑ κ' : Fin k → β, ‖y (Fin.cons b κ')‖ ^ 2 :=
      fun b => ih (fun a => M a.succ) (fun a => C a.succ) (fun a => hC _)
        (fun a v => hM _ v) (fun κ' => y (Fin.cons b κ'))
    calc ∑ x : Fin (k + 1) → X, ‖∑ κ : Fin (k + 1) → β, (∏ a, M a (x a) (κ a)) * y κ‖ ^ 2
        = ∑ x0, ∑ x' : Fin k → X, ‖∑ b, M 0 x0 b * Z b x'‖ ^ 2 := by
          rw [pn_sum_cons]
          refine Finset.sum_congr rfl fun x0 _ => Finset.sum_congr rfl fun x' _ => ?_
          rw [hF]
          simp only [Fin.cons_zero, Fin.tail_cons]
      _ = ∑ x' : Fin k → X, ∑ x0, ‖∑ b, M 0 x0 b * Z b x'‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ x' : Fin k → X, C 0 ^ 2 * ∑ b, ‖Z b x'‖ ^ 2 :=
          Finset.sum_le_sum fun x' _ => hM 0 (fun b => Z b x')
      _ = C 0 ^ 2 * ∑ b, ∑ x' : Fin k → X, ‖Z b x'‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ C 0 ^ 2 * ∑ b, (∏ a : Fin k, C a.succ) ^ 2 *
            ∑ κ' : Fin k → β, ‖y (Fin.cons b κ')‖ ^ 2 := by
          gcongr with b
          exact hIH b
      _ = (∏ a, C a) ^ 2 * ∑ κ, ‖y κ‖ ^ 2 := by
          rw [Fin.prod_univ_succ, pn_sum_cons (fun κ => ‖y κ‖ ^ 2), ← Finset.mul_sum]
          ring

/-- Slotwise operator bound for a finite type of slots. -/
lemma pn_slot {ι X β : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype β]
    (M : ι → X → β → ℂ) (C : ι → ℝ) (hC : ∀ a, 0 ≤ C a)
    (hM : ∀ a (v : β → ℂ), ∑ x, ‖∑ κ, M a x κ * v κ‖ ^ 2 ≤ C a ^ 2 * ∑ κ, ‖v κ‖ ^ 2)
    (y : (ι → β) → ℂ) :
    ∑ x : ι → X, ‖∑ κ : ι → β, (∏ a, M a (x a) (κ a)) * y κ‖ ^ 2 ≤
      (∏ a, C a) ^ 2 * ∑ κ, ‖y κ‖ ^ 2 := by
  set e := Fintype.equivFin ι
  set k := Fintype.card ι
  have h := pn_slot_fin k (fun t => M (e.symm t)) (fun t => C (e.symm t)) (fun _ => hC _)
    (fun _ v => hM _ v) (fun κ' => y (fun a => κ' (e a)))
  let EX : (Fin k → X) ≃ (ι → X) := e.symm.arrowCongr (Equiv.refl _)
  let EB : (Fin k → β) ≃ (ι → β) := e.symm.arrowCongr (Equiv.refl _)
  have hEX : ∀ x', EX x' = fun a => x' (e a) := fun x' => by
    funext a; simp [EX, Equiv.arrowCongr_apply]
  have hEB : ∀ κ', EB κ' = fun a => κ' (e a) := fun κ' => by
    funext a; simp [EB, Equiv.arrowCongr_apply]
  have hprodC : ∏ t, C (e.symm t) = ∏ a, C a := Equiv.prod_comp e.symm C
  rw [hprodC] at h
  convert h using 2
  · rw [← Equiv.sum_comp EX]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Equiv.sum_comp EB]
    congr 2
    refine Finset.sum_congr rfl fun κ' _ => ?_
    rw [hEX, hEB]
    congr 1
    exact (Equiv.prod_comp e.symm (fun a => M a (x' (e a)) (κ' (e a)))).symm.trans
      (by simp)
  · rw [← Equiv.sum_comp EB]
    refine Finset.sum_congr rfl fun κ' _ => ?_
    rw [hEB]


/-! ### Generic contraction of the slots -/

lemma pn_sum_prod_parts {k : ℕ} {β R : Type*} [Fintype β] [CommSemiring R]
    (J : Finpartition (Finset.univ : Finset (Fin k)))
    (F : (g : Finset (Fin k)) → ((a : g) → β) → R) :
    ∑ x : Fin k → β, ∏ g ∈ J.parts, F g (fun a => x a) =
      ∏ g ∈ J.parts, ∑ j : (a : g) → β, F g j := by
  classical
  rw [← Finset.prod_coe_sort J.parts]
  simp_rw [← Finset.prod_coe_sort J.parts (fun g => F g _)]
  rw [Fintype.prod_sum (fun (g : J.parts) (j : (a : g.1) → β) => F g j)]
  let e : (Fin k → β) ≃ ((g : J.parts) → (a : g.1) → β) :=
    { toFun := fun x g a => x a
      invFun := fun φ a => φ ⟨J.part a, J.part_mem.2 (Finset.mem_univ a)⟩
        ⟨a, J.mem_part_self.2 (Finset.mem_univ a)⟩
      left_inv := fun x => rfl
      right_inv := by
        intro φ
        funext g a
        have key : ∀ (g1 g2 : J.parts) (_ : g1 = g2) (b : Fin k) (h1 : b ∈ g1.1) (h2 : b ∈ g2.1),
            φ g1 ⟨b, h1⟩ = φ g2 ⟨b, h2⟩ := by
          rintro g1 _ rfl b h1 h2; rfl
        exact key _ _ (Subtype.ext (J.part_eq_of_mem g.2 a.2)) _ _ _ }
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

lemma pn_prod_parts {k : ℕ} {R : Type*} [CommMonoid R]
    (J : Finpartition (Finset.univ : Finset (Fin k))) (f : Fin k → R) :
    ∏ i, f i = ∏ g ∈ J.parts, ∏ a : g, f a := by
  classical
  conv_lhs => rw [← J.biUnion_parts]
  rw [Finset.prod_biUnion J.disjoint]
  refine Finset.prod_congr rfl fun g _ => ?_
  exact (Finset.prod_coe_sort g f).symm

lemma pn_norm_le_one_of_sum {α : Type*} [Fintype α] {𝕜 : Type} [RCLike 𝕜] (y : α → 𝕜)
    (h : ∑ i, ‖y i‖ ^ 2 ≤ 1) (i : α) : ‖y i‖ ≤ 1 := by
  have : ‖y i‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

lemma pn_partNorm_bdd {r : ℕ} {Nr : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜] (A : Tensor 𝕜 r Nr)
    (J : Finset (Finset (Fin r))) :
    BddAbove {t : ℝ | ∃ y : (g : Finset (Fin r)) → ((a : g) → Fin (Nr a)) → 𝕜,
      (∀ g ∈ J, ∑ i, ‖y g i‖ ^ 2 ≤ 1) ∧
        t = ‖∑ idx, A idx * ∏ g ∈ J, y g (fun a => idx a)‖} := by
  refine ⟨∑ idx, ‖A idx‖, ?_⟩
  rintro t ⟨y, hy, rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => ?_)
  rw [norm_mul, norm_prod]
  have : ∏ g ∈ J, ‖y g (fun a => idx a)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _)
      (fun g hg => pn_norm_le_one_of_sum _ (hy g hg) _)
  exact mul_le_of_le_one_right (norm_nonneg _) this

/-- The blocks of `M_r` owned by a block of `A`. -/
def pn_phi {r j : ℕ} (own : Fin r → Fin j) (g : Finset (Fin j)) : Finset (Fin r) :=
  Finset.univ.filter (fun b => own b ∈ g)

lemma pn_mem_phi {r j : ℕ} (own : Fin r → Fin j) (g : Finset (Fin j)) (b : Fin r) :
    b ∈ pn_phi own g ↔ own b ∈ g := by simp [pn_phi]

lemma pn_image_phi {r j : ℕ} (own : Fin r → Fin j) (hown : Function.Surjective own)
    (g : Finset (Fin j)) : (pn_phi own g).image own = g := by
  ext t
  simp only [Finset.mem_image, pn_mem_phi]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact hb
  · intro ht
    obtain ⟨b, rfl⟩ := hown t
    exact ⟨b, ht, rfl⟩

lemma pn_phi_inj {r j : ℕ} (own : Fin r → Fin j) (hown : Function.Surjective own) :
    Function.Injective (pn_phi own) := by
  intro g1 g2 h
  rw [← pn_image_phi own hown g1, ← pn_image_phi own hown g2, h]

/-- The partition `Ĵ` of the slots of `M_r`. -/
def pn_hatJ {r j : ℕ} (own : Fin r → Fin j) (hown : Function.Surjective own)
    (Q : Finpartition (Finset.univ : Finset (Fin j))) :
    Finpartition (Finset.univ : Finset (Fin r)) where
  parts := Q.parts.image (pn_phi own)
  supIndep := by
    classical
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro h1 hh1 h2 hh2 hne
    obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.1 hh1
    obtain ⟨g2, hg2, rfl⟩ := Finset.mem_image.1 hh2
    have hne' : g1 ≠ g2 := fun h => hne (by rw [h])
    have hd : Disjoint g1 g2 := Q.disjoint hg1 hg2 hne'
    simp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    rw [pn_mem_phi] at hb1 hb2
    exact Finset.disjoint_left.1 hd hb1 hb2
  sup_parts := by
    classical
    apply Finset.eq_univ_of_forall
    intro b
    rw [Finset.mem_sup]
    obtain ⟨g, hg, hb⟩ := Q.exists_mem (Finset.mem_univ (own b))
    exact ⟨pn_phi own g, Finset.mem_image_of_mem _ hg, by simpa [pn_mem_phi] using hb⟩
  bot_notMem := by
    intro hbot
    obtain ⟨g, hg, hφ⟩ := Finset.mem_image.1 hbot
    obtain ⟨t, ht⟩ := Q.nonempty_of_mem_parts hg
    obtain ⟨b, rfl⟩ := hown t
    have : b ∈ pn_phi own g := (pn_mem_phi own g b).2 ht
    rw [hφ] at this
    simp at this

lemma pn_hatJ_parts {r j : ℕ} (own : Fin r → Fin j) (hown : Function.Surjective own)
    (Q : Finpartition (Finset.univ : Finset (Fin j))) :
    (pn_hatJ own hown Q).parts = Q.parts.image (pn_phi own) := rfl

lemma pn_hatJ_card {r j : ℕ} (own : Fin r → Fin j) (hown : Function.Surjective own)
    (Q : Finpartition (Finset.univ : Finset (Fin j))) :
    (pn_hatJ own hown Q).parts.card = Q.parts.card := by
  rw [pn_hatJ_parts]
  exact Finset.card_image_of_injective _ (pn_phi_inj own hown)


/-- Generic contraction bound for partition norms. -/
lemma pn_contract {r j n N : ℕ} {X : Type*} [Fintype X] (W : (Fin r → Fin N) → ℂ)
    (own : Fin r → Fin j) (hown : Function.Surjective own)
    (π : Fin j → (Fin r → Fin N) → X) (M : Fin j → X → Fin n → ℂ) (C : Fin j → ℝ)
    (hC : ∀ t, 0 < C t)
    (H1 : ∀ t (i i' : Fin r → Fin N), (∀ b, own b = t → i b = i' b) → π t i = π t i')
    (H2 : ∀ t (i i' : Fin r → Fin N), π t i = π t i' → ∀ b, own b = t → i b = i' b)
    (H4 : ∀ t (v : Fin n → ℂ), ∑ x, ‖∑ κ, M t x κ * v κ‖ ^ 2 ≤ C t ^ 2 * ∑ κ, ‖v κ‖ ^ 2)
    (hN : 0 < N) (Q : Finpartition (Finset.univ : Finset (Fin j))) :
    partNorm (fun k : Fin j → Fin n => ∑ i : Fin r → Fin N, W i * ∏ t, M t (π t i) (k t) :
        Tensor ℂ j (fun _ => n)) Q.parts ≤
      (∏ t, C t) * partNorm (W : Tensor ℂ r (fun _ => N)) (pn_hatJ own hown Q).parts := by
  classical
  unfold partNorm
  refine csSup_le ⟨_, fun _ _ => 0, by simp, rfl⟩ ?_
  rintro t ⟨y, hy, rfl⟩
  set Y : Finset (Fin j) → (Fin r → Fin N) → ℂ := fun g i =>
    ∑ κ : (a : g) → Fin n, (∏ a : g, M a (π a i) (κ a)) * y g κ with hYdef
  -- step 1: factor along the blocks
  have h1 : ∑ k : Fin j → Fin n, (∑ i : Fin r → Fin N, W i * ∏ t, M t (π t i) (k t)) *
      ∏ g ∈ Q.parts, y g (fun a => k a) = ∑ i, W i * ∏ g ∈ Q.parts, Y g i := by
    calc _ = ∑ i : Fin r → Fin N, W i * ∑ k : Fin j → Fin n,
          (∏ t, M t (π t i) (k t)) * ∏ g ∈ Q.parts, y g (fun a => k a) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp_rw [pn_prod_parts Q (fun t => M t (π t i) _), ← Finset.prod_mul_distrib]
          exact pn_sum_prod_parts Q (fun g κ => (∏ a : g, M a (π a i) (κ a)) * y g κ)
  -- the test tensors on `Ĵ`
  set d0 : Fin N := ⟨0, hN⟩
  set ext : (h : Finset (Fin r)) → ((b : h) → Fin N) → Fin r → Fin N :=
    fun h i' b => if hb : b ∈ h then i' ⟨b, hb⟩ else d0 with hext
  set cc : Finset (Fin r) → ℝ := fun h => ∏ a ∈ h.image own, C a with hcc
  set yh : (h : Finset (Fin r)) → ((b : h) → Fin N) → ℂ :=
    fun h i' => ((cc h : ℝ) : ℂ)⁻¹ * Y (h.image own) (ext h i') with hyh
  have hcc_phi : ∀ g, cc (pn_phi own g) = ∏ a ∈ g, C a := fun g => by
    simp only [hcc, pn_image_phi own hown]
  have hcpos : ∀ g : Finset (Fin j), 0 < ∏ a ∈ g, C a :=
    fun g => Finset.prod_pos fun a _ => hC a
  have hY : ∀ g (i : Fin r → Fin N), Y g (ext (pn_phi own g) (fun b => i b)) = Y g i := by
    intro g i
    simp only [hYdef]
    refine Finset.sum_congr rfl fun κ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [H1 a (ext (pn_phi own g) (fun b => i b)) i]
    intro b hb
    have hb' : b ∈ pn_phi own g := (pn_mem_phi own g b).2 (by rw [hb]; exact a.2)
    simp [hext, hb']
  -- step 2: products
  have h2 : ∀ i : Fin r → Fin N, ∏ g ∈ Q.parts, Y g i =
      ((∏ t, C t : ℝ) : ℂ) * ∏ h ∈ (pn_hatJ own hown Q).parts, yh h (fun b => i b) := by
    intro i
    rw [pn_hatJ_parts, Finset.prod_image (fun g1 _ g2 _ h => pn_phi_inj own hown h)]
    have e : ∀ g, yh (pn_phi own g) (fun b => i b) = ((∏ a ∈ g, C a : ℝ) : ℂ)⁻¹ * Y g i := by
      intro g
      simp only [hyh]
      rw [hcc_phi, pn_image_phi own hown, hY]
    simp_rw [e, Finset.prod_mul_distrib]
    have hprod : ∏ t, C t = ∏ g ∈ Q.parts, ∏ a ∈ g, C a := by
      rw [pn_prod_parts Q C]
      exact Finset.prod_congr rfl fun g _ => Finset.prod_coe_sort g C
    have hne : ((∏ g ∈ Q.parts, ∏ a ∈ g, C a : ℝ) : ℂ) ≠ 0 := by
      have : 0 < ∏ g ∈ Q.parts, ∏ a ∈ g, C a := Finset.prod_pos fun g _ => hcpos g
      exact_mod_cast this.ne'
    have hone : ((∏ t, C t : ℝ) : ℂ) * ∏ g ∈ Q.parts, ((∏ a ∈ g, C a : ℝ) : ℂ)⁻¹ = 1 := by
      rw [Finset.prod_inv_distrib, ← Complex.ofReal_prod, hprod, mul_inv_cancel₀ hne]
    rw [← mul_assoc, hone, one_mul]
  -- step 3: admissibility
  have h3 : ∀ h ∈ (pn_hatJ own hown Q).parts, ∑ i', ‖yh h i'‖ ^ 2 ≤ 1 := by
    intro h hh
    rw [pn_hatJ_parts] at hh
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hh
    set c := ∏ a ∈ g, C a with hc
    have hc0 : 0 < c := hcpos g
    set F : (g → X) → ℂ := fun x => ∑ κ : (a : g) → Fin n, (∏ a : g, M a (x a) (κ a)) * y g κ
      with hF
    set Xm : ((b : pn_phi own g) → Fin N) → (g → X) :=
      fun i' a => π a (ext (pn_phi own g) i') with hXm
    have hXinj : Function.Injective Xm := by
      intro i1 i2 heq
      funext b
      have hb' : own b.1 ∈ g := (pn_mem_phi own g b.1).1 b.2
      have := H2 (own b.1) _ _ (congrFun heq ⟨own b.1, hb'⟩) b.1 rfl
      simpa [hext, b.2] using this
    have hyhF : ∀ i', yh (pn_phi own g) i' = ((c : ℝ) : ℂ)⁻¹ * F (Xm i') := by
      intro i'
      simp only [hyh]
      rw [hcc_phi, pn_image_phi own hown]
    have hslot := pn_slot (fun a : g => M a) (fun a : g => C a) (fun a => (hC a).le)
      (fun a v => H4 a v) (y g)
    have hyg : ∑ κ, ‖y g κ‖ ^ 2 ≤ 1 := hy g hg
    have hprodc : ∏ a : g, C a = c := Finset.prod_coe_sort g C
    rw [hprodc] at hslot
    have hsub : ∑ i', ‖F (Xm i')‖ ^ 2 ≤ ∑ x, ‖F x‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun x => ‖F x‖ ^ 2) (fun a _ b _ h => hXinj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => by positivity)
    have hcn : ‖((c : ℝ) : ℂ)⁻¹‖ ^ 2 = (c ^ 2)⁻¹ := by
      rw [norm_inv, inv_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc ∑ i', ‖yh (pn_phi own g) i'‖ ^ 2 = (c ^ 2)⁻¹ * ∑ i', ‖F (Xm i')‖ ^ 2 := by
          simp_rw [hyhF, norm_mul, mul_pow, hcn, Finset.mul_sum]
      _ ≤ (c ^ 2)⁻¹ * (c ^ 2 * 1) := by
          gcongr
          exact hsub.trans (hslot.trans (mul_le_mul_of_nonneg_left hyg (by positivity)))
      _ = 1 := by field_simp
  -- conclude
  have hmem : ‖∑ i : Fin r → Fin N, W i * ∏ h ∈ (pn_hatJ own hown Q).parts, yh h (fun b => i b)‖ ∈
      {t : ℝ | ∃ y : (g : Finset (Fin r)) → ((a : g) → Fin N) → ℂ,
        (∀ g ∈ (pn_hatJ own hown Q).parts, ∑ i, ‖y g i‖ ^ 2 ≤ 1) ∧
          t = ‖∑ idx : Fin r → Fin N, W idx * ∏ g ∈ (pn_hatJ own hown Q).parts,
            y g (fun a => idx a)‖} := ⟨yh, h3, rfl⟩
  have hle := le_csSup (pn_partNorm_bdd (W : Tensor ℂ r (fun _ => N)) _) hmem
  rw [h1]
  simp_rw [h2]
  simp_rw [← mul_assoc, mul_comm (W _) ((∏ t, C t : ℝ) : ℂ), mul_assoc]
  rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun t _ => (hC t).le)]
  exact mul_le_mul_of_nonneg_left hle (Finset.prod_nonneg fun t _ => (hC t).le)

lemma pn_partNorm_nonneg {r : ℕ} {Nr : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜] (A : Tensor 𝕜 r Nr)
    (J : Finset (Finset (Fin r))) : 0 ≤ partNorm A J := by
  unfold partNorm
  apply Real.sSup_nonneg
  rintro t ⟨y, -, rfl⟩
  exact norm_nonneg _

/-! ### Instantiation for `A_L` -/

lemma pn_own_val {m c : ℕ} (b : Fin (2 * m + c)) :
    (own m c b).val = if b.val < 2 * m then b.val / 2 else b.val - m := by
  unfold own; split_ifs <;> rfl

lemma pn_own_surj (m c : ℕ) : Function.Surjective (own m c) := by
  intro t
  by_cases ht : t.val < m
  · refine ⟨⟨2 * t.val, by omega⟩, Fin.ext ?_⟩
    rw [pn_own_val]; dsimp only; split_ifs <;> omega
  · refine ⟨⟨t.val + m, by omega⟩, Fin.ext ?_⟩
    rw [pn_own_val]; dsimp only; split_ifs <;> omega

lemma pn_H1 {N m c : ℕ} (t : Fin (m + c)) (i i' : Fin (2 * m + c) → Fin N)
    (h : ∀ b, own m c b = t → i b = i' b) : piK m c t i = piK m c t i' := by
  unfold piK
  by_cases ht : t.val < m
  · rw [dif_pos ht, dif_pos ht]
    rw [h ⟨2 * t.val, by omega⟩ (Fin.ext (by rw [pn_own_val]; dsimp only; split_ifs <;> omega)),
      h ⟨2 * t.val + 1, by omega⟩ (Fin.ext (by rw [pn_own_val]; dsimp only; split_ifs <;> omega))]
  · rw [dif_neg ht, dif_neg ht]
    rw [h ⟨t.val + m, by omega⟩ (Fin.ext (by rw [pn_own_val]; dsimp only; split_ifs <;> omega))]

lemma pn_H2 {N m c : ℕ} (t : Fin (m + c)) (i i' : Fin (2 * m + c) → Fin N)
    (heq : piK m c t i = piK m c t i') (b : Fin (2 * m + c)) (hb : own m c b = t) :
    i b = i' b := by
  have hv : (own m c b).val = t.val := by rw [hb]
  rw [pn_own_val] at hv
  unfold piK at heq
  by_cases ht : t.val < m
  · rw [dif_pos ht, dif_pos ht] at heq
    obtain ⟨e1, e2⟩ := Prod.mk.inj heq
    have : b.val = 2 * t.val ∨ b.val = 2 * t.val + 1 := by split_ifs at hv <;> omega
    rcases this with h | h
    · have hb' : b = ⟨2 * t.val, by omega⟩ := Fin.ext h
      rw [hb']; exact e1
    · have hb' : b = ⟨2 * t.val + 1, by omega⟩ := Fin.ext h
      rw [hb']; exact e2
  · rw [dif_neg ht, dif_neg ht] at heq
    obtain ⟨e1, _⟩ := Prod.mk.inj heq
    have h : b.val = t.val + m := by split_ifs at hv <;> omega
    have hb' : b = ⟨t.val + m, by omega⟩ := Fin.ext h
    rw [hb']; exact e1

/-- The slot constants. -/
noncomputable def pn_C {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (m c : ℕ) (t : Fin (m + c)) : ℝ :=
  if t.val < m then 2 else ‖L‖

lemma pn_H4 {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (m c : ℕ) (t : Fin (m + c)) (v : Fin (N * N + D) → ℂ) :
    ∑ x, ‖∑ κ, Mk L m c t x κ * v κ‖ ^ 2 ≤ pn_C L m c t ^ 2 * ∑ κ, ‖v κ‖ ^ 2 := by
  unfold Mk pn_C
  by_cases ht : t.val < m
  · simp only [ht, if_true]
    exact pn_Smat_bound N D v
  · simp only [ht, if_false]
    exact pn_Lvec_bound L v

lemma pn_C_pos {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (m c : ℕ) (hL : 0 < ‖L‖ ∨ c = 0) (t : Fin (m + c)) : 0 < pn_C L m c t := by
  unfold pn_C
  split_ifs with ht
  · norm_num
  · rcases hL with h | h
    · exact h
    · have := t.2; omega

lemma pn_prod_C {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (m c : ℕ) : ∏ t, pn_C L m c t = 2 ^ m * ‖L‖ ^ c := by
  rw [Fin.prod_univ_add]
  simp [pn_C]

lemma pn_partNorm_Acoef {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (hN : 0 < N) (hL : 0 < ‖L‖ ∨ c = 0)
    (Q : Finpartition (Finset.univ : Finset (Fin (m + c)))) :
    partNorm (Acoef φ L m c) Q.parts ≤
      2 ^ m * ‖L‖ ^ c * partNorm (wick N (2 * m + c) φ : Tensor ℂ (2 * m + c) (fun _ => N))
        (pn_hatJ (own m c) (pn_own_surj m c) Q).parts := by
  rw [← pn_prod_C L m c]
  exact pn_contract (wick N (2 * m + c) φ) (own m c) (pn_own_surj m c) (piK m c) (Mk L m c)
    (pn_C L m c) (pn_C_pos L m c hL) pn_H1 pn_H2 (pn_H4 L m c) hN Q

/-! ### Hilbert–Schmidt norm versus the one-block partition norm -/

/-- Restriction equivalence for the one-block partition. -/
def pn_univEquiv (k : ℕ) (β : Type) :
    (Fin k → β) ≃ ((a : (Finset.univ : Finset (Fin k))) → β) :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.arrowCongr (Equiv.refl β)

lemma pn_univEquiv_apply (k : ℕ) (β : Type) (f : Fin k → β) :
    pn_univEquiv k β f = fun a => f a.1 := by
  funext a; simp [pn_univEquiv, Equiv.arrowCongr_apply]

lemma pn_hs_le_part {k n : ℕ} (T : Tensor ℂ k (fun _ => n)) :
    hsNorm T ≤ partNorm T {Finset.univ} := by
  classical
  set h := hsNorm T with hh
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  rcases h0.lt_or_eq with hpos | hzero
  · set e := pn_univEquiv k (Fin n)
    set y : (g : Finset (Fin k)) → ((a : g) → Fin n) → ℂ :=
      fun g κ' => if hg : g = Finset.univ then
        ((h : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (T (fun a => κ' ⟨a, hg ▸ Finset.mem_univ a⟩)) else 0
      with hy
    have hsq : ∑ idx, ‖T idx‖ ^ 2 = h ^ 2 := by
      rw [hh, hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
    have hval : ∑ idx : Fin k → Fin n, T idx * ∏ g ∈ ({Finset.univ} : Finset (Finset (Fin k))),
        y g (fun a => idx a) = ((h : ℝ) : ℂ) := by
      simp only [Finset.prod_singleton, hy]
      have : ∀ idx : Fin k → Fin n, T idx * (((h : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (T idx)) =
          ((h : ℝ) : ℂ)⁻¹ * ((‖T idx‖ ^ 2 : ℝ) : ℂ) := by
        intro idx
        rw [mul_left_comm, Complex.mul_conj']
        push_cast; ring
      refine (Finset.sum_congr rfl fun idx _ => this idx).trans ?_
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsq]
      have : ((h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp
    have hadm : ∀ g ∈ ({Finset.univ} : Finset (Finset (Fin k))), ∑ i, ‖y g i‖ ^ 2 ≤ 1 := by
      intro g hg
      rw [Finset.mem_singleton] at hg
      subst hg
      simp only [hy, dif_pos rfl, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos, Complex.norm_conj, mul_pow]
      rw [← Finset.mul_sum]
      rw [← Equiv.sum_comp e]
      simp only [e, pn_univEquiv_apply]
      rw [hsq, inv_pow, inv_mul_cancel₀ (by positivity)]
    have hmem : h ∈ {t : ℝ | ∃ y : (g : Finset (Fin k)) → ((a : g) → Fin n) → ℂ,
        (∀ g ∈ ({Finset.univ} : Finset (Finset (Fin k))), ∑ i, ‖y g i‖ ^ 2 ≤ 1) ∧
          t = ‖∑ idx : Fin k → Fin n, T idx * ∏ g ∈ ({Finset.univ} : Finset (Finset (Fin k))),
            y g (fun a => idx a)‖} := by
      refine ⟨y, hadm, ?_⟩
      rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact le_csSup (pn_partNorm_bdd T _) hmem
  · rw [← hzero]
    exact pn_partNorm_nonneg T _

lemma pn_part_le_hs {k n : ℕ} (T : Tensor ℂ k (fun _ => n)) :
    partNorm T {Finset.univ} ≤ hsNorm T := by
  classical
  unfold partNorm
  refine csSup_le ⟨_, fun _ _ => 0, by simp, rfl⟩ ?_
  rintro t ⟨y, hy, rfl⟩
  have hy1 := hy Finset.univ (Finset.mem_singleton_self _)
  set e := pn_univEquiv k (Fin n)
  have hB : ∑ idx : Fin k → Fin n, ‖y Finset.univ (fun a => idx a)‖ ^ 2 ≤ 1 := by
    have : ∀ idx : Fin k → Fin n, y Finset.univ (fun a => idx a) = y Finset.univ (e idx) :=
      fun idx => by rw [pn_univEquiv_apply]
    simp_rw [this]
    rw [Equiv.sum_comp e (fun κ => ‖y Finset.univ κ‖ ^ 2)]
    exact hy1
  simp only [Finset.prod_singleton]
  set S := ∑ idx : Fin k → Fin n, ‖T idx‖ * ‖y Finset.univ (fun a => idx a)‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun idx : Fin k → Fin n => ‖T idx‖)
    (fun idx => ‖y Finset.univ (fun a => idx a)‖)
  have hA0 : 0 ≤ ∑ idx : Fin k → Fin n, ‖T idx‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc ‖∑ idx : Fin k → Fin n, T idx * y Finset.univ (fun a => idx a)‖ ≤ S := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [hS]
    _ ≤ hsNorm T := by
        unfold hsNorm
        apply Real.le_sqrt_of_sq_le
        calc S ^ 2 ≤ (∑ idx : Fin k → Fin n, ‖T idx‖ ^ 2) *
              ∑ idx : Fin k → Fin n, ‖y Finset.univ (fun a => idx a)‖ ^ 2 := hcs
          _ ≤ (∑ idx : Fin k → Fin n, ‖T idx‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left hB hA0
          _ = _ := mul_one _


lemma pn_L_mul_ofReal (L : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (r : ℝ) : L (z * r) = L z * r := by
  rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

lemma pn_phi_univ {r j : ℕ} (own : Fin r → Fin j) : pn_phi own Finset.univ = Finset.univ := by
  ext b; simp [pn_mem_phi]

/-! ### The target lemmas -/

lemma pn_T_partNorm_Acoef {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (hN : 0 < N) (hL : 0 < ‖L‖ ∨ c = 0)
    (Q : Finpartition (Finset.univ : Finset (Fin (m + c)))) :
    ∃ J : Finpartition (Finset.univ : Finset (Fin (2 * m + c))), J.parts.card = Q.parts.card ∧
      partNorm (Acoef φ L m c) Q.parts ≤
        2 ^ m * ‖L‖ ^ c *
          partNorm (wick N (2 * m + c) φ : Tensor ℂ (2 * m + c) (fun _ => N)) J.parts :=
  ⟨pn_hatJ (own m c) (pn_own_surj m c) Q, pn_hatJ_card _ _ Q,
    pn_partNorm_Acoef φ L m c hN hL Q⟩

lemma pn_T_hsNorm_Acoef {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (hN : 0 < N) (hL : 0 < ‖L‖ ∨ c = 0) (hj : 1 ≤ m + c) :
    hsNorm (Acoef φ L m c) ≤
      2 ^ m * ‖L‖ ^ c * hsNorm (wick N (2 * m + c) φ : Tensor ℂ (2 * m + c) (fun _ => N)) := by
  have hne : (Finset.univ : Finset (Fin (m + c))) ≠ ⊥ := by
    rw [Finset.bot_eq_empty]
    exact (Finset.univ_nonempty_iff.2 ⟨(⟨0, hj⟩ : Fin (m + c))⟩).ne_empty
  set Qi := Finpartition.indiscrete hne
  have hQi : Qi.parts = {Finset.univ} := rfl
  have hJ : (pn_hatJ (own m c) (pn_own_surj m c) Qi).parts = {Finset.univ} := by
    rw [pn_hatJ_parts, hQi, Finset.image_singleton, pn_phi_univ]
  have hc0 : (0 : ℝ) ≤ 2 ^ m * ‖L‖ ^ c := by positivity
  calc hsNorm (Acoef φ L m c) ≤ partNorm (Acoef φ L m c) {Finset.univ} := pn_hs_le_part _
    _ = partNorm (Acoef φ L m c) Qi.parts := by rw [hQi]
    _ ≤ 2 ^ m * ‖L‖ ^ c * partNorm (wick N (2 * m + c) φ : Tensor ℂ (2 * m + c) (fun _ => N))
          (pn_hatJ (own m c) (pn_own_surj m c) Qi).parts := pn_partNorm_Acoef φ L m c hN hL Qi
    _ = 2 ^ m * ‖L‖ ^ c * partNorm (wick N (2 * m + c) φ : Tensor ℂ (2 * m + c) (fun _ => N))
          {Finset.univ} := by rw [hJ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pn_part_le_hs _) hc0

lemma pn_T_hsNorm_realPart {r : ℕ} {Nr : Fin r → ℕ} (L : ℂ →ₗ[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖)
    (T : Tensor ℂ r Nr) : hsNorm (fun k => L (T k)) ≤ hsNorm T := by
  unfold hsNorm
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hL _) 2)

lemma pn_T_partNorm_realPart {r : ℕ} {Nr : Fin r → ℕ} (L : ℂ →ₗ[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖)
    (T : Tensor ℂ r Nr) (J : Finset (Finset (Fin r))) :
    partNorm (fun k => L (T k)) J ≤ partNorm T J := by
  classical
  unfold partNorm
  refine csSup_le ⟨_, fun _ _ => 0, by simp, rfl⟩ ?_
  rintro t ⟨y, hy, rfl⟩
  set yc : (g : Finset (Fin r)) → ((a : g) → Fin (Nr a)) → ℂ := fun g κ => (y g κ : ℂ) with hyc
  have h1 : ∑ idx, L (T idx) * ∏ g ∈ J, y g (fun a => idx a) =
      L (∑ idx, T idx * ∏ g ∈ J, yc g (fun a => idx a)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [hyc, ← Complex.ofReal_prod, pn_L_mul_ofReal]
  have hadm : ∀ g ∈ J, ∑ i, ‖yc g i‖ ^ 2 ≤ 1 := by
    intro g hg
    simpa [hyc, Complex.norm_real] using hy g hg
  have hle := le_csSup (pn_partNorm_bdd T J) ⟨yc, hadm, rfl⟩
  rw [h1, Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact (hL _).trans hle



/-! ### Partition norms (to be proved) -/

lemma partNorm_Acoef {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (hN : 0 < N) (hL : 0 < ‖L‖ ∨ c = 0)
    (Q : Finpartition (Finset.univ : Finset (Fin (m + c)))) :
    ∃ J : Finpartition (Finset.univ : Finset (Fin (2 * m + c))), J.parts.card = Q.parts.card ∧
      partNorm (Acoef φ L m c) Q.parts ≤
        2 ^ m * ‖L‖ ^ c *
          partNorm (wick N (2 * m + c) φ : Tensor ℂ (2 * m + c) (fun _ => N)) J.parts := by
  exact pn_T_partNorm_Acoef φ L m c hN hL Q

lemma hsNorm_Acoef {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (hN : 0 < N) (hL : 0 < ‖L‖ ∨ c = 0) (hj : 1 ≤ m + c) :
    hsNorm (Acoef φ L m c) ≤
      2 ^ m * ‖L‖ ^ c * hsNorm (wick N (2 * m + c) φ : Tensor ℂ (2 * m + c) (fun _ => N)) := by
  exact pn_T_hsNorm_Acoef φ L m c hN hL hj

lemma hsNorm_realPart {r : ℕ} {Nr : Fin r → ℕ} (L : ℂ →ₗ[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖)
    (T : Tensor ℂ r Nr) : hsNorm (fun k => L (T k)) ≤ hsNorm T := by
  exact pn_T_hsNorm_realPart L hL T

lemma partNorm_realPart {r : ℕ} {Nr : Fin r → ℕ} (L : ℂ →ₗ[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖)
    (T : Tensor ℂ r Nr) (J : Finset (Finset (Fin r))) :
    partNorm (fun k => L (T k)) J ≤ partNorm T J := by
  exact pn_T_partNorm_realPart L hL T J

lemma partNorm_nonneg {r : ℕ} {Nr : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜] (A : Tensor 𝕜 r Nr)
    (J : Finset (Finset (Fin r))) : 0 ≤ partNorm A J := by
  exact pn_partNorm_nonneg A J

/-! ### Arithmetic -/

lemma ar_R : Rconst = 128 := by unfold Rconst B1; norm_num

/-- Abstract Hilbert–Schmidt arithmetic. -/
lemma ar_hs (a b q Sg S : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * a) (hbS : b ^ 2 ≤ Sg)
    (hSS : Sg ≤ 2 * S) (hq : 1 ≤ q) (hqS : q ≤ S) :
    a ^ (a / 2) * q ^ (a / 4) * b ^ (b / 2) * Sg ^ (b / 4) ≤
      (2 : ℝ) ^ ((a + b) / 2) * a ^ a * S ^ (b / 2) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hSg0 : 0 < Sg := by nlinarith
  have hS0 : 0 < S := by linarith
  have e1 : b ^ (b / 2) = b ^ (a / 2) * b ^ ((b - a) / 2) := by
    rw [← Real.rpow_add hb0]; congr 1; ring
  have e2 : b ^ (a / 2) ≤ 2 ^ (a / 2) * a ^ (a / 2) := by
    rw [← Real.mul_rpow (by norm_num) ha0.le]
    exact Real.rpow_le_rpow hb0.le hb (by linarith)
  have e3 : b ^ ((b - a) / 2) ≤ Sg ^ ((b - a) / 4) := by
    have : b ^ ((b - a) / 2) = (b ^ (2 : ℝ)) ^ ((b - a) / 4) := by
      rw [← Real.rpow_mul hb0.le]; congr 1; ring
    rw [this]
    apply Real.rpow_le_rpow (Real.rpow_nonneg hb0.le _) _ (by linarith)
    rw [Real.rpow_two]; exact hbS
  have e4 : a ^ (a / 2) * a ^ (a / 2) = a ^ a := by
    rw [← Real.rpow_add ha0]; congr 1; ring
  have e5 : Sg ^ ((b - a) / 4) * Sg ^ (b / 4) = Sg ^ ((2 * b - a) / 4) := by
    rw [← Real.rpow_add hSg0]; congr 1; ring
  have e6 : Sg ^ ((2 * b - a) / 4) ≤ 2 ^ ((2 * b - a) / 4) * S ^ ((2 * b - a) / 4) := by
    rw [← Real.mul_rpow (by norm_num) hS0.le]
    exact Real.rpow_le_rpow hSg0.le hSS (by linarith)
  have e7 : q ^ (a / 4) ≤ S ^ (a / 4) := Real.rpow_le_rpow (by linarith) hqS (by linarith)
  have e8 : S ^ (a / 4) * S ^ ((2 * b - a) / 4) = S ^ (b / 2) := by
    rw [← Real.rpow_add hS0]; congr 1; ring
  have e9 : (2 : ℝ) ^ (a / 2) * 2 ^ ((2 * b - a) / 4) ≤ 2 ^ ((a + b) / 2) := by
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith
  have n1 : 0 ≤ a ^ (a / 2) := Real.rpow_nonneg ha0.le _
  have n2 : 0 ≤ q ^ (a / 4) := Real.rpow_nonneg (by linarith) _
  have n3 : 0 ≤ Sg ^ (b / 4) := Real.rpow_nonneg hSg0.le _
  have n4 : 0 ≤ b ^ ((b - a) / 2) := Real.rpow_nonneg hb0.le _
  have n5 : 0 ≤ (2 : ℝ) ^ (a / 2) := Real.rpow_nonneg (by norm_num) _
  have n6 : 0 ≤ Sg ^ ((b - a) / 4) := Real.rpow_nonneg hSg0.le _
  have n7 : 0 ≤ a ^ a := Real.rpow_nonneg ha0.le _
  have n8 : 0 ≤ Sg ^ ((2 * b - a) / 4) := Real.rpow_nonneg hSg0.le _
  have n9 : 0 ≤ S ^ ((2 * b - a) / 4) := Real.rpow_nonneg hS0.le _
  have n10 : 0 ≤ (2 : ℝ) ^ ((2 * b - a) / 4) := Real.rpow_nonneg (by norm_num) _
  have n11 : 0 ≤ S ^ (b / 2) := Real.rpow_nonneg hS0.le _
  have step1 : b ^ (b / 2) ≤ (2 ^ (a / 2) * a ^ (a / 2)) * Sg ^ ((b - a) / 4) := by
    rw [e1]; exact mul_le_mul e2 e3 n4 (mul_nonneg n5 n1)
  calc a ^ (a / 2) * q ^ (a / 4) * b ^ (b / 2) * Sg ^ (b / 4)
      ≤ a ^ (a / 2) * q ^ (a / 4) * ((2 ^ (a / 2) * a ^ (a / 2)) * Sg ^ ((b - a) / 4)) *
          Sg ^ (b / 4) := by gcongr
    _ = 2 ^ (a / 2) * (a ^ (a / 2) * a ^ (a / 2)) * q ^ (a / 4) *
          (Sg ^ ((b - a) / 4) * Sg ^ (b / 4)) := by ring
    _ = 2 ^ (a / 2) * a ^ a * q ^ (a / 4) * Sg ^ ((2 * b - a) / 4) := by rw [e4, e5]
    _ ≤ 2 ^ (a / 2) * a ^ a * S ^ (a / 4) *
          (2 ^ ((2 * b - a) / 4) * S ^ ((2 * b - a) / 4)) := by gcongr
    _ = (2 ^ (a / 2) * 2 ^ ((2 * b - a) / 4)) * a ^ a *
          (S ^ (a / 4) * S ^ ((2 * b - a) / 4)) := by ring
    _ ≤ 2 ^ ((a + b) / 2) * a ^ a * S ^ (b / 2) := by rw [e8]; gcongr

/-- Abstract partition-term arithmetic. -/
lemma ar_pt (a b S : ℝ) (ha : 1 ≤ a) (hb : b ≤ 2 * a) (hS : 0 ≤ S) :
    a ^ (a / 2) * a ^ ((a - 1) / 2) * (2 * S) ^ (b / 2) ≤ (2 : ℝ) ^ a * a ^ a * S ^ (b / 2) := by
  have ha0 : 0 < a := by linarith
  have e1 : a ^ (a / 2) * a ^ ((a - 1) / 2) ≤ a ^ a := by
    rw [← Real.rpow_add ha0]
    apply Real.rpow_le_rpow_of_exponent_le ha; linarith
  have e2 : (2 * S) ^ (b / 2) = 2 ^ (b / 2) * S ^ (b / 2) := Real.mul_rpow (by norm_num) hS
  have e3 : (2 : ℝ) ^ (b / 2) ≤ 2 ^ a :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have n1 : 0 ≤ S ^ (b / 2) := Real.rpow_nonneg hS _
  have n2 : 0 ≤ a ^ a := Real.rpow_nonneg ha0.le _
  have n3 : 0 ≤ (2 : ℝ) ^ (b / 2) := Real.rpow_nonneg (by norm_num) _
  rw [e2]
  calc a ^ (a / 2) * a ^ ((a - 1) / 2) * (2 ^ (b / 2) * S ^ (b / 2))
      ≤ a ^ a * (2 ^ (b / 2) * S ^ (b / 2)) := by gcongr
    _ = 2 ^ (b / 2) * a ^ a * S ^ (b / 2) := by ring
    _ ≤ 2 ^ a * a ^ a * S ^ (b / 2) := by gcongr

lemma ar_const (m c : ℕ) (hj : 1 ≤ m + c) :
    (4 : ℝ) * 4 ^ (m + c) * 4 ^ (m + c) * 2 ^ m * 128 ^ (2 * m + c) ≤ (2 ^ 24) ^ (m + c) := by
  have h : (4 : ℝ) * 4 ^ (m + c) * 4 ^ (m + c) * 2 ^ m * 128 ^ (2 * m + c) =
      2 ^ (2 + 2 * (m + c) + 2 * (m + c) + m + 7 * (2 * m + c)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (128 : ℝ) = 2 ^ 7 by norm_num]
    simp only [← pow_mul, ← pow_add]
  rw [h, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)


/-- Partition term: `q^{l/2} R^r r^{l/2} Σ_r^{(r-l)/2} ≤ R^r (2S)^{r/2}`. -/
lemma arith_part (m c l : ℕ) (hj : 1 ≤ m + c) (hl : l ≤ 2 * m + c) (σ q : ℝ) (hσ : 0 ≤ σ)
    (hq : 1 ≤ q) :
    q ^ ((l : ℝ) / 2) * (Rconst ^ (2 * m + c) * ((2 * m + c : ℕ) : ℝ) ^ ((l : ℝ) / 2) *
        (σ + 2 * ((2 * m + c : ℕ) : ℝ) ^ 2 + ((2 * m + c : ℕ) : ℝ)) ^
          ((((2 * m + c : ℕ) : ℝ) - l) / 2)) ≤
      Rconst ^ (2 * m + c) *
        (2 * (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q + ((m + c : ℕ) : ℝ))) ^
          ((m : ℝ) + (c : ℝ) / 2) := by
  set J : ℝ := ((m + c : ℕ) : ℝ) with hJ
  set Rr : ℝ := ((2 * m + c : ℕ) : ℝ) with hRr
  set Sg : ℝ := σ + 2 * Rr ^ 2 + Rr with hSg
  set S : ℝ := σ + 12 * J ^ 2 + J * q + J with hS
  have hRr' : Rr = 2 * (m : ℝ) + c := by rw [hRr]; push_cast; ring
  have hJ' : J = (m : ℝ) + c := by rw [hJ]; push_cast; ring
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; exact_mod_cast hj
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hRJ : Rr ≤ 2 * J := by rw [hRr', hJ']; linarith
  have hRr0 : 0 ≤ Rr := by rw [hRr']; positivity
  have hlR : (l : ℝ) ≤ Rr := by rw [hRr]; exact_mod_cast hl
  have hS1 : 1 ≤ S := by nlinarith
  have hqr : q * Rr ≤ 2 * S := by nlinarith
  have hSgS : Sg ≤ 2 * S := by nlinarith
  have hSg0 : 0 ≤ Sg := by positivity
  have hS2 : 0 < 2 * S := by linarith
  have e1 : q ^ ((l : ℝ) / 2) * Rr ^ ((l : ℝ) / 2) = (q * Rr) ^ ((l : ℝ) / 2) :=
    (Real.mul_rpow (by linarith) hRr0).symm
  have e2 : (q * Rr) ^ ((l : ℝ) / 2) ≤ (2 * S) ^ ((l : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hqr (by positivity)
  have e3 : Sg ^ ((Rr - l) / 2) ≤ (2 * S) ^ ((Rr - l) / 2) :=
    Real.rpow_le_rpow hSg0 hSgS (by linarith)
  have e4 : (2 * S) ^ ((l : ℝ) / 2) * (2 * S) ^ ((Rr - l) / 2) =
      (2 * S) ^ ((m : ℝ) + (c : ℝ) / 2) := by
    rw [← Real.rpow_add hS2]; congr 1; rw [hRr']; ring
  have hR0 : (0 : ℝ) ≤ Rconst ^ (2 * m + c) := by rw [ar_R]; positivity
  have n1 : 0 ≤ Sg ^ ((Rr - l) / 2) := Real.rpow_nonneg hSg0 _
  have n2 : 0 ≤ (2 * S) ^ ((l : ℝ) / 2) := Real.rpow_nonneg hS2.le _
  calc q ^ ((l : ℝ) / 2) * (Rconst ^ (2 * m + c) * Rr ^ ((l : ℝ) / 2) * Sg ^ ((Rr - l) / 2))
      = Rconst ^ (2 * m + c) * ((q ^ ((l : ℝ) / 2) * Rr ^ ((l : ℝ) / 2)) *
          Sg ^ ((Rr - l) / 2)) := by ring
    _ ≤ Rconst ^ (2 * m + c) * ((2 * S) ^ ((l : ℝ) / 2) * (2 * S) ^ ((Rr - l) / 2)) := by
        rw [e1]; gcongr
    _ = _ := by rw [e4]

/-- The final bound for `q ≥ 2`. -/
lemma arith_final (m c : ℕ) (hj : 1 ≤ m + c) (σ q lam : ℝ) (hσ : 0 ≤ σ) (hq : 2 ≤ q)
    (hlam : 0 ≤ lam) :
    ((m + c : ℕ) : ℝ) ^ (((m + c : ℕ) : ℝ) / 2) *
        (2 * (4 ^ (m + c) * (q ^ ((((m + c) / 2 : ℕ) : ℝ) / 2) *
            (2 ^ m * lam ^ c * (Rconst ^ (2 * m + c) * ((2 * m + c : ℕ) : ℝ) ^
              (((2 * m + c : ℕ) : ℝ) / 2) *
              (σ + 2 * ((2 * m + c : ℕ) : ℝ) ^ 2 + ((2 * m + c : ℕ) : ℝ)) ^
                (((2 * m + c : ℕ) : ℝ) / 4))) +
          ((m + c : ℕ) : ℝ) ^ ((((m + c : ℕ) : ℝ) - 1) / 2) *
            (2 ^ m * lam ^ c * (Rconst ^ (2 * m + c) *
              (2 * (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q +
                ((m + c : ℕ) : ℝ))) ^ ((m : ℝ) + (c : ℝ) / 2)))))) ≤
      lam ^ c * (B0 * (m + c : ℕ)) ^ (m + c) *
        (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q + ((m + c : ℕ) : ℝ)) ^
          ((m : ℝ) + (c : ℝ) / 2) := by
  set J : ℝ := ((m + c : ℕ) : ℝ) with hJ
  set Rr : ℝ := ((2 * m + c : ℕ) : ℝ) with hRr
  set Sg : ℝ := σ + 2 * Rr ^ 2 + Rr with hSg
  set S : ℝ := σ + 12 * J ^ 2 + J * q + J with hS
  set e : ℝ := (m : ℝ) + (c : ℝ) / 2 with he
  have hRr' : Rr = 2 * (m : ℝ) + c := by rw [hRr]; push_cast; ring
  have hJ' : J = (m : ℝ) + c := by rw [hJ]; push_cast; ring
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; exact_mod_cast hj
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hRJ : Rr ≤ 2 * J := by rw [hRr', hJ']; linarith
  have hJR : J ≤ Rr := by rw [hRr', hJ']; linarith
  have hS1 : 1 ≤ S := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have hqS : q ≤ S := by nlinarith
  have hRS : Rr ^ 2 ≤ Sg := by rw [hSg]; nlinarith
  have hSgS : Sg ≤ 2 * S := by nlinarith
  have hRe : Rr / 2 = e := by rw [hRr', he]; ring
  have hpowJ : ∀ x : ℝ, x ^ J = x ^ (m + c) := fun x => by rw [hJ]; exact Real.rpow_natCast x _
  have h4 : (2 : ℝ) ^ (2 * J) = 4 ^ (m + c) := by
    rw [show (2 : ℝ) * J = ((2 * (m + c) : ℕ) : ℝ) by rw [hJ]; push_cast; ring,
      Real.rpow_natCast, pow_mul]; norm_num
  have hqh : q ^ ((((m + c) / 2 : ℕ) : ℝ) / 2) ≤ q ^ (J / 4) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have : (((m + c) / 2 : ℕ) : ℝ) ≤ J / 2 := by rw [hJ]; exact Nat.cast_div_le
    linarith
  set X : ℝ := 4 ^ (m + c) * J ^ (m + c) * S ^ e with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ S ^ e := Real.rpow_nonneg hS0 _
    have : 0 ≤ J := by linarith
    positivity
  have nJ : 0 ≤ J ^ (J / 2) := Real.rpow_nonneg (by linarith) _
  have nR : 0 ≤ Rr ^ (Rr / 2) * Sg ^ (Rr / 4) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by nlinarith) _)
  have nJJ : 0 ≤ J ^ J := Real.rpow_nonneg (by linarith) _
  have nSe : 0 ≤ S ^ e := Real.rpow_nonneg hS0 _
  have HS : J ^ (J / 2) * q ^ ((((m + c) / 2 : ℕ) : ℝ) / 2) *
      (Rr ^ (Rr / 2) * Sg ^ (Rr / 4)) ≤ X := by
    have h1 := ar_hs J Rr q Sg S hJ1 hJR hRJ hRS hSgS (by linarith) hqS
    have h2 : (2 : ℝ) ^ ((J + Rr) / 2) ≤ 2 ^ (2 * J) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc J ^ (J / 2) * q ^ ((((m + c) / 2 : ℕ) : ℝ) / 2) * (Rr ^ (Rr / 2) * Sg ^ (Rr / 4))
        ≤ J ^ (J / 2) * q ^ (J / 4) * (Rr ^ (Rr / 2) * Sg ^ (Rr / 4)) := by gcongr
      _ = J ^ (J / 2) * q ^ (J / 4) * Rr ^ (Rr / 2) * Sg ^ (Rr / 4) := by ring
      _ ≤ 2 ^ ((J + Rr) / 2) * J ^ J * S ^ (Rr / 2) := h1
      _ ≤ 2 ^ (2 * J) * J ^ J * S ^ (Rr / 2) := by
          have : 0 ≤ S ^ (Rr / 2) := Real.rpow_nonneg hS0 _
          gcongr
      _ = X := by rw [h4, hpowJ, hRe]
  have PT : J ^ (J / 2) * J ^ ((J - 1) / 2) * (2 * S) ^ e ≤ X := by
    have h1 := ar_pt J Rr S hJ1 hRJ hS0
    rw [hRe] at h1
    have h2 : (2 : ℝ) ^ J ≤ 2 ^ (2 * J) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc J ^ (J / 2) * J ^ ((J - 1) / 2) * (2 * S) ^ e ≤ 2 ^ J * J ^ J * S ^ e := h1
      _ ≤ 2 ^ (2 * J) * J ^ J * S ^ e := by gcongr
      _ = X := by rw [h4, hpowJ]
  have hR : Rconst = 128 := ar_R
  have hC := ar_const m c hj
  have hlc : 0 ≤ lam ^ c := by positivity
  calc J ^ (J / 2) * (2 * (4 ^ (m + c) * (q ^ ((((m + c) / 2 : ℕ) : ℝ) / 2) *
          (2 ^ m * lam ^ c * (Rconst ^ (2 * m + c) * Rr ^ (Rr / 2) * Sg ^ (Rr / 4))) +
        J ^ ((J - 1) / 2) * (2 ^ m * lam ^ c * (Rconst ^ (2 * m + c) * (2 * S) ^ e)))))
      = 2 * 4 ^ (m + c) * 2 ^ m * lam ^ c * 128 ^ (2 * m + c) *
          (J ^ (J / 2) * q ^ ((((m + c) / 2 : ℕ) : ℝ) / 2) * (Rr ^ (Rr / 2) * Sg ^ (Rr / 4)) +
            J ^ (J / 2) * J ^ ((J - 1) / 2) * (2 * S) ^ e) := by rw [hR]; ring
    _ ≤ 2 * 4 ^ (m + c) * 2 ^ m * lam ^ c * 128 ^ (2 * m + c) * (X + X) := by gcongr
    _ = lam ^ c * ((4 : ℝ) * 4 ^ (m + c) * 4 ^ (m + c) * 2 ^ m * 128 ^ (2 * m + c)) *
          J ^ (m + c) * S ^ e := by rw [hX]; ring
    _ ≤ lam ^ c * (2 ^ 24) ^ (m + c) * J ^ (m + c) * S ^ e := by gcongr
    _ = lam ^ c * (B0 * J) ^ (m + c) * S ^ e := by rw [B0, mul_pow]; ring

/-- From `q = 2` to `1 ≤ q < 2`. -/
lemma arith_small (m c : ℕ) (hj : 1 ≤ m + c) (σ q lam : ℝ) (hσ : 0 ≤ σ) (hq : 1 ≤ q)
    (hlam : 0 ≤ lam) :
    lam ^ c * (B0 * (m + c : ℕ)) ^ (m + c) *
        (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * 2 + ((m + c : ℕ) : ℝ)) ^
          ((m : ℝ) + (c : ℝ) / 2) ≤
      lam ^ c * (2 * B0 * (m + c : ℕ)) ^ (m + c) *
        (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q + ((m + c : ℕ) : ℝ)) ^
          ((m : ℝ) + (c : ℝ) / 2) := by
  set J : ℝ := ((m + c : ℕ) : ℝ) with hJ
  set e : ℝ := (m : ℝ) + (c : ℝ) / 2 with he
  have hJ' : J = (m : ℝ) + c := by rw [hJ]; push_cast; ring
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJ]; exact_mod_cast hj
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  set S2 : ℝ := σ + 12 * J ^ 2 + J * 2 + J with hS2
  set Sq : ℝ := σ + 12 * J ^ 2 + J * q + J with hSq
  have hSq0 : 0 ≤ Sq := by nlinarith
  have hS20 : 0 ≤ S2 := by nlinarith
  have hle : S2 ≤ 2 * Sq := by nlinarith
  have h1 : S2 ^ e ≤ 2 ^ (m + c) * Sq ^ e := by
    calc S2 ^ e ≤ (2 * Sq) ^ e := Real.rpow_le_rpow hS20 hle (by positivity)
      _ = 2 ^ e * Sq ^ e := Real.mul_rpow (by norm_num) hSq0
      _ ≤ 2 ^ J * Sq ^ e := by
          have : 0 ≤ Sq ^ e := Real.rpow_nonneg hSq0 _
          gcongr
          · norm_num
          · rw [he, hJ']; linarith
      _ = 2 ^ (m + c) * Sq ^ e := by rw [hJ, Real.rpow_natCast]
  have hB0 : (0 : ℝ) ≤ B0 := by unfold B0; positivity
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  have hlc : 0 ≤ lam ^ c := by positivity
  calc lam ^ c * (B0 * J) ^ (m + c) * S2 ^ e
      ≤ lam ^ c * (B0 * J) ^ (m + c) * (2 ^ (m + c) * Sq ^ e) := by gcongr
    _ = lam ^ c * (2 * B0 * J) ^ (m + c) * Sq ^ e := by rw [mul_assoc 2, mul_pow 2]; ring

end VSPSqrt.Prop75Aux

namespace VSPSqrt.Prop75Aux
open VSPSqrt

lemma maxPartTerm_bound {N D : ℕ} (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hφ : IsBulkDensity N φ σ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (hN : 0 < N) (hL : 0 < ‖L‖ ∨ c = 0) (hj : 1 ≤ m + c) (Lr : ℂ →ₗ[ℝ] ℝ)
    (hLr : ∀ z, ‖Lr z‖ ≤ ‖z‖) (q : ℝ) (hq : 1 ≤ q) :
    maxPartTerm (fun k => Lr (Acoef φ L m c k)) q ≤
      2 ^ m * ‖L‖ ^ c * (Rconst ^ (2 * m + c) *
        (2 * (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q + ((m + c : ℕ) : ℝ))) ^
          ((m : ℝ) + (c : ℝ) / 2)) := by
  classical
  unfold maxPartTerm
  have : Nonempty (Finpartition (Finset.univ : Finset (Fin (m + c)))) := ⟨⊥⟩
  apply ciSup_le
  intro Q
  obtain ⟨J, hJc, hJ⟩ := partNorm_Acoef φ L m c hN hL Q
  have h72 := corollary_7_2 N φ σ hσ hφ (2 * m + c) (by omega) J
  have hl : Q.parts.card ≤ 2 * m + c := by
    have := Q.card_parts_le_card
    simp at this; omega
  have har := arith_part m c Q.parts.card hj hl σ q hσ hq
  have hq0 : 0 ≤ q ^ ((Q.parts.card : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hc0 : (0 : ℝ) ≤ 2 ^ m * ‖L‖ ^ c := by positivity
  calc q ^ ((Q.parts.card : ℝ) / 2) * partNorm (fun k => Lr (Acoef φ L m c k)) Q.parts
      ≤ q ^ ((Q.parts.card : ℝ) / 2) * partNorm (Acoef φ L m c) Q.parts :=
        mul_le_mul_of_nonneg_left (partNorm_realPart Lr hLr _ _) hq0
    _ ≤ q ^ ((Q.parts.card : ℝ) / 2) * (2 ^ m * ‖L‖ ^ c *
          partNorm (wick N (2 * m + c) φ : Tensor ℂ (2 * m + c) (fun _ => N)) J.parts) :=
        mul_le_mul_of_nonneg_left hJ hq0
    _ ≤ q ^ ((Q.parts.card : ℝ) / 2) * (2 ^ m * ‖L‖ ^ c *
          (Rconst ^ (2 * m + c) * ((2 * m + c : ℕ) : ℝ) ^ ((Q.parts.card : ℝ) / 2) *
            (σ + 2 * ((2 * m + c : ℕ) : ℝ) ^ 2 + ((2 * m + c : ℕ) : ℝ)) ^
              ((((2 * m + c : ℕ) : ℝ) - Q.parts.card) / 2))) := by
        rw [hJc] at h72
        gcongr
    _ = 2 ^ m * ‖L‖ ^ c * (q ^ ((Q.parts.card : ℝ) / 2) *
          (Rconst ^ (2 * m + c) * ((2 * m + c : ℕ) : ℝ) ^ ((Q.parts.card : ℝ) / 2) *
            (σ + 2 * ((2 * m + c : ℕ) : ℝ) ^ 2 + ((2 * m + c : ℕ) : ℝ)) ^
              ((((2 * m + c : ℕ) : ℝ) - Q.parts.card) / 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left har hc0

lemma hsNorm_bound {N D : ℕ} (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hφ : IsBulkDensity N φ σ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (hN : 0 < N) (hL : 0 < ‖L‖ ∨ c = 0) (hj : 1 ≤ m + c) (Lr : ℂ →ₗ[ℝ] ℝ)
    (hLr : ∀ z, ‖Lr z‖ ≤ ‖z‖) :
    hsNorm (fun k => Lr (Acoef φ L m c k)) ≤
      2 ^ m * ‖L‖ ^ c * (Rconst ^ (2 * m + c) * ((2 * m + c : ℕ) : ℝ) ^
              (((2 * m + c : ℕ) : ℝ) / 2) *
              (σ + 2 * ((2 * m + c : ℕ) : ℝ) ^ 2 + ((2 * m + c : ℕ) : ℝ)) ^
                (((2 * m + c : ℕ) : ℝ) / 4)) := by
  have h73 := corollary_7_3 N φ σ hσ hφ (2 * m + c) (by omega)
  have hc0 : (0 : ℝ) ≤ 2 ^ m * ‖L‖ ^ c := by positivity
  calc hsNorm (fun k => Lr (Acoef φ L m c k)) ≤ hsNorm (Acoef φ L m c) := hsNorm_realPart Lr hLr _
    _ ≤ _ := hsNorm_Acoef φ L m c hN hL hj
    _ ≤ _ := by push_cast at h73 ⊢; exact mul_le_mul_of_nonneg_left h73 hc0

lemma maxPartTerm_nonneg {r : ℕ} {Nr : Fin r → ℕ} {𝕜 : Type} [RCLike 𝕜] (A : Tensor 𝕜 r Nr)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ maxPartTerm A s := by
  unfold maxPartTerm
  exact Real.iSup_nonneg fun Q => mul_nonneg (Real.rpow_nonneg hs _) (partNorm_nonneg A _)

/-- Splitting into real and imaginary parts. -/
lemma split_re_im {n j : ℕ} (A : (Fin j → Fin n) → ℂ) (x : Vec n) :
    ∑ k, A k * hermiteTensor n j x k =
      (∑ k, ((Complex.reLm (A k) : ℝ) : ℂ) * hermiteTensor n j x k) +
        I * ∑ k, ((Complex.imLm (A k) : ℝ) : ℂ) * hermiteTensor n j x k := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.reLm_coe, Complex.imLm_coe]
  conv_lhs => rw [← Complex.re_add_im (A k)]
  ring

/-- The main estimate for `q ≥ 2`. -/
lemma main_q2 {N D : ℕ} (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (hφ : IsBulkDensity N φ σ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (hN : 0 < N) (hL : 0 < ‖L‖ ∨ c = 0) (hj : 1 ≤ m + c) (q : ℝ) (hq : 2 ≤ q) :
    eLpNorm (fun p : Mat N × Vec D => mixedChaos φ L m c p.1 p.2) (ENNReal.ofReal q)
        ((goe N).prod (gaussVec D)) ≤
      ENNReal.ofReal (‖L‖ ^ c * (B0 * (m + c : ℕ)) ^ (m + c) *
        (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q + ((m + c : ℕ) : ℝ)) ^
          ((m : ℝ) + (c : ℝ) / 2)) := by
  set j := m + c with hjdef
  set n := N * N + D with hn
  set A := Acoef (D := D) φ L m c with hA
  set Ar : Tensor ℝ j (fun _ => n) := fun k => Complex.reLm (A k) with hAr
  set Ai : Tensor ℝ j (fun _ => n) := fun k => Complex.imLm (A k) with hAi
  set Q := ENNReal.ofReal q with hQ
  have hQ1 : (1 : ℝ≥0∞) ≤ Q := by rw [hQ]; exact ENNReal.one_le_ofReal.2 (by linarith)
  -- transport to `ℝ^{N*N+D}`
  have e1 : eLpNorm (fun p : Mat N × Vec D => mixedChaos φ L m c p.1 p.2) Q
      ((goe N).prod (gaussVec D)) =
      eLpNorm (fun x : Vec n => ∑ k, A k * hermiteTensor n j x k) Q (gaussVec n) := by
    rw [← law N D, eLpNorm_map_measure (by rw [law]; exact aesm_mixedChaos φ L m c)
      (measurable_Psi N D).aemeasurable]
    congr 1
    funext x
    exact herm_identity φ L m c x
  have e2 : eLpNorm (fun x : Vec n => ∑ k, A k * hermiteTensor n j x k) Q (gaussVec n) ≤
      eLpNorm (fun x : Vec n => ∑ k, (Ar k : ℂ) * hermiteTensor n j x k) Q (gaussVec n) +
        eLpNorm (fun x : Vec n => ∑ k, (Ai k : ℂ) * hermiteTensor n j x k) Q (gaussVec n) := by
    have hsplit : (fun x : Vec n => ∑ k, A k * hermiteTensor n j x k) =
        (fun x => (∑ k, (Ar k : ℂ) * hermiteTensor n j x k) +
          I * ∑ k, (Ai k : ℂ) * hermiteTensor n j x k) := funext fun x => split_re_im A x
    rw [hsplit]
    refine (eLpNorm_add_le (aesm_herm _) ((aesm_herm _).const_mul I) hQ1).trans (le_of_eq ?_)
    congr 1
    exact eLpNorm_congr_norm_ae (ae_of_all _ fun x => by simp)
  have dr := decouple (n := n) hj Ar q (by linarith)
  have di := decouple (n := n) hj Ai q (by linarith)
  have tr := theorem_6_4 hj Ar q hq
  have ti := theorem_6_4 hj Ai q hq
  have hLre : ∀ z : ℂ, ‖Complex.reLm z‖ ≤ ‖z‖ := fun z => by simpa using Complex.abs_re_le_norm z
  have hLim : ∀ z : ℂ, ‖Complex.imLm z‖ ≤ ‖z‖ := fun z => by simpa using Complex.abs_im_le_norm z
  have hHr := hsNorm_bound φ σ hσ hφ L m c hN hL hj _ hLre
  have hHi := hsNorm_bound φ σ hσ hφ L m c hN hL hj _ hLim
  have hPr := maxPartTerm_bound φ σ hσ hφ L m c hN hL hj _ hLre q (by linarith)
  have hPi := maxPartTerm_bound φ σ hσ hφ L m c hN hL hj _ hLim q (by linarith)
  set H0 := 2 ^ m * ‖L‖ ^ c * (Rconst ^ (2 * m + c) * ((2 * m + c : ℕ) : ℝ) ^
              (((2 * m + c : ℕ) : ℝ) / 2) *
              (σ + 2 * ((2 * m + c : ℕ) : ℝ) ^ 2 + ((2 * m + c : ℕ) : ℝ)) ^
                (((2 * m + c : ℕ) : ℝ) / 4)) with hH0
  set P0 := 2 ^ m * ‖L‖ ^ c * (Rconst ^ (2 * m + c) *
        (2 * (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q + ((m + c : ℕ) : ℝ))) ^
          ((m : ℝ) + (c : ℝ) / 2)) with hP0
  set qh := q ^ ((((m + c) / 2 : ℕ) : ℝ) / 2) with hqh
  set K := ((m + c : ℕ) : ℝ) ^ ((((m + c : ℕ) : ℝ) - 1) / 2) with hK
  have hqh0 : 0 ≤ qh := Real.rpow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hjj0 : 0 ≤ ((m + c : ℕ) : ℝ) ^ (((m + c : ℕ) : ℝ) / 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have bnd : ∀ X : Tensor ℝ j (fun _ => n), hsNorm X ≤ H0 → maxPartTerm X q ≤ P0 →
      4 ^ j * (q ^ (((j / 2 : ℕ) : ℝ) / 2) * hsNorm X +
        (j : ℝ) ^ (((j : ℝ) - 1) / 2) * maxPartTerm X q) ≤ 4 ^ j * (qh * H0 + K * P0) := by
    intro X h1 h2
    have : q ^ (((j / 2 : ℕ) : ℝ) / 2) * hsNorm X + (j : ℝ) ^ (((j : ℝ) - 1) / 2) *
        maxPartTerm X q ≤ qh * H0 + K * P0 := by
      show qh * hsNorm X + K * maxPartTerm X q ≤ qh * H0 + K * P0
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hqh0) (mul_le_mul_of_nonneg_left h2 hK0)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hX0 : ∀ X : Tensor ℝ j (fun _ => n), 0 ≤ 4 ^ j * (q ^ (((j / 2 : ℕ) : ℝ) / 2) *
      hsNorm X + (j : ℝ) ^ (((j : ℝ) - 1) / 2) * maxPartTerm X q) := by
    intro X
    have := maxPartTerm_nonneg X (s := q) (by linarith)
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ q by linarith) (((j / 2 : ℕ) : ℝ) / 2)
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ j by positivity) (((j : ℝ) - 1) / 2)
    have : 0 ≤ hsNorm X := Real.sqrt_nonneg _
    positivity
  have hfin := arith_final m c hj σ q ‖L‖ hσ hq (norm_nonneg _)
  rw [e1]
  refine e2.trans ?_
  calc eLpNorm (fun x : Vec n => ∑ k, (Ar k : ℂ) * hermiteTensor n j x k) Q (gaussVec n) +
        eLpNorm (fun x : Vec n => ∑ k, (Ai k : ℂ) * hermiteTensor n j x k) Q (gaussVec n)
      ≤ ENNReal.ofReal ((j : ℝ) ^ ((j : ℝ) / 2)) *
          ENNReal.ofReal (4 ^ j * (qh * H0 + K * P0)) +
        ENNReal.ofReal ((j : ℝ) ^ ((j : ℝ) / 2)) *
          ENNReal.ofReal (4 ^ j * (qh * H0 + K * P0)) := by
        gcongr
        · refine dr.trans ?_
          gcongr
          exact tr.trans (ENNReal.ofReal_le_ofReal (bnd Ar hHr hPr))
        · refine di.trans ?_
          gcongr
          exact ti.trans (ENNReal.ofReal_le_ofReal (bnd Ai hHi hPi))
    _ = ENNReal.ofReal ((j : ℝ) ^ ((j : ℝ) / 2) * (2 * (4 ^ j * (qh * H0 + K * P0)))) := by
        have h0 : 0 ≤ 4 ^ j * (qh * H0 + K * P0) := (hX0 Ar).trans (bnd Ar hHr hPr)
        rw [← ENNReal.ofReal_mul (by simpa [hjdef] using hjj0), ← ENNReal.ofReal_add
          (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

end VSPSqrt.Prop75Aux

open VSPSqrt VSPSqrt.Prop75Aux in
theorem solution :
    ∃ B : ℝ, 0 < B ∧ ∀ (N D : ℕ) (φ : Vec N → ℝ) (σ : ℝ), 0 ≤ σ → IsBulkDensity N φ σ →
      ∀ (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ), 1 ≤ m + c →
      ∀ q : ℝ, 1 ≤ q →
        eLpNorm (fun p : Mat N × Vec D => mixedChaos φ L m c p.1 p.2) (ENNReal.ofReal q)
            ((goe N).prod (gaussVec D)) ≤
          ENNReal.ofReal (‖L‖ ^ c * (B * (m + c : ℕ)) ^ (m + c) *
            (σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q + ((m + c : ℕ) : ℝ)) ^
              ((m : ℝ) + (c : ℝ) / 2)) := by
  refine ⟨2 * B0, by unfold B0; positivity, ?_⟩
  intro N D φ σ hσ hφ L m c hj q hq
  by_cases htriv : N = 0 ∨ (‖L‖ = 0 ∧ 1 ≤ c)
  · have : (fun p : Mat N × Vec D => mixedChaos φ L m c p.1 p.2) = 0 :=
      funext fun p => mixedChaos_trivial φ L m c hj htriv p.1 p.2
    rw [this, eLpNorm_zero]
    exact bot_le
  push Not at htriv
  have hN : 0 < N := Nat.pos_of_ne_zero htriv.1
  have hL : 0 < ‖L‖ ∨ c = 0 := by
    by_cases hc : c = 0
    · exact Or.inr hc
    · left
      rcases (norm_nonneg L).lt_or_eq with h | h
      · exact h
      · exact absurd (htriv.2 h.symm) (by omega)
  have hB0 : (0 : ℝ) ≤ B0 := by unfold B0; positivity
  have hS0 : 0 ≤ σ + 12 * ((m + c : ℕ) : ℝ) ^ 2 + ((m + c : ℕ) : ℝ) * q + ((m + c : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((m + c : ℕ) : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ ((m + c : ℕ) : ℝ) * q := mul_nonneg this (by linarith)
    positivity
  rcases le_or_gt 2 q with hq2 | hq2
  · refine (main_q2 φ σ hσ hφ L m c hN hL hj q hq2).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith
  · have hmono : eLpNorm (fun p : Mat N × Vec D => mixedChaos φ L m c p.1 p.2) (ENNReal.ofReal q)
        ((goe N).prod (gaussVec D)) ≤
        eLpNorm (fun p : Mat N × Vec D => mixedChaos φ L m c p.1 p.2) (ENNReal.ofReal 2)
        ((goe N).prod (gaussVec D)) := by
      exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq2.le)
        (aesm_mixedChaos φ L m c)
    refine hmono.trans ((main_q2 φ σ hσ hφ L m c hN hL hj 2 le_rfl).trans
      (ENNReal.ofReal_le_ofReal ?_))
    exact arith_small m c hj σ q ‖L‖ hσ hq (norm_nonneg _)
