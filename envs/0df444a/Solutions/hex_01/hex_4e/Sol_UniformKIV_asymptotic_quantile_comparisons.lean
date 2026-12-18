-- Prove2me | solution 1 for UniformKIV.asymptotic_quantile_comparisons
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:56:18.854744+00:00
-- url     : https://prove2.me/submissions/02ba8a59-e147-44cf-b677-5887a8a2958c

import Theorems.hex_48.hex_7f.Thm_UniformKIV_quantile_comparison_inference
import Theorems.hex_aa.hex_95.Thm_UniformKIV_eventually_log_calibration
import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

section

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory Filter
namespace UniformKIV.Counterexample
noncomputable section

abbrev H := lp (fun _ : ℕ => ℝ) 2
def basis : HilbertBasis ℕ ℝ H := ⟨LinearIsometryEquiv.refl ℝ H⟩
local notation "e" => basis
abbrev O := ℕ × (ℕ × Bool) × ℝ

def raw (j : ℕ) : ℝ := ((j:ℝ)+1)^(-(3/2):ℝ)
lemma raw_pos (j) : 0 < raw j := Real.rpow_pos_of_pos (by positivity) _
lemma raw_sum : Summable raw := by
  change Summable (fun n : ℕ => ((n:ℝ)+1)^(-(3/2):ℝ))
  have h := Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)
  simpa [raw,Nat.cast_add] using (summable_nat_add_iff 1).2 h

def c : ℝ := (∑' i, raw i)⁻¹
lemma c_pos : 0 < c := inv_pos.2 (raw_sum.tsum_pos (fun i => (raw_pos i).le) 0 (raw_pos 0))
def p (j : ℕ) := c * raw j
lemma p_pos (j) : 0 < p j := mul_pos c_pos (raw_pos j)
lemma p_sum : HasSum p 1 := by
  change HasSum (fun i => c * raw i) 1
  simpa [p,c,inv_mul_cancel₀ (ne_of_gt (inv_pos.mp c_pos))] using raw_sum.hasSum.mul_left c

def sign (b : Bool) : ℝ := if b then 1 else -1
def obs (b : Bool) (j : ℕ) : O := (j,(j,b),if j=0 then 1+sign b else 0)
def signLaw (b : Bool) : Measure O :=
  Measure.sum (fun j => ENNReal.ofReal (p j / 2) • Measure.dirac (obs b j))
def law : Measure O := signLaw true + signLaw false
lemma signMass (b) : signLaw b Set.univ = ENNReal.ofReal (1/2) := by
  simp only [signLaw,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by exact div_nonneg (p_pos i).le (by norm_num))
    (p_sum.summable.div_const 2), tsum_div_const, p_sum.tsum_eq]

instance : IsProbabilityMeasure law := ⟨by rw [law,Measure.add_apply,signMass,signMass,
  ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
def psi : ℕ × Bool → H
  | (0,_) => e 0
  | (j+1,b) => sign b • e 0 + (1/2:ℝ) • e (j+1)
def phi : ℕ → H
  | 0 => 0
  | j+1 => e j
def exampleModel : KIVModel ℕ (ℕ × Bool) H H := ⟨psi,phi,law,e 0⟩

lemma ae_law_of_atoms {P : O → Prop} (h : ∀ b i, P (obs b i)) : ∀ᵐ o ∂law, P o := by
  rw [law, ae_add_measure_iff]
  constructor <;> apply Measure.ae_sum_iff.2 <;> intro i <;> apply Measure.ae_smul_measure <;>
    simpa using h _ i

lemma zero_moment : ∀ᵐ o ∂law, o.2.2 • phi o.1 = 0 := by
  apply ae_law_of_atoms
  intro b i
  cases i <;> simp [obs,phi]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
lemma atom_summable (f : O → F) (b : Bool) {K : ℝ} (hb : ∀ i, ‖f (obs b i)‖ ≤ K) :
    Summable (fun i => (p i / 2) * ‖f (obs b i)‖) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (by linarith [p_pos i]) (norm_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (hb i) (by linarith [p_pos i]))
    ((p_sum.summable.div_const 2).mul_right K)

lemma integrable_sign (f : O → F) (b : Bool) {K : ℝ} (hb : ∀ i, ‖f (obs b i)‖ ≤ K) :
    Integrable f (signLaw b) := by
  apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
  simpa only [ENNReal.toReal_ofReal (div_nonneg (p_pos _).le (by norm_num : (0:ℝ) ≤ 2))] using
    atom_summable f b hb

lemma integral_law (f : O → F) {K : ℝ} (hb : ∀ b i, ‖f (obs b i)‖ ≤ K) :
    ∫ o, f o ∂law = ∑' i, (p i/2) • (f (obs true i)+f (obs false i)) := by
  rw [law,integral_add_measure (integrable_sign f true (hb true)) (integrable_sign f false (hb false))]
  have step (b : Bool) := hasSum_integral_sum_dirac (f := f) (x := obs b)
    (c := fun i => ENNReal.ofReal (p i/2)) (fun _ => ENNReal.ofReal_ne_top)
    (by simpa only [ENNReal.toReal_ofReal (div_nonneg (p_pos _).le (by norm_num : (0:ℝ) ≤ 2))]
        using atom_summable f b (hb b))
  have h := (step true).add (step false)
  simpa [← smul_add,ENNReal.toReal_ofReal (div_nonneg (p_pos _).le (by norm_num : (0:ℝ) ≤ 2)),signLaw] using h.tsum_eq.symm

end
end UniformKIV.Counterexample
end

section
open scoped InnerProductSpace
open Filter MeasureTheory ProbabilityTheory
namespace UniformKIV.Counterexample
noncomputable section
instance instMeasurableH : MeasurableSpace H := borel H
instance instBorelH : BorelSpace H := ⟨rfl⟩
instance instSepH : TopologicalSpace.SeparableSpace H := by
  let W := Submodule.span ℝ (Set.range basis)
  have hd : Dense (W : Set H) := by
    rw [dense_iff_closure_eq]
    change (W.topologicalClosure : Set H) = Set.univ
    rw [show W.topologicalClosure = ⊤ from basis.dense_span]
    rfl
  exact hd.isSeparable_iff.mp ((Set.countable_range basis).isSeparable.span (R := ℝ))

local notation "e" => basis

lemma conditional_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [TopologicalSpace.SeparableSpace F]
    (f : O → F) (g : ℕ → F) (K : ℝ) (hk : 0 ≤ K)
    (hf : ∀ b j, ‖f (obs b j)‖ ≤ K) (hg : ∀ j, ‖g j‖ ≤ K)
    (hid : ∀ j, g j + g j = f (obs true j) + f (obs false j)) :
    condExp zSigma law f =ᵐ[law] (fun o => g o.1) := by
  have hm : (zSigma : MeasurableSpace O) ≤ inferInstanceAs (MeasurableSpace O) := measurable_fst.comap_le
  have hmeas : Measurable[zSigma] (fun o : O => g o.1) :=
    (Measurable.of_discrete (f := g)).comp (comap_measurable _)
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (μ := law) hm
    ((integrable_sign f true (hf _)).add_measure (integrable_sign f false (hf _)))
  · intro s hs hfin
    exact (Integrable.of_bound (hmeas.mono hm le_rfl).aestronglyMeasurable K
      (ae_of_all _ fun o => hg o.1)).integrableOn
  · intro s hs _
    rw [← integral_indicator (hm _ hs), ← integral_indicator (hm _ hs)]
    obtain ⟨t,ht,rfl⟩ := hs
    rw [integral_law _ (K := K) (fun b j => ?_), integral_law _ (K := K) (fun b j => ?_)]
    · apply tsum_congr
      intro j
      by_cases hj : j ∈ t <;> simp [Set.indicator,obs,hj,hid]
    · exact (norm_indicator_le_norm_self _ _).trans (hf b j)
    · exact (norm_indicator_le_norm_self _ _).trans (hg j)
  · exact hmeas.aestronglyMeasurable

def cm : ℕ → H
  | 0 => e 0
  | j+1 => (1/2:ℝ) • e (j+1)

lemma psi_bound (x) : ‖psi x‖ ≤ 2 := by
  obtain ⟨j,b⟩ := x
  cases j with
  | zero => simp [psi,basis.orthonormal.norm_eq_one]
  | succ j =>
    apply (norm_add_le _ _).trans
    cases b <;> norm_num [norm_smul,sign,basis.orthonormal.norm_eq_one]
lemma phi_bound (i) : ‖phi i‖ ≤ 1 := by cases i <;> simp [phi,basis.orthonormal.norm_eq_one]
lemma cm_bound (i) : ‖cm i‖ ≤ 1 := by cases i <;> norm_num [cm,norm_smul,basis.orthonormal.norm_eq_one]

lemma cme_model : cme exampleModel =ᵐ[law] fun o => cm o.1 := by
  apply conditional_pair (fun o : O => psi o.2.1) cm 2 (by norm_num) (fun b j => psi_bound _) (fun j => (cm_bound j).trans (by norm_num))
  intro j
  cases j <;> simp [cm,obs,psi,exampleModel,sign] <;> abel

lemma residual_atom (b j) : resid exampleModel (obs b j) = if j=0 then sign b else -sign b := by
  classical
  cases j <;> simp [exampleModel,resid,obs,psi,orthonormal_iff_ite.mp basis.orthonormal,inner_add_right,real_inner_smul_right,basis.orthonormal.norm_eq_one]
lemma residual_mean : condExp zSigma law (resid exampleModel) =ᵐ[law] 0 := by
  apply conditional_pair (resid exampleModel) (fun _ => 0) 1 (by norm_num)
  · intro b j
    rw [residual_atom]; split <;> cases b <;> norm_num [sign]
  · simp
  · intro j
    simp [residual_atom,sign]
    split <;> norm_num

lemma noise_model : NoiseFloor exampleModel 1 := by
  constructor
  · norm_num
  have hs : (fun o => resid exampleModel o ^ 2) =ᵐ[law] (fun _ => (1:ℝ)) := by
    apply ae_law_of_atoms
    intro b j
    simp only [residual_atom]
    split <;> cases b <;> norm_num [sign]
  have hm : (zSigma : MeasurableSpace O) ≤ inferInstanceAs (MeasurableSpace O) := measurable_fst.comap_le
  filter_upwards [condExp_congr_ae (m := zSigma) hs] with o ho
  simpa [exampleModel,condExp_const hm] using ho.ge

end
end UniformKIV.Counterexample
end

section
open scoped InnerProductSpace
open UniformKIV
namespace UniformKIV.Counterexample
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem eigen_lower (A : E →L[ℝ] E) (s : ℕ) (hs : 1 ≤ s) (W : Submodule ℝ E)
    (hd : s ≤ Module.finrank ℝ W) (a : ℝ)
    (ha : ∀ x ∈ W, ‖x‖ = 1 → a ≤ ⟪x,A x⟫_ℝ) : a ≤ eigenvalue A s := by
  let Vset := {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ s}
  haveI : Nonempty Vset := ⟨⊥,inferInstance,by simpa using hs⟩
  change a ≤ ⨅ V : Vset, _
  apply le_ciInf
  intro V
  letI : FiniteDimensional ℝ V.1 := V.2.1
  let f : W →ₗ[ℝ] V.1 := V.1.orthogonalProjectionOnto.toLinearMap.comp W.subtype
  have hn : ¬Function.Injective f := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hv := V.2.2
    omega
  obtain ⟨y,hy,hy0⟩ := f.ker.ne_bot_iff.mp (fun he => hn (LinearMap.ker_eq_bot.mp he))
  have hv : (y:E) ∈ V.1ᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hy
  have hp : ‖(y:E)‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hy0 (Subtype.ext h))
  let x := ‖(y:E)‖⁻¹ • (y:E)
  have hx : ‖x‖ = 1 := by simp [x,norm_smul,abs_of_nonneg (norm_nonneg _),hp]
  refine (ha x (W.smul_mem _ y.2) hx).trans (le_ciSup (f := fun v : {v : E // v ∈ V.1ᗮ ∧ ‖v‖=1} => ⟪(v:E), A v⟫_ℝ) ?_ (⟨x,V.1ᗮ.smul_mem _ hv,hx⟩ : {v : E // v ∈ V.1ᗮ ∧ ‖v‖=1}))
  refine ⟨‖A‖,Set.forall_mem_range.2 fun v => ?_⟩
  exact (real_inner_le_norm _ _).trans (by simpa [v.2.2] using A.le_opNorm (v:E))

theorem eigen_upper (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪x,A x⟫_ℝ) (s : ℕ)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V + 1 ≤ s)
    (a : ℝ) (ha : 0 ≤ a) (hub : ∀ x ∈ Vᗮ, ‖x‖ = 1 → ⟪x,A x⟫_ℝ ≤ a) :
    eigenvalue A s ≤ a := by
  unfold eigenvalue
  refine (ciInf_le ?_ ⟨V,inferInstance,hd⟩).trans (Real.iSup_le (fun x => hub x x.2.1 x.2.2) ha)
  exact ⟨0,Set.forall_mem_range.2 fun W => Real.iSup_nonneg fun x => hpos x⟩

variable (b : HilbertBasis ℕ ℝ E) (A : E →L[ℝ] E) (d : ℕ → ℝ)
    (he : ∀ i, A (b i) = d i • b i)

include he in
theorem diagonal_hasSum (x : E) :
    HasSum (fun i => d i * ⟪b i,x⟫_ℝ ^ 2) ⟪x,A x⟫_ℝ := by
  have h := ((b.hasSum_repr x).mapL A).mapL (innerSL ℝ x)
  convert! h using 1
  funext i
  simp [HilbertBasis.repr_apply_apply,he,real_inner_comm x (b i)]
  ring

theorem parseval_hasSum (x : E) :
    HasSum (fun i => ⟪b i,x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq,real_inner_comm x (b _),pow_two] using
    b.hasSum_inner_mul_inner x x

include he in
theorem diagonal_eigen_lower (s : ℕ) (hs : 1 ≤ s) (indices : Fin s ↪ ℕ)
    (a : ℝ) (ha : ∀ j, a ≤ d (indices j)) : a ≤ eigenvalue A s := by
  let W := Submodule.span ℝ (Set.range (fun i => b (indices i)))
  have hdim : s = Module.finrank ℝ W := by
    simpa [W,Function.comp_def,Set.finrank] using (finrank_span_eq_card (b.orthonormal.linearIndependent.comp indices indices.injective)).symm
  apply eigen_lower A s hs W hdim.le a
  intro x hx hnorm
  have hsum := (parseval_hasSum b x).mul_left a
  rw [hnorm,one_pow,mul_one] at hsum
  refine hasSum_le (fun i => ?_) hsum (diagonal_hasSum b A d he x)
  by_cases hmem : i ∈ Set.range indices
  · obtain ⟨j,rfl⟩ := hmem
    exact mul_le_mul_of_nonneg_right (ha _) (sq_nonneg _)
  · have horth : W ≤ (innerSL ℝ (b i)).ker := by
      apply Submodule.span_le.2
      rintro _ ⟨j,rfl⟩
      exact b.orthonormal.inner_eq_zero (fun hij => hmem ⟨j,hij.symm⟩)
    have h0 : ⟪b i,x⟫_ℝ = 0 := horth hx
    simp [h0]

include he in
theorem diagonal_eigen_upper (k : ℕ) (a : ℝ) (h0 : ∀ i, 0 ≤ d i) (ha : 0 ≤ a)
    (ht : ∀ i, k ≤ i → d i ≤ a) : eigenvalue A (k+1) ≤ a := by
  let W := Submodule.span ℝ (Set.range (fun i : Fin k => b i))
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hdim : Module.finrank ℝ W ≤ k := by simpa [W,Function.comp_def,Set.finrank] using
    (finrank_range_le_card (R := ℝ) (fun i : Fin k => b i))
  apply eigen_upper A (fun x => (diagonal_hasSum b A d he x).nonneg (fun i => mul_nonneg (h0 i) (sq_nonneg _)))
    (k+1) W (by omega) a ha
  intro x hx hnorm
  have hsum := (parseval_hasSum b x).mul_left a
  rw [hnorm,one_pow,mul_one] at hsum
  refine hasSum_le (fun i => ?_) (diagonal_hasSum b A d he x) hsum
  by_cases hki : k ≤ i
  · exact mul_le_mul_of_nonneg_right (ht i hki) (sq_nonneg _)
  · have hW : b i ∈ W := Submodule.subset_span ⟨⟨i,by omega⟩,rfl⟩
    have hz := Submodule.inner_right_of_mem_orthogonal hW hx
    simp [hz]

end UniformKIV.Counterexample
end

section
open scoped InnerProductSpace
open Filter MeasureTheory ProbabilityTheory
namespace UniformKIV.Counterexample
noncomputable section
local notation "e" => basis

private lemma mean_apply (a b : O → H) (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (ha : ∀ s j, ‖a (obs s j)‖ ≤ K) (hb : ∀ s j, ‖b (obs s j)‖ ≤ J) (v : H) :
    (∫ o, outer (a o) (b o) ∂law) v =
      ∑' i, (p i / 2) • (⟪b (obs true i),v⟫_ℝ • a (obs true i) +
                          ⟪b (obs false i),v⟫_ℝ • a (obs false i)) := by
  let F := fun o => outer (a o) (b o)
  have bound (s j) : ‖F (obs s j)‖ ≤ K * J := by
    change ‖InnerProductSpace.rankOne ℝ _ _‖ ≤ _
    rw [InnerProductSpace.norm_rankOne]
    exact mul_le_mul (ha s j) (hb s j) (norm_nonneg _) hK
  change (∫ o, F o ∂law) v = _
  have hI : Integrable F law := (integrable_sign F true (bound true)).add_measure (integrable_sign F false (bound false))
  rw [ContinuousLinearMap.integral_apply hI]
  exact integral_law (fun o => F o v) (fun s j => ((F (obs s j)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (bound s j) (norm_nonneg v)))

lemma basis_inner (i j : ℕ) : ⟪e i,e j⟫_ℝ = if i=j then 1 else 0 :=
  orthonormal_iff_ite.mp basis.orthonormal _ _

private lemma const_mean (v : H) : ∑' i, (p i/2) • (v+v) = v := by
  convert! (p_sum.smul_const v).tsum_eq using 1
  · apply tsum_congr; intro i; module
  · simp

private lemma delta_mean (f : ℕ → H) (i : ℕ) (h : ∀ j, j ≠ i → f j = 0) :
    (∑' j, f j) = f i := tsum_eq_single i h

lemma Sz_basis (i : ℕ) : Sz exampleModel (e i) = p (i+1) • e i := by
  simp only [Sz,exampleModel]
  rw [mean_apply (fun o : O => phi o.1) (fun o => phi o.1) 1 1 (by norm_num) (by norm_num)
    (fun _ j => phi_bound j) (fun _ j => phi_bound j)]
  rw [delta_mean _ (i+1)]
  · simp [obs,phi,basis_inner,basis.orthonormal.norm_eq_one]; module
  · intro j hj
    cases j with
    | zero => simp [obs,phi]
    | succ j => simp [obs,phi,basis_inner,basis.orthonormal.norm_eq_one,show j ≠ i by omega]

lemma S_basis_zero : S exampleModel (e 0) = 0 := by
  simp only [S,exampleModel]
  rw [mean_apply (fun o : O => phi o.1) (fun o => psi o.2.1) 1 2 (by norm_num) (by norm_num)
    (fun _ j => phi_bound j) (fun s j => psi_bound (j,s))]
  convert! (tsum_zero (β := ℕ) (α := H)) using 1
  apply tsum_congr
  intro j
  cases j <;> simp [obs,phi,psi,sign,basis_inner,basis.orthonormal.norm_eq_one,inner_add_left,real_inner_smul_left]

lemma S_basis_succ (i : ℕ) : S exampleModel (e (i+1)) = (p (i+1)/2) • e i := by
  simp only [S,exampleModel]
  rw [mean_apply (fun o : O => phi o.1) (fun o => psi o.2.1) 1 2 (by norm_num) (by norm_num)
    (fun _ j => phi_bound j) (fun s j => psi_bound (j,s))]
  rw [delta_mean _ (i+1)]
  · simp [obs,phi,psi,sign,basis_inner,basis.orthonormal.norm_eq_one,inner_add_left,real_inner_smul_left]; module
  · intro j hj
    cases j with
    | zero => simp [obs,phi]
    | succ j => simp [obs,phi,psi,sign,basis_inner,basis.orthonormal.norm_eq_one,inner_add_left,real_inner_smul_left,show j ≠ i by omega]

lemma Sx_basis_zero : Sx exampleModel (e 0) = e 0 := by
  simp only [Sx,exampleModel]
  rw [mean_apply (fun o : O => psi o.2.1) (fun o => psi o.2.1) 2 2 (by norm_num) (by norm_num)
    (fun s j => psi_bound (j,s)) (fun s j => psi_bound (j,s))]
  convert! const_mean (e 0) using 1
  apply tsum_congr
  intro j
  cases j <;> simp [obs,psi,sign,basis_inner,basis.orthonormal.norm_eq_one,inner_add_left,real_inner_smul_left] <;> abel

lemma Sx_basis_succ (i : ℕ) : Sx exampleModel (e (i+1)) = (p (i+1)/4) • e (i+1) := by
  simp only [Sx,exampleModel]
  rw [mean_apply (fun o : O => psi o.2.1) (fun o => psi o.2.1) 2 2 (by norm_num) (by norm_num)
    (fun s j => psi_bound (j,s)) (fun s j => psi_bound (j,s))]
  rw [delta_mean _ (i+1)]
  · simp [obs,psi,sign,basis_inner,basis.orthonormal.norm_eq_one,inner_add_left,real_inner_smul_left]; module
  · intro j hj
    cases j with
    | zero => simp [obs,psi,basis_inner,basis.orthonormal.norm_eq_one]
    | succ j => simp [obs,psi,sign,basis_inner,basis.orthonormal.norm_eq_one,inner_add_left,real_inner_smul_left,show j ≠ i by omega]


def tDiag : ℕ → ℝ
  | 0 => p 0
  | j+1 => p (j+1)/4

lemma T_basis (j : ℕ) : T exampleModel (e j) = tDiag j • e j := by
  have hT : T exampleModel = ∫ o : O, outer (cm o.1) (cm o.1) ∂law := by
    apply integral_congr_ae
    filter_upwards [cme_model] with o ho
    change outer (cme exampleModel o) (cme exampleModel o) = _
    rw [ho]
  rw [hT,mean_apply (fun o : O => cm o.1) (fun o => cm o.1) 1 1 (by norm_num) (by norm_num)
    (fun _ i => cm_bound i) (fun _ i => cm_bound i),delta_mean _ j]
  · cases j <;> simp [obs,cm,tDiag,real_inner_smul_left,basis.orthonormal.norm_eq_one] <;> module
  · intro i hij
    cases i <;> cases j <;> simp_all [obs,cm,real_inner_smul_left,basis_inner,basis.orthonormal.norm_eq_one]

lemma Sstar_basis (j : ℕ) : Sstar exampleModel (e j) = (p (j+1)/2) • e (j+1) := by
  apply basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,Sstar,
    ContinuousLinearMap.adjoint_inner_right]
  cases i with
  | zero => simp [S_basis_zero,real_inner_smul_right,basis_inner]
  | succ i =>
    simp [S_basis_succ,real_inner_smul_left,real_inner_smul_right,basis_inner]
    split <;> simp_all

lemma coord_sz (j : ℕ) (v : H) : ⟪e j,Sz exampleModel v⟫_ℝ = p (j+1) * ⟪e j,v⟫_ℝ := by
  have h := ((basis.hasSum_repr v).mapL (Sz exampleModel)).mapL (innerSL ℝ (e j))
  simp only [innerSL_apply_apply] at h
  rw [← h.tsum_eq, tsum_eq_single j]
  · simp [HilbertBasis.repr_apply_apply,Sz_basis,real_inner_smul_right,basis.orthonormal.norm_eq_one]
    ring
  · intro i hi
    simp [Sz_basis,real_inner_smul_right,basis_inner,Ne.symm hi]

end
end UniformKIV.Counterexample
end

section
open scoped InnerProductSpace
open Filter MeasureTheory ProbabilityTheory
namespace UniformKIV.Counterexample
noncomputable section
local notation "e" => basis

private lemma dense_of_basis {s : Set H} (h : ∀ i, e i ∈ Submodule.span ℝ s) :
    Dense (Submodule.span ℝ s : Set H) := by
  rw [dense_iff_closure_eq]
  change ((Submodule.span ℝ s).topologicalClosure : Set H) = Set.univ
  have hs : Submodule.span ℝ (Set.range basis) ≤ Submodule.span ℝ s :=
    Submodule.span_le.2 (by rintro _ ⟨i,rfl⟩; exact h i)
  have ht : _ = ⊤ := top_unique (basis.dense_span ▸ Submodule.topologicalClosure_mono hs)
  rw [ht]
  rfl

lemma standing : Standing exampleModel 2 1 1 := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure law),Measurable.of_discrete,Measurable.of_discrete,
    by norm_num,by norm_num,by norm_num,psi_bound,phi_bound,?_,?_,?_,residual_mean⟩
  · apply dense_of_basis
    let W := Submodule.span ℝ (Set.range psi)
    have hx : e 0 ∈ W := Submodule.subset_span ⟨(0,true),rfl⟩
    intro i
    cases i with
    | zero => exact hx
    | succ i =>
      have hw : psi (i+1,true) ∈ W := Submodule.subset_span ⟨_,rfl⟩
      have hg := W.smul_mem (2:ℝ) (W.sub_mem hw hx)
      have he : (2:ℝ) • (psi (i+1,true) - e 0) = e (i+1) := by simp [psi,sign]
      exact he ▸ hg
  · exact dense_of_basis fun i => Submodule.subset_span ⟨i+1,rfl⟩
  · apply ae_law_of_atoms
    intro b j
    rw [residual_atom]
    split <;> cases b <;> norm_num [sign]

lemma rpow_one_of_diagonal (A : H →L[ℝ] H) (d : ℕ → ℝ)
    (hd : ∀ i, A (e i) = d i • e i) (v : H) : rpowApply A 1 v = A v := by
  have hspan : ⊤ ≤ (Submodule.span ℝ (Set.range (Subtype.val : Set.range basis → H))).topologicalClosure := by
    simpa only [Subtype.range_coe] using basis.dense_span.ge
  let b := HilbertBasis.mk basis.orthonormal.toSubtypeRange hspan
  have he : ∃ (s : Set H) (b : HilbertBasis s ℝ H), ∀ i, A (b i) = ⟪b i,A (b i)⟫_ℝ • b i := by
    refine ⟨_,b,?_⟩
    intro i
    have hbi : b i = (i:H) := by simp [b]
    rw [hbi]
    rcases i.2 with ⟨j,hj⟩
    rw [← hj,hd]
    simp [real_inner_smul_right,basis.orthonormal.norm_eq_one]
  unfold rpowApply
  rw [dif_pos he]
  convert! ((he.choose_spec.choose.hasSum_repr v).mapL A).tsum_eq using 2
  funext i
  rw [map_smul,HilbertBasis.repr_apply_apply,Real.rpow_one]
  conv_rhs => rw [he.choose_spec.choose_spec i,smul_smul,mul_comm]

end
end UniformKIV.Counterexample
end

section
open scoped InnerProductSpace
namespace UniformKIV.Counterexample
noncomputable section
local notation "e" => basis
local notation "M" => exampleModel

lemma src : SourceCond M 1 ((p 0)⁻¹ • e 0) := by
  refine ⟨by norm_num, le_rfl,?_⟩
  rw [rpow_one_of_diagonal _ _ T_basis,map_smul,T_basis,smul_smul]
  simp [exampleModel,tDiag,(p_pos _).ne']

lemma link : LinkCond M (1/2) (1/2) := by
  refine ⟨le_rfl,by norm_num,by norm_num,?_⟩
  intro h g
  norm_num only [show (1/2:ℝ)+1/2=1 by norm_num]
  rw [rpow_one_of_diagonal _ _ Sz_basis]
  have hnorm : ‖Sstar M g‖^2 = (1/4:ℝ) * ‖Sz M g‖^2 := by
    have hh := parseval_hasSum basis (Sstar M g)
    have hg := (parseval_hasSum basis (Sz M g)).mul_left (1/4:ℝ)
    rw [← hh.tsum_eq,hh.summable.tsum_eq_zero_add,← hg.tsum_eq]
    simp only [Sstar,ContinuousLinearMap.adjoint_inner_right,S_basis_zero,inner_zero_left,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
    apply tsum_congr
    intro i
    simp [S_basis_succ,real_inner_smul_left,coord_sz]
    ring
  have hnorm' : ‖Sstar M g‖ ≤ (1/2:ℝ)*‖Sz M g‖ := by
    nlinarith [norm_nonneg (Sstar M g),norm_nonneg (Sz M g)]
  rw [← ContinuousLinearMap.adjoint_inner_right]
  calc
    _ ≤ ‖h‖ * ‖Sstar M g‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hnorm' (norm_nonneg h)]

private lemma regularized_inv_basis (A : H →L[ℝ] H) (d : ℕ → ℝ)
    (hd : ∀ i, A (e i) = d i • e i) (h0 : ∀ i, 0 ≤ d i) (l : ℝ) (hl : 0 < l) (j : ℕ) :
    Ring.inverse (A+l • 1) (e j) = (d j+l)⁻¹ • e j := by
  let B := A+l • (1 : H →L[ℝ] H)
  have hpos (x : H) : 0 ≤ ⟪x,A x⟫_ℝ :=
    (diagonal_hasSum basis A d hd x).nonneg fun i => mul_nonneg (h0 i) (sq_nonneg _)
  have hu : IsUnit B := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (c := ⟨l,hl.le⟩) _ hl
    intro x
    change ‖x‖^2*l ≤ |⟪A x + l • x,x⟫_ℝ|
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have hp := hpos x
    rw [real_inner_comm (A x) x] at hp
    exact (by linarith : ‖x‖^2*l ≤ ⟪A x,x⟫_ℝ + l*‖x‖^2).trans (le_abs_self _)
  have hj : B ((d j+l)⁻¹ • e j) = e j := by
    change A _ + l • ((d j+l)⁻¹ • e j) = _
    rw [map_smul,hd,smul_smul,smul_smul,← add_smul]
    have hn : d j + l ≠ 0 := by linarith [h0 j]
    field_simp
    module
  have hi := congrArg (fun F : H →L[ℝ] H => F ((d j+l)⁻¹ • e j)) (Ring.inverse_mul_cancel B hu)
  change Ring.inverse B (B _) = _ at hi
  rwa [hj] at hi

lemma Rz_basis (l : ℝ) (hl : 0 < l) (j : ℕ) :
    Rz M l (e j) = (p (j+1)+l)⁻¹ • e j :=
  regularized_inv_basis _ _ Sz_basis (fun i => (p_pos _).le) _ hl _

def td (l : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (p (j+1)/2)^2/(p (j+1)+l)
lemma Tmu_basis (l : ℝ) (hl : 0 < l) (j) :
    Tmu M l (e j) = td l j • e j := by
  cases j with
  | zero => simp [Tmu,S_basis_zero,td]
  | succ i =>
    simp [Tmu,S_basis_succ,map_smul,Rz_basis l hl,Sstar_basis,td,smul_smul]
    module
lemma TmlInv_basis (l : ℝ) (hl : 0 < l) (j) :
    TmlInv M l l (e j) = (td l j+l)⁻¹ • e j := by
  apply regularized_inv_basis _ _ (Tmu_basis l hl) _ _ hl
  intro i
  cases i with
  | zero => simp [td]
  | succ j => exact div_nonneg (sq_nonneg _) (by linarith [p_pos (j+1)])

def traceOp (l : ℝ) :=
  TmlInv M l l ∘L Sstar M ∘L Rz M l ∘L Sz M ∘L Rz M l ∘L S M ∘L TmlInv M l l

def tv (l : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (p (j+1))^3 / (4*((p (j+1))^2/4+l*(p (j+1)+l))^2)

lemma trace_basis (l : ℝ) (hl : 0 < l) (j) : traceOp l (e j) = tv l j • e j := by
  cases j with
  | zero => simp [traceOp,TmlInv_basis l hl,S_basis_zero,tv]
  | succ i =>
    simp only [traceOp,ContinuousLinearMap.comp_apply,TmlInv_basis l hl,map_smul,
      S_basis_succ,Rz_basis l hl,Sz_basis,Sstar_basis,smul_smul,td,tv]
    congr 1
    have hp := p_pos (i+1)
    field_simp
    <;> ring

end
end UniformKIV.Counterexample
end

section
open scoped InnerProductSpace
namespace UniformKIV.Counterexample
noncomputable section
local notation "e" => basis
local notation "M" => exampleModel

lemma diagonal_sorted (A : H →L[ℝ] H) (d : ℕ → ℝ)
    (hd : ∀ i, A (e i) = d i • e i) (h0 : ∀ i, 0 ≤ d i) (hm : Antitone d) (k : ℕ) :
    eigenvalue A (k+1) = d k := by
  apply le_antisymm (diagonal_eigen_upper basis A d hd k (d k) h0 (h0 k) fun i hi => hm hi)
  exact diagonal_eigen_lower basis A d hd (k+1) (by omega) (Fin.valEmbedding) _ (fun j => hm (by exact Nat.le_of_lt_succ j.isLt))

lemma p_anti : Antitone p := by
  intro i j hij
  unfold p raw
  apply mul_le_mul_of_nonneg_left _ c_pos.le
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  exact_mod_cast Nat.add_le_add_right hij 1

lemma p_le_one (i) : p i ≤ 1 := p_sum.tsum_eq ▸ p_sum.summable.le_tsum i (fun j hj => (p_pos j).le)

def xd : ℕ → ℝ
  | 0 => 1
  | i+1 => p (i+1)/4

lemma xd_sorted : Antitone xd := by
  apply antitone_nat_of_succ_le
  intro n
  cases n with
  | zero => dsimp [xd]; linarith [p_le_one 1]
  | succ n => exact div_le_div_of_nonneg_right (p_anti (by omega)) (by norm_num)

def zlo := c*(2:ℝ)^(-(3/2):ℝ)
lemma zlo_pos : 0 < zlo := mul_pos c_pos (by positivity)
lemma zlo_le : zlo ≤ c := by
  unfold zlo
  calc
    _ ≤ c*1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)) c_pos.le
    _ = _ := mul_one _

lemma decay_z : PolyDecay (Sz M) (5/3) 1 zlo c := by
  refine ⟨by norm_num,by norm_num,by norm_num,zlo_pos,zlo_le,?_⟩
  rintro (_|i) hi
  · omega
  rw [diagonal_sorted _ _ Sz_basis (fun j => (p_pos _).le) (fun _ _ hij => p_anti (Nat.succ_le_succ hij))]
  norm_num only [show (-1 / ((5:ℝ)/3 - 1))= -(3/2) by norm_num,mul_one,Nat.cast_succ]
  have hi' : (0:ℝ) < i+1 := by positivity
  constructor
  · unfold zlo p raw
    rw [mul_assoc,← Real.mul_rpow (by norm_num) hi'.le,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)) c_pos.le
  · exact p_anti (Nat.le_succ i)

lemma decay_x : PolyDecay (Sx M) (5/3) 1 (c/4) 1 := by
  have hc : c ≤ 1 := by simpa [p,raw] using p_le_one 0
  refine ⟨by norm_num,by norm_num,by norm_num,by linarith [c_pos],by linarith,?_⟩
  rintro (_|i) hi
  · omega
  have hdiag (j) : Sx M (e j) = xd j • e j := by
    cases j with
    | zero => simpa [xd] using Sx_basis_zero
    | succ j => exact Sx_basis_succ j
  have h0 (j) : 0 ≤ xd j := by
    cases j with
    | zero => norm_num [xd]
    | succ i => exact div_nonneg (p_pos _).le (by norm_num)
  rw [diagonal_sorted _ _ hdiag h0 xd_sorted]
  norm_num only [show (-1 / ((5:ℝ)/3 - 1))= -(3/2) by norm_num,mul_one,one_mul,Nat.cast_succ]
  cases i with
  | zero => norm_num [xd]; linarith
  | succ i =>
    unfold xd p raw
    constructor
    · ring_nf; rfl
    · have hx : 0 < ((i+1:ℕ):ℝ)+1 := by positivity
      nlinarith [Real.rpow_pos_of_pos hx (-(3/2):ℝ),
        mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hx (-(3/2):ℝ)).le]

end
end UniformKIV.Counterexample
end

section
open scoped InnerProductSpace
open Finset
namespace UniformKIV.Counterexample
noncomputable section
local notation "M" => exampleModel
local notation "e" => basis
def lo := c*(6:ℝ)^(-(3/2):ℝ)
lemma lo_pos : 0 < lo := mul_pos c_pos (by positivity)
def cmStrong := lo^3/36
lemma cmStrong_pos : 0 < cmStrong := by unfold cmStrong; have := lo_pos; positivity

lemma trace_entry_nonneg (l : ℝ) (i : ℕ) : 0 ≤ tv l i := by
  cases i with
  | zero => rfl
  | succ j => exact div_nonneg (pow_nonneg (p_pos _).le _) (by positivity)

lemma trace_entry_upper (l : ℝ) (hl : 0 < l) (j : ℕ) : tv l j ≤ p j / l^4 := by
  cases j with
  | zero => exact div_nonneg (p_pos _).le (by positivity)
  | succ j =>
    let x := p (j+1)
    have hx : 0 < x := p_pos _
    have hx1 : x ≤ 1 := p_le_one _
    have hD : l^2 ≤ x^2/4+l*(x+l) := by nlinarith [sq_nonneg x,mul_nonneg hl.le hx.le]
    have hD2 := pow_le_pow_left₀ (sq_nonneg l) hD 2
    have hpow : x^3 ≤ x := by
      calc
        x^3 = x^2*x := by ring
        _ ≤ 1^2*x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hx1 2) hx.le
        _ = _ := by ring
    change x^3 / (4*(x^2/4+l*(x+l))^2) ≤ x / l^4
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right hpow (show 0 ≤ l^4 by positivity),
      mul_le_mul_of_nonneg_left hD2 hx.le, mul_nonneg hx.le (sq_nonneg (x^2/4+l*(x+l)))]

lemma block_mass (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) :
    let k := ⌈l^(-(2/3):ℝ)⌉₊
    ∀ j : ℕ, k ≤ j → j ≤ 2*k → lo*l ≤ p j ∧ p j ≤ l := by
  intro k j hlo hhi
  let z := l^(-(2/3):ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by norm_num)
  have hzp : 0 < z := by linarith
  have h1 : z ≤ (j:ℝ)+1 := by linarith [Nat.le_ceil z,show (k:ℝ) ≤ j by exact_mod_cast hlo]
  have h2 : (j:ℝ)+1 ≤ 6*z := by
    have hk : (k:ℝ) < z+1 := Nat.ceil_lt_add_one hzp.le
    have hj : (j:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hhi
    linarith
  have heq : z^(-(3/2):ℝ) = l := by
    dsimp [z]; rw [← Real.rpow_mul hl.le]; norm_num
  have hc : c ≤ 1 := by simpa [p,raw] using p_le_one 0
  unfold lo p raw
  rw [← heq]
  constructor
  · rw [mul_assoc,← Real.mul_rpow (by norm_num) hzp.le]
    apply mul_le_mul_of_nonneg_left _ c_pos.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
  · calc
      _ ≤ c*z^(-(3/2):ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hzp h1 (by norm_num)) c_pos.le
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hc

lemma trace_entry_lower (l : ℝ) (hl : 0 < l) (j : ℕ) (h0 : j ≠ 0)
    (hlo : lo*l ≤ p j) (hhi : p j ≤ l) : cmStrong/l ≤ tv l j := by
  cases j with
  | zero => contradiction
  | succ j =>
    let x := p (j+1)
    have hx : 0 < x := p_pos _
    change lo*l ≤ x at hlo
    change x ≤ l at hhi
    change cmStrong/l ≤ x^3/(4*(x^2/4+l*(x+l))^2)
    have hlower := pow_le_pow_left₀ (mul_nonneg lo_pos.le hl.le) hlo 3
    have hD : x^2/4+l*(x+l) ≤ 3*l^2 := by
      nlinarith [pow_le_pow_left₀ hx.le hhi 2,mul_le_mul_of_nonneg_left hhi hl.le,sq_nonneg l]
    have hD2 := pow_le_pow_left₀ (by positivity) hD 2
    apply (div_le_div_iff₀ hl (by positivity)).2
    unfold cmStrong
    nlinarith only [mul_le_mul_of_nonneg_right hlower hl.le,
      mul_le_mul_of_nonneg_left hD2 (show 0 ≤ lo^3 by have := lo_pos; positivity)]

lemma strong (l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) : StrongInstrument M l l cmStrong (5/3) := by
  refine ⟨cmStrong_pos,?_⟩
  let A := traceOp l
  let f := fun s : ℕ => if 0<s then eigenvalue A s else 0
  have hf (s : ℕ) : 0 ≤ f s := by
    dsimp [f]; split
    · unfold eigenvalue
      apply Real.iInf_nonneg
      intro V
      apply Real.iSup_nonneg
      intro x
      exact (diagonal_hasSum e _ _ (trace_basis l hl) (x:H)).nonneg fun i => mul_nonneg (trace_entry_nonneg l _) (sq_nonneg _)
    · rfl
  have hs : Summable f := by
    apply (summable_nat_add_iff 1).1
    apply Summable.of_nonneg_of_le (fun i => hf _) _ (p_sum.summable.div_const (l^4))
    intro k
    change (if 0 < k+1 then eigenvalue A (k+1) else 0) ≤ _
    rw [if_pos (Nat.succ_pos k)]
    apply diagonal_eigen_upper e A _ (trace_basis l hl) k _ (trace_entry_nonneg _) (div_nonneg (p_pos _).le (by positivity))
    intro i hi
    exact (trace_entry_upper l hl i).trans (div_le_div_of_nonneg_right (p_anti hi) (by positivity))
  let k := ⌈l^(-(2/3):ℝ)⌉₊
  have hk : 0 < k := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hl _)
  have heig (s : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ k) : cmStrong/l ≤ f s := by
    change _ ≤ ite _ _ _
    rw [if_pos (by omega)]
    let idx : Fin s ↪ ℕ := ⟨fun i => k+i,fun i j hij => Fin.ext (Nat.add_left_cancel hij)⟩
    apply diagonal_eigen_lower e A _ (trace_basis l hl) s hs1 idx
    intro i
    have hm := block_mass l hl hl1 (k+i) (by omega) (by have := i.isLt; omega)
    exact trace_entry_lower l hl _ (by change k+i.val ≠ 0; omega) hm.1 hm.2
  change _ ≤ ∑' s, f s
  have hsum := Finset.sum_le_sum (s := range k) (fun i hi =>
    heig (i+1) (by omega) (Nat.succ_le_of_lt (mem_range.mp hi)))
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  have htail := ((summable_nat_add_iff 1).2 hs).sum_le_tsum (range k) (fun i _ => hf (i+1))
  have hf0 : f 0 = 0 := by simp [f]
  rw [hs.tsum_eq_zero_add,hf0,zero_add]
  apply le_trans _ (hsum.trans htail)
  have hr : l^(-(5/3):ℝ) = l^(-(2/3):ℝ)/l := by
    rw [← Real.rpow_sub_one hl.ne']; congr 1; ring
  rw [hr]
  have hk' := mul_le_mul_of_nonneg_right (Nat.le_ceil (l^(-(2/3):ℝ))) (div_nonneg cmStrong_pos.le hl.le)
  convert! hk' using 1 <;> ring

end
end UniformKIV.Counterexample
end

section
namespace UniformKIV.Counterexample
noncomputable def reg (n : ℕ) : ℝ := (max 2 (n:ℝ)) ^ (-(2/7:ℝ))

theorem rate_window : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * reg n ^ (-((5/3:ℝ) + 2 * (1:ℝ))) ∧
      reg n ^ (-1 : ℝ) * reg n ^ (-(3 * (5/3:ℝ) - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      reg n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      reg n ^ (-4 : ℝ) * reg n ^ (2 * (1:ℝ) - 2 + (5/3:ℝ)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      reg n ^ (-(1 + 2 * (5/3:ℝ))) * reg n ^ (2 * (1:ℝ) - 1 + (5/3:ℝ)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      reg n ^ (-(1 + (5/3:ℝ))) * reg n ^ (-3 / 2 + (5/3:ℝ) / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      reg n ^ (-3 : ℝ) * reg n ^ (-2 + (5/3:ℝ)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      reg n ^ (-(3 / 2 + (5/3:ℝ))) * reg n ^ ((1:ℝ) - 1 + (5/3:ℝ) / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      reg n ^ (-4 / 3 - 2 / 3 * (5/3:ℝ)) * reg n ^ (-4 / 3 + (5/3:ℝ) / 3) ≤ K * (n : ℝ) ^ (1 - ε) := by
  refine ⟨1/42, by norm_num, 256, by norm_num, ?_⟩
  intro n hn
  let x := max 2 (n:ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left ..)
  have hx0 := lt_of_lt_of_le zero_lt_one hx
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hup : x ≤ 2*(n:ℝ) := max_le (by linarith) (by linarith)
  have hsmall (b : ℝ) (hb : b ≤ 1-1/42) :
      x^b ≤ 256*(n:ℝ)^(1-1/42:ℝ) := by
    calc
      x^b ≤ x^(1-1/42:ℝ) := Real.rpow_le_rpow_of_exponent_le hx hb
      _ ≤ (2*(n:ℝ))^(1-1/42:ℝ) := Real.rpow_le_rpow hx0.le hup (by norm_num)
      _ = (2:ℝ)^(1-1/42:ℝ)*(n:ℝ)^(1-1/42:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ _ := by norm_num
  have hbig (b : ℝ) (hb : 1+1/42 ≤ b) :
      (n:ℝ)^(1+1/42:ℝ) ≤ 256*x^b := by
    calc
      _ ≤ x^(1+1/42:ℝ) := Real.rpow_le_rpow (by positivity) (le_max_right ..) (by norm_num)
      _ ≤ x^b := Real.rpow_le_rpow_of_exponent_le hx hb
      _ ≤ _ := by linarith [Real.rpow_pos_of_pos hx0 b]
  simp only [reg, show max 2 (n:ℝ) = x from rfl, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
  repeat' constructor
  all_goals first | apply hbig; norm_num | apply hsmall; norm_num
end UniformKIV.Counterexample
end

section

open UniformKIV MeasureTheory ProbabilityTheory Filter
namespace UniformKIV.Counterexample

variable {Z X H G : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem zero_coverage (M : KIVModel Z X H G) [IsProbabilityMeasure M.P]
    (hzero : ∀ᵐ o ∂M.P, o.2.2 • M.ϕ o.1 = 0) (htarget : M.h0 ≠ 0)
    (n : ℕ) (μ lam χ : ℝ) (hχ : 0 ≤ χ) :
    sampleLaw M n {D | M.h0 ∈ confSet M n D μ lam χ} = 0 := by
  have hc : ∀ᵐ D ∂sampleLaw M n, ∀ i : Fin n, (D i).2.2 • M.ϕ (D i).1 = 0 := by
    apply ae_all_iff.2
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => M.P) (i := i)) hzero
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hc] with D hD
  have hh : hHat M n D μ lam = 0 := by simp [hHat, EnYphi, hD]
  have hr (i) : residHat M n D μ lam i = (D i).2.2 := by simp [residHat,hh]
  have he : EnResPhi M n D μ lam = 0 := by simp [EnResPhi,hr,hD]
  have hv (i) : Vhat M n D μ lam i = 0 := by simp [Vhat,he,hr,hD]
  have hb (hm) : bootB M n D μ lam hm = 0 := by simp [bootB,hv]
  have ht : tHat M n D μ lam χ = 0 := by
    unfold tHat upperQuantile
    apply le_antisymm _ (Real.sInf_nonneg fun t ht => ht.1)
    apply csInf_le ⟨0,fun t ht => ht.1⟩
    refine ⟨le_rfl,?_⟩
    simpa [hb,Measure.map_const,Set.mem_Ioi] using hχ
  rintro ⟨v,_,hy⟩
  exact htarget (by simpa [hh,ht] using hy)

end UniformKIV.Counterexample
end

section

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open UniformKIV UniformKIV.Counterexample

private theorem inference_fails : ¬ (∀ {𝒵 𝒳 Hx Hz : Type} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4)
    (χ : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1),
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      IsValidSet (sampleLaw M n) (fun D => confSet M n D (μ n) (lam n) χ) M.h0 χ (C / n) ∧
      IsSharpSet (sampleLaw M n) (fun D => confSet M n D (μ n) (lam n) χ)
        (fun D => hHat M n D (μ n) (lam n)) M.h0 χ (2 / Real.log n) (C / n)) := by
  intro claim
  let M := exampleModel
  have hr (n : ℕ) : 0 < reg n ∧ reg n < 1 := by
    unfold reg
    have hb : (1:ℝ) < max 2 (n:ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left ..)
    exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg hb (by norm_num)⟩
  obtain ⟨C,N,hcov⟩ := claim M 2 1 1 1 standing noise_model 1 ((p 0)⁻¹ • basis 0) src
    (1/2) (1/2) link (5/3) (5/3) 1 1 (c/4) 1 zlo c decay_x decay_z 1 (by norm_num) le_rfl
    reg reg (fun n => (Real.rpow_one _).symm) ⟨cmStrong,fun n => strong _ (hr n).1 (hr n).2.le⟩
    (by
      refine ⟨1,1,fun n => ⟨(hr n).1,(hr n).2,(hr n).1,(hr n).2,by norm_num,by norm_num,?_,?_⟩⟩
      · norm_num
        nlinarith [mul_nonneg (hr n).1.le (sub_nonneg.mpr (hr n).2.le)]
      · simp)
    (by
      refine ⟨0,fun n _ => ?_⟩
      nlinarith [Real.rpow_pos_of_pos (hr n).1 ((1:ℝ)/2)])
    rate_window (by norm_num) (1/2) (by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*C)
  let n := max N m + 1
  have hn : (0:ℝ) < n := by dsimp [n]; positivity
  have hlarge : 2*C < (n:ℝ) := hm.trans (by exact_mod_cast (show m < n by dsimp [n]; omega))
  have hvalid := (hcov n (by dsimp [n]; omega)).1
  letI : IsProbabilityMeasure M.P := inferInstanceAs (IsProbabilityMeasure law)
  have htarget : M.h0 ≠ 0 := by
    change basis 0 ≠ 0
    exact basis.orthonormal.ne_zero _
  change 1-1/2-C/(n:ℝ) ≤ (sampleLaw M n {D | M.h0 ∈ confSet M n D (reg n) (reg n) (1/2)}).toReal at hvalid
  rw [zero_coverage M zero_moment htarget n (reg n) (reg n) (1/2) (by norm_num),ENNReal.toReal_zero] at hvalid
  have hsmall : C/(n:ℝ) < 1/2 := (div_lt_iff₀ hn).2 (by linarith)
  linarith
end

open UniformKIV Filter MeasureTheory ProbabilityTheory
private theorem validity_of_comparisons (comp : ∀ {𝒵 𝒳 Hx Hz : Type} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4)
    (χ : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1),
    ∃ (a K : ℝ) (d qlo qhi : ℕ → ℝ), 0 < a ∧ 0 < K ∧
      ∀ᶠ n : ℕ in atTop,
        let P := sampleLaw M n
        let t := fun D => tHat M n D (μ n) (lam n) χ
        let e := fun D => Real.sqrt n * ‖M.h0 - hHat M n D (μ n) (lam n)‖
        0 < qlo n ∧ d n / qlo n ≤ K * (n : ℝ) ^ (-a) ∧
        (∃ E : Set (Fin n → 𝒵 × 𝒳 × ℝ), P.real Eᶜ ≤ 1/(n:ℝ) ∧
          ∀ x ∈ E, qlo n - d n ≤ t x ∧ t x ≤ qhi n + d n) ∧
        1 - χ - 2*(1/(n:ℝ)) ≤ P.real {x | e x ≤ qlo n + d n} ∧
        P.real {x | e x ≤ qhi n - d n} ≤ 1 - χ + 2*(1/(n:ℝ))) {𝒵 𝒳 Hx Hz : Type} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4)
    (χ : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      IsValidSet (sampleLaw M n) (fun D => confSet M n D (μ n) (lam n) χ) M.h0 χ (C / n) ∧
      IsSharpSet (sampleLaw M n) (fun D => confSet M n D (μ n) (lam n) χ)
        (fun D => hHat M n D (μ n) (lam n)) M.h0 χ (2 / Real.log n) (C / n) := by
  obtain ⟨a,K,d,l,u,ha,hK,hd⟩ := comp M κx κz σbar σlow hM hNF
    α w0 hA1 β r hA2 ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime
    hA3 hD1 hbias hTable2 hTable3 χ hχ0 hχ1
  have hratio := hd.mono (fun n hh => hh.2.1)
  have hcal := eventually_log_calibration d d l a K ha hK (hd.mono fun n hh => hh.1)
    hratio hratio
  refine ⟨3, eventually_atTop.1 ?_⟩
  filter_upwards [hd, hcal, eventually_ge_atTop (2 : ℕ)] with n hn hc hn2
  obtain ⟨_,_,⟨E,hE,ht⟩,hlo,hhi⟩ := hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  letI : IsProbabilityMeasure M.P := hM.1
  letI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  have hyp := quantile_comparison_inference (sampleLaw M n) (fun D => hHat M n D (μ n) (lam n))
    M.h0 (fun D => tHat M n D (μ n) (lam n) χ) (Real.sqrt n) (1/Real.log n) χ (1/(n:ℝ))
    (d n) (d n) (l n) (l n) (u n) hs (by positivity) hc.2.2 le_rfl hc.1
    ((div_le_iff₀ hc.1).1 hc.2.1) E hE ht hlo hhi
  simpa only [mul_one_div, confSet] using hyp

theorem solution : ¬ (∀ {𝒵 𝒳 Hx Hz : Type} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4)
    (χ : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1),
    ∃ (a K : ℝ) (d qlo qhi : ℕ → ℝ), 0 < a ∧ 0 < K ∧
      ∀ᶠ n : ℕ in atTop,
        let P := sampleLaw M n
        let t := fun D => tHat M n D (μ n) (lam n) χ
        let e := fun D => Real.sqrt n * ‖M.h0 - hHat M n D (μ n) (lam n)‖
        0 < qlo n ∧ d n / qlo n ≤ K * (n : ℝ) ^ (-a) ∧
        (∃ E : Set (Fin n → 𝒵 × 𝒳 × ℝ), P.real Eᶜ ≤ 1/(n:ℝ) ∧
          ∀ x ∈ E, qlo n - d n ≤ t x ∧ t x ≤ qhi n + d n) ∧
        1 - χ - 2*(1/(n:ℝ)) ≤ P.real {x | e x ≤ qlo n + d n} ∧
        P.real {x | e x ≤ qhi n - d n} ≤ 1 - χ + 2*(1/(n:ℝ))) := fun comp => inference_fails (@validity_of_comparisons comp)
