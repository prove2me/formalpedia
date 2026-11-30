-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.algorithm4_layers_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:04:24.955426+00:00
-- url     : https://prove2.me/submissions/643211ed-1e13-480a-86a6-1dc335f16223

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_91.hex_3b.Def_MITMSynthesis_Timed
import Definitions.hex_5e.hex_2e.Def_QuantumOnePCA369_PauliPCA_Cost
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_20.hex_0b.Def_QuantumOnePCA369_PauliPCA_SubspaceTomography
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run
import Theorems.hex_53.hex_61.Thm_QuantumOnePCA369_PauliPCA_subspace_tomography_error_all_k
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace TOMO
structure RoundLaw (S : Type) [Fintype S] where
  w : S → ℝ
  nonneg : ∀ s, 0 ≤ w s
  sum_one : ∑ s, w s = 1
namespace RoundLaw
variable {S : Type} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
noncomputable def pmf (L : RoundLaw S) : PMF S :=
  PMF.ofFintype (fun s => ENNReal.ofReal (L.w s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => L.nonneg s), L.sum_one, ENNReal.ofReal_one])
noncomputable def μ (L : RoundLaw S) : Measure S := L.pmf.toMeasure
instance (L : RoundLaw S) : IsProbabilityMeasure L.μ := by unfold μ; infer_instance
noncomputable def P (L : RoundLaw S) : Measure (ℕ → S) :=
  Measure.infinitePi (fun _ : ℕ => L.μ)
instance (L : RoundLaw S) : IsProbabilityMeasure L.P := by unfold P; infer_instance
lemma μ_singleton (L : RoundLaw S) (s : S) : L.μ {s} = ENNReal.ofReal (L.w s) := by
  unfold μ; rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)]; rfl
lemma integral_μ (L : RoundLaw S) (g : S → ℂ) :
    ∫ s, g s ∂L.μ = ∑ s, (L.w s : ℂ) * g s := by
  unfold μ; rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show L.pmf s = ENNReal.ofReal (L.w s) from rfl, ENNReal.toReal_ofReal (L.nonneg s),
    Complex.real_smul]
def pre (R : ℕ) (ω : ℕ → S) : Fin R → S := fun r => ω r
omit [Fintype S] [DiscreteMeasurableSpace S] in
lemma measurable_pre (R : ℕ) : Measurable (pre (S := S) R) := by
  unfold pre; fun_prop
lemma P_pre_singleton (L : RoundLaw S) (R : ℕ) (v : Fin R → S) :
    L.P (pre R ⁻¹' {v}) = ENNReal.ofReal (∏ r, L.w (v r)) := by
  classical
  have hset : pre R ⁻¹' {v} = Set.pi (↑(Finset.range R))
      (fun i => if h : i < R then ({v ⟨i, h⟩} : Set S) else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_range,
      Set.mem_Iio, pre]
    constructor
    · rintro rfl i hi; rw [dif_pos hi]; rfl
    · intro h; funext r; have := h r r.isLt; rw [dif_pos r.isLt] at this; exact this
  rw [hset, P]
  have hpi := Measure.infinitePi_pi (X := fun _ : ℕ => S) (μ := fun _ : ℕ => L.μ)
    (s := Finset.range R)
    (t := fun i => if h : i < R then ({v ⟨i, h⟩} : Set S) else Set.univ)
    (fun i _ => MeasurableSet.of_discrete)
  rw [hpi]
  rw [Finset.prod_range (fun i => L.μ (if h : i < R then ({v ⟨i, h⟩} : Set S) else Set.univ))]
  rw [ENNReal.ofReal_prod_of_nonneg (fun r _ => L.nonneg _)]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [dif_pos r.isLt, μ_singleton]
lemma sum_ite_eq_P (L : RoundLaw S) (R : ℕ) (E : (Fin R → S) → Prop) [DecidablePred E] :
    ∑ v, (if E v then ∏ r, L.w (v r) else 0) = (L.P (pre R ⁻¹' {v | E v})).toReal := by
  classical
  have : ({v | E v} : Set (Fin R → S)) = ↑(Finset.univ.filter E) := by ext; simp
  rw [this, ← sum_measure_preimage_singleton _
    (fun _ _ => measurable_pre R (MeasurableSet.singleton _))]
  rw [ENNReal.toReal_sum (fun v _ => by rw [P_pre_singleton]; exact ENNReal.ofReal_ne_top)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [P_pre_singleton, ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ => L.nonneg _)]
  · rfl
lemma sum_prod_mul_eq_integral (L : RoundLaw S) (R : ℕ) (F : (Fin R → S) → ℂ) :
    ∑ v, ((∏ r, L.w (v r) : ℝ) : ℂ) * F v = ∫ ω, F (pre R ω) ∂L.P := by
  rw [← integral_map (measurable_pre R).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable]
  rw [integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [measureReal_def, Measure.map_apply (measurable_pre R) (MeasurableSet.singleton _),
    P_pre_singleton, ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ => L.nonneg _),
    Complex.real_smul]
omit [DiscreteMeasurableSpace S] in
lemma map_eval (L : RoundLaw S) (j : ℕ) : L.P.map (fun ω => ω j) = L.μ :=
  Measure.infinitePi_map_eval (fun _ : ℕ => L.μ) j
lemma integral_eval (L : RoundLaw S) (j : ℕ) (g : S → ℂ) :
    ∫ ω, g (ω j) ∂L.P = ∑ s, (L.w s : ℂ) * g s := by
  rw [← integral_μ]
  calc ∫ ω, g (ω j) ∂L.P = ∫ s, g s ∂(L.P.map (fun ω => ω j)) :=
        (integral_map (measurable_pi_apply j).aemeasurable
          (measurable_of_countable g).aestronglyMeasurable).symm
    _ = ∫ s, g s ∂L.μ := by rw [map_eval]
lemma sum_prod_marg (L : RoundLaw S) (R : ℕ) (r : Fin R) (g : S → ℂ) :
    ∑ v : Fin R → S, ((∏ r', L.w (v r') : ℝ) : ℂ) * g (v r) = ∑ s, (L.w s : ℂ) * g s := by
  rw [sum_prod_mul_eq_integral L R (fun v => g (v r))]
  exact integral_eval L r g
lemma integrable_eval (L : RoundLaw S) (j : ℕ) (g : S → ℂ) :
    Integrable (fun ω => g (ω j)) L.P := by
  have hm : MeasurePreserving (fun ω : ℕ → S => ω j) L.P L.μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => L.μ) j
  exact hm.integrable_comp_of_integrable (Integrable.of_finite (f := g))
lemma iIndep {E : Type*} [MeasurableSpace E] (L : RoundLaw S) (F : S → E) :
    iIndepFun (fun j (ω : ℕ → S) => F (ω j)) L.P := by
  unfold P
  exact iIndepFun_infinitePi (P := fun _ : ℕ => L.μ) (X := fun _ => F)
    (fun _ => measurable_of_countable _)
lemma identDistrib {E : Type*} [MeasurableSpace E] (L : RoundLaw S) (F : S → E) (j : ℕ) :
    IdentDistrib (fun ω : ℕ → S => F (ω j)) (fun ω => F (ω 0)) L.P L.P where
  aemeasurable_fst := ((measurable_of_countable F).comp (measurable_pi_apply j)).aemeasurable
  aemeasurable_snd := ((measurable_of_countable F).comp (measurable_pi_apply 0)).aemeasurable
  map_eq := by
    have h : ∀ i, L.P.map (fun ω => F (ω i)) = L.μ.map F := fun i => by
      rw [← map_eval L i, Measure.map_map (measurable_of_countable F) (measurable_pi_apply i)]
      rfl
    rw [h, h]
lemma measurable_eval {E : Type*} [MeasurableSpace E] (F : S → E) (j : ℕ) :
    Measurable (fun ω : ℕ → S => F (ω j)) :=
  (measurable_of_countable F).comp (measurable_pi_apply j)
end RoundLaw
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide
lemma zval1 : (1 : ZMod 2).val = 1 := rfl
lemma zoneone : (1 : ZMod 2) + 1 = 0 := rfl
lemma zone_ne : (1 : ZMod 2) ≠ 0 := by decide
lemma zzero_ne : (0 : ZMod 2) ≠ 1 := by decide
lemma sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) :
    ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f
lemma tensorQ_conjTranspose {n : ℕ} (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorQ M)ᴴ = tensorQ (fun j => (M j)ᴴ) := by
  ext a b
  simp [tensorQ, Matrix.conjTranspose_apply, star_prod]
lemma obs_herm (b : PauliBasis) : b.obsᴴ = b.obs := by
  cases b <;> ext u v <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.obs, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, sgn, zval1,
      zoneone, zone_ne, zzero_ne]
lemma sgn_star (y : ZMod 2) : star (sgn y) = sgn y := by
  rcases zmod2_cases y with rfl | rfl <;> simp [sgn, zval1]
lemma proj_herm (b : PauliBasis) (y : ZMod 2) : (b.proj y)ᴴ = b.proj y := by
  unfold PauliBasis.proj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    obs_herm, Matrix.conjTranspose_one, sgn_star]
  simp
lemma born_cast {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : ρ.IsHermitian)
    (θ : PauliSetting n) (y : Bits n) :
    ((bornProb ρ θ y : ℝ) : ℂ) = (ρ * tensorQ (fun j => (θ j).proj (y j))).trace := by
  unfold bornProb
  apply Complex.conj_eq_iff_re.mp
  change star _ = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, tensorQ_conjTranspose, hρ.eq]
  simp only [proj_herm]
  exact Matrix.trace_mul_comm _ _
lemma tensor_sum {n : ℕ} (θ : PauliSetting n) (h : Fin n → ZMod 2 → ℂ) :
    ∑ y : Bits n, (∏ i, h i (y i)) • tensorQ (fun i => (θ i).proj (y i)) =
      tensorQ (fun i => ∑ β, h i β • (θ i).proj β) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorQ]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]
lemma tensorQ_one {n : ℕ} :
    tensorQ (fun _ : Fin n => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext a b
  simp only [tensorQ, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  congr 1
lemma proj_sum (b : PauliBasis) : ∑ β, b.proj β = 1 := by
  rw [sum_zmod2]
  simp only [PauliBasis.proj, sgn, ZMod.val_zero, zval1, pow_zero, pow_one, one_smul, neg_smul]
  rw [← smul_add]
  ext u v; simp [Matrix.add_apply, Matrix.smul_apply]; ring
theorem born_sum_one_c {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : IsDensity ρ)
    (θ : PauliSetting n) : ∑ y, ((bornProb ρ θ y : ℝ) : ℂ) = 1 := by
  simp only [born_cast hρ.1.isHermitian]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum]
  have := tensor_sum θ (fun _ _ => 1)
  simp only [Finset.prod_const_one, one_smul] at this
  rw [this]
  simp only [proj_sum, tensorQ_one, Matrix.mul_one, hρ.2]
theorem born_sum_one {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : IsDensity ρ)
    (θ : PauliSetting n) : ∑ y, bornProb ρ θ y = 1 := by
  have := born_sum_one_c hρ θ
  rw [← Complex.ofReal_sum] at this
  exact_mod_cast this
noncomputable def pvec : PauliBasis → ZMod 2 → ZMod 2 → ℂ
  | .Z, y => fun a => if a = y then 1 else 0
  | .X, y => fun a => sgn (a * y)
  | .Y, y => fun a => if a = 0 then 1 else Complex.I * sgn y
noncomputable def pcoef : PauliBasis → ℝ
  | .Z => 1
  | .X => 1 / 2
  | .Y => 1 / 2
lemma pcoef_nonneg (b : PauliBasis) : 0 ≤ pcoef b := by
  cases b <;> norm_num [pcoef]
lemma proj_rank_one (b : PauliBasis) (y : ZMod 2) :
    b.proj y = ((pcoef b : ℝ) : ℂ) • Matrix.vecMulVec (pvec b y) (star (pvec b y)) := by
  cases b <;> ext u v <;>
    rcases zmod2_cases y with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.proj, PauliBasis.obs, pauliX, pauliY, pauliZ, pvec, pcoef, sgn, zval1,
      zoneone, zone_ne, zzero_ne, Matrix.vecMulVec_apply] <;> norm_num [Complex.ext_iff]
theorem born_nonneg {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : ρ.PosSemidef)
    (θ : PauliSetting n) (y : Bits n) : 0 ≤ bornProb ρ θ y := by
  set V : Bits n → ℂ := fun a => ∏ j, pvec (θ j) (y j) (a j) with hV
  have ht : tensorQ (fun j => (θ j).proj (y j)) =
      ((∏ j, pcoef (θ j) : ℝ) : ℂ) • Matrix.vecMulVec V (star V) := by
    ext a b
    simp only [tensorQ, proj_rank_one, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.star_apply, hV, star_prod, Complex.ofReal_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hq : (ρ * Matrix.vecMulVec V (star V)).trace = star V ⬝ᵥ (ρ *ᵥ V) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  unfold bornProb
  rw [ht, Matrix.mul_smul, Matrix.trace_smul, hq, smul_eq_mul, Complex.re_ofReal_mul]
  apply mul_nonneg (Finset.prod_nonneg fun j _ => pcoef_nonneg _)
  have h0 := hρ.dotProduct_mulVec_nonneg V
  exact (Complex.nonneg_iff.mp h0).1
end TOMO
end QuantumOnePCA369.PauliPCA
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace QuantumOnePCA369.PauliPCA
namespace LP
theorem prod_union_bound {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (w : ∀ i, Ω i → ℝ) (hw0 : ∀ i a, 0 ≤ w i a) (hw1 : ∀ i, ∑ a, w i a = 1)
    (E : ι → (∀ i, Ω i) → Prop) [∀ i, DecidablePred (E i)] (δ : ι → ℝ)
    (hE : ∀ i (ω : ∀ i, Ω i), ∑ a, (if E i (Function.update ω i a) then 0 else w i a) ≤ δ i) :
    1 - ∑ i, δ i ≤ ∑ ω : (∀ i, Ω i), if (∀ i, E i ω) then ∏ i, w i (ω i) else 0 := by
  classical
  set W : (∀ i, Ω i) → ℝ := fun ω => ∏ i, w i (ω i) with hWdef
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω => Finset.prod_nonneg fun i _ => hw0 i (ω i)
  have hW1 : ∑ ω, W ω = 1 := by
    rw [hWdef]; simp only
    rw [← Fintype.prod_sum (fun i a => w i a)]
    simp [hw1]
  have hbad : ∀ i, ∑ ω, (if E i ω then 0 else W ω) ≤ δ i := by
    intro i
    obtain ⟨a0⟩ : Nonempty (Ω i) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := hw1 i
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact zero_ne_one this
    set e := Equiv.piSplitAt i Ω with he
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (a : Ω i) (r : ∀ j : {j // j ≠ i}, Ω j),
        W (e.symm (a, r)) = w i a * ∏ j : {j // j ≠ i}, w j (r j) := by
      intro a r
      rw [hWdef]; simp only
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
      congr 1
      · simp [he, Equiv.piSplitAt_symm_apply]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp [he, Equiv.piSplitAt_symm_apply, j.2]
    have hupd : ∀ (a : Ω i) (r : ∀ j : {j // j ≠ i}, Ω j),
        e.symm (a, r) = Function.update (e.symm (a0, r)) i a := by
      intro a r
      funext j
      by_cases hj : j = i
      · subst hj; simp [he, Equiv.piSplitAt_symm_apply]
      · simp [he, Equiv.piSplitAt_symm_apply, hj, Function.update_of_ne hj]
    rw [Finset.sum_comm]
    calc ∑ r : (∀ j : {j // j ≠ i}, Ω j), ∑ a : Ω i,
          (if E i (e.symm (a, r)) then 0 else W (e.symm (a, r)))
        = ∑ r : (∀ j : {j // j ≠ i}, Ω j), (∏ j : {j // j ≠ i}, w j (r j)) *
            ∑ a : Ω i, (if E i (Function.update (e.symm (a0, r)) i a) then 0 else w i a) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← hupd, hsplit]
          split_ifs <;> ring
      _ ≤ ∑ r : (∀ j : {j // j ≠ i}, Ω j), (∏ j : {j // j ≠ i}, w j (r j)) * δ i := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact mul_le_mul_of_nonneg_left (hE i _)
            (Finset.prod_nonneg fun j _ => hw0 j.1 (r j))
      _ = δ i := by
          rw [← Finset.sum_mul]
          rw [← Fintype.prod_sum (fun (j : {j // j ≠ i}) a => w j.1 a)]
          simp [hw1]
  have hsplit2 : ∀ ω, (if (∀ i, E i ω) then W ω else 0) ≥ W ω - ∑ i, (if E i ω then 0 else W ω) := by
    intro ω
    by_cases hall : ∀ i, E i ω
    · rw [if_pos hall]
      have : ∑ i, (if E i ω then 0 else W ω) = 0 :=
        Finset.sum_eq_zero fun i _ => if_pos (hall i)
      linarith
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      have : W ω ≤ ∑ i, (if E i ω then 0 else W ω) := by
        have h1 : (if E i ω then 0 else W ω) ≤ ∑ i, (if E i ω then 0 else W ω) :=
          Finset.single_le_sum (f := fun i => if E i ω then 0 else W ω)
            (fun j _ => by split_ifs <;> simp [hW0 ω]) (Finset.mem_univ i)
        rw [if_neg hi] at h1
        exact h1
      linarith
  calc 1 - ∑ i, δ i ≤ ∑ ω, W ω - ∑ i, ∑ ω, (if E i ω then 0 else W ω) := by
        rw [hW1]; linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hbad i]
    _ = ∑ ω, (W ω - ∑ i, (if E i ω then 0 else W ω)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_comm]
    _ ≤ ∑ ω, (if (∀ i, E i ω) then W ω else 0) :=
        Finset.sum_le_sum fun ω _ => hsplit2 ω
end LP
end QuantumOnePCA369.PauliPCA
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace QuantumOnePCA369.PauliPCA.LPB
open MITMSynthesis QuantumOnePCA369.PauliPCA Matrix
theorem tbind_val {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).val = (f x.val).val := rfl
theorem tpure_val {α : Type} (a : α) : (pure a : Timed α).val = a := rfl
theorem funCalcC_val (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).val = fun i j => ∑ l, (ch.eig d A).2 i l * ((g ((ch.eig d A).1 l) : ℝ) : ℂ) *
      star ((ch.eig d A).2 j l) := rfl
theorem funCalcC_herm (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).val.IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [funCalcC_val]
  dsimp only
  rw [star_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring
theorem lepskii_val (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) : ∃ i0 : ℕ, (lepskii ch d M βmin2 βmax2 δ X).val =
      Matrix.of fun a b => ((M : ℂ))⁻¹ * ∑ m : Fin M, (funCalcC ch (clip (Real.sqrt (↑M * (2 ^ i0 * βmin2) /
      Real.log (4 * ↑d * ↑(lepskiiI βmin2 βmax2) / δ)))) (X (i0 * M + ↑m))).val a b :=
  ⟨_, rfl⟩
theorem avg_herm {d M : ℕ} (Y : Fin M → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ m, (Y m).IsHermitian) :
    (Matrix.of fun a b => ((M : ℂ))⁻¹ * ∑ m : Fin M, Y m a b).IsHermitian := by
  refine Matrix.IsHermitian.ext fun b a => ?_
  simp only [Matrix.of_apply]
  rw [star_mul', star_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun m _ => (hY m).apply b a
theorem lepskii_herm (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) : (lepskii ch d M βmin2 βmax2 δ X).val.IsHermitian := by
  obtain ⟨i0, h⟩ := lepskii_val ch d M βmin2 βmax2 δ X
  rw [h]
  exact avg_herm _ fun m => funCalcC_herm ch _ _
theorem alg3Decode_herm (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ) (R : ℕ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (rnd : Fin R → SymF2 m × Bits m)
    (out : Fin R → Bits m → Bits ℓ → Bits n) (s : Bits ℓ) :
    ((alg3Decode ch n ℓ m k₀ k M p δ R U rnd out).val s).IsHermitian := by
  have hX : (alg3Decode ch n ℓ m k₀ k M p δ R U rnd out).val s =
      (lepskii ch k₀ M (alg3BetaMin ℓ k p) (alg3BetaMax k) (δ / 2 ^ ℓ)
        (fun r => if h : r < R then (alg3Rounds n ℓ m k₀ R U rnd out).val ⟨r, h⟩ s else 0)).val := by
    unfold alg3Decode
    simp only [tbind_val]
    simp only [tab, op]
  rw [hX]
  exact lepskii_herm _ _ _ _ _ _ _
theorem headBit_cons {J' : ℕ} (c : ZMod 2) (t : Bits J') :
    headBit (Fin.cons c t : Bits (J' + 1)) = c := by
  unfold headBit
  rw [dif_pos (Nat.succ_pos _)]
  rfl
theorem tailBits_cons {J' : ℕ} (c : ZMod 2) (t : Bits J') :
    tailBits J' (Fin.cons c t : Bits (J' + 1)) = t := by
  funext i
  unfold tailBits
  rw [dif_pos (by omega)]
  rfl
theorem sum_bits_succ {J' : ℕ} (f : Bits (J' + 1) → ℂ) :
    ∑ y, f y = ∑ t : Bits J', (f (Fin.cons 0 t) + f (Fin.cons 1 t)) := by
  rw [← (Fin.consEquiv fun _ => ZMod 2).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Fin.sum_univ_two (fun c : Fin 2 => f (Fin.cons c t))
theorem matMulC_val {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ ℂ)
    (B : Matrix κ μ ℂ) : (matMulC A B).val = A * B := by
  ext i j
  simp [matMulC, tab, sumC, op, Matrix.mul_apply]
theorem iso_entry {ι κ : Type} [Fintype ι] [DecidableEq κ] {U : Matrix ι κ ℂ} (hU : IsIsometry U)
    (i j : κ) : ∑ t, star (U t i) * U t j = if i = j then 1 else 0 := by
  have := congrFun (congrFun hU i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using this
theorem mergeU_iso {J' w : ℕ} (U0 U1 : Matrix (Bits J') (Fin w) ℂ) (h0 : IsIsometry U0)
    (h1 : IsIsometry U1) : IsIsometry (mergeU (J := J' + 1) (J' := J') U0 U1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  unfold IsIsometry
  ext a b
  rw [Matrix.mul_apply, sum_bits_succ]
  simp only [Matrix.conjTranspose_apply, mergeU, headBit_cons, tailBits_cons, Matrix.one_apply]
  by_cases ha : a.val < w <;> by_cases hb : b.val < w
  · simp only [ha, hb, dif_pos, if_true, h10, h10.symm, if_false, star_zero, mul_zero, add_zero]
    rw [iso_entry h0]
    simp [Fin.ext_iff]
  · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true, if_true, h10, h10.symm, if_false,
      star_zero, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    rw [if_neg]
    intro hab; exact hb (hab ▸ ha)
  · simp only [ha, hb, dif_pos, dif_neg, not_false_eq_true, if_true, h10, h10.symm, if_false,
      star_zero, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    rw [if_neg]
    intro hab; exact ha (hab ▸ hb)
  · simp only [ha, hb, dif_neg, not_false_eq_true, if_true, h10, h10.symm, if_false,
      star_zero, mul_zero, zero_mul, zero_add]
    rw [iso_entry h1]
    simp only [Fin.ext_iff]
    congr 1
    apply propext
    omega
theorem mul_cols_iso {ι : Type} [Fintype ι] {w w' : ℕ} (A : Matrix ι (Fin w) ℂ) (E : Matrix (Fin w) (Fin w) ℂ)
    (hA : IsIsometry A) (hE : IsIsometry E) (hw : w' ≤ w) :
    IsIsometry (A * Matrix.of fun (a : Fin w) (b : Fin w') => E a ⟨b.val, lt_of_lt_of_le b.isLt hw⟩) := by
  unfold IsIsometry at *
  have hB : (Matrix.of fun (a : Fin w) (b : Fin w') => E a ⟨b.val, lt_of_lt_of_le b.isLt hw⟩) =
      E.submatrix id (Fin.castLE hw) := rfl
  rw [hB, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.conjTranspose, hA,
    Matrix.one_mul, Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    hE, Matrix.submatrix_one _ (Fin.castLE_injective hw)]
def IsoFam {L J : ℕ} (x : Σ w : ℕ, Bits L → Matrix (Bits J) (Fin w) ℂ) : Prop :=
  ∀ s, IsIsometry (x.2 s)
theorem stages_iso (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) :
    ∀ j, IsoFam (alg4Stages ch n k M p δL rnd out j).val
  | 0 => by
    intro s
    show (Matrix.of fun (_ : Bits 0) (_ : Fin 1) => (1 : ℂ)).conjTranspose *
      (Matrix.of fun (_ : Bits 0) (_ : Fin 1) => (1 : ℂ)) = 1
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp [Matrix.mul_apply]
  | j + 1 => by
    have ih := stages_iso ch n k M p δL rnd out j
    have hM : ∀ s' : Bits (n - (j + 1)), IsIsometry (mergeU (J := j + 1) (J' := j)
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s' 0))
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s' 1))) :=
      fun s' => mergeU_iso _ _ (ih _) (ih _)
    rw [alg4Stages]
    simp only [tbind_val]
    by_cases h : j < n ∧ k < 2 ^ (j + 1)
    · rw [dif_pos h]
      intro s
      simp only [tbind_val, tpure_val]
      have hE := (ch.spec _ _ (alg3Decode_herm ch n (n - (j + 1)) (j + 1)
        (2 * (alg4Stages ch n k M p δL rnd out j).val.fst) k M
        (p / 2 ^ (n - (j + 1))) δL (alg4Rounds n k M p j)
        (fun s => mergeU (J := j + 1) (J' := j)
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s 0))
          ((alg4Stages ch n k M p δL rnd out j).val.snd (childBits (n - j) s 1)))
        (rnd ⟨j, h.1⟩) (fun r x jj => out ⟨⟨j, h.1⟩, (r, x, jj)⟩) s)).1
      have := mul_cols_iso _ _ (hM s) hE (min_le_right k _)
      rw [← matMulC_val] at this
      exact this
    · rw [dif_neg h]
      intro s
      exact hM s
theorem stages_pos (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) (hk : 1 ≤ k) :
    ∀ j, 1 ≤ (alg4Stages ch n k M p δL rnd out j).val.1
  | 0 => le_refl _
  | j + 1 => by
    have ih := stages_pos ch n k M p δL rnd out hk j
    rw [alg4Stages]
    simp only [tbind_val]
    by_cases h : j < n ∧ k < 2 ^ (j + 1)
    · rw [dif_pos h]
      simp only [tbind_val, tpure_val]
      exact le_min hk (by omega)
    · rw [dif_neg h]
      simp only [tpure_val]
      omega
theorem stages_width (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) (hk : 1 ≤ k) :
    ∀ j, j ≤ n → (alg4Stages ch n k M p δL rnd out j).val.1 ≤ k ∧
      (alg4Stages ch n k M p δL rnd out j).val.1 ≤ 2 ^ j
  | 0 => fun _ => ⟨hk, le_refl _⟩
  | j + 1 => fun hj => by
    have ih := stages_width ch n k M p δL rnd out hk j (by omega)
    rw [alg4Stages]
    simp only [tbind_val]
    by_cases h : j < n ∧ k < 2 ^ (j + 1)
    · rw [dif_pos h]
      simp only [tbind_val, tpure_val]
      refine ⟨min_le_left _ _, (min_le_right _ _).trans ?_⟩
      rw [pow_succ]; omega
    · rw [dif_neg h]
      simp only [tpure_val]
      have hjn : j < n := by omega
      have hk2 : 2 ^ (j + 1) ≤ k := by
        by_contra hc; exact h ⟨hjn, by omega⟩
      rw [pow_succ] at hk2 ⊢
      omega
theorem stages_local (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd rnd' : Alg4Rand n k M p) (out out' : Alg4Copy n k M p → Bits n) :
    ∀ j, (∀ t : Fin n, t.val < j → rnd t = rnd' t ∧ ∀ c, out ⟨t, c⟩ = out' ⟨t, c⟩) →
      (alg4Stages ch n k M p δL rnd out j).val = (alg4Stages ch n k M p δL rnd' out' j).val
  | 0 => fun _ => rfl
  | j + 1 => fun h => by
    have ih := stages_local ch n k M p δL rnd rnd' out out' j (fun t ht => h t (by omega))
    rw [alg4Stages, alg4Stages]
    simp only [tbind_val]
    rw [ih]
    by_cases hc : j < n ∧ k < 2 ^ (j + 1)
    · rw [dif_pos hc, dif_pos hc]
      obtain ⟨h1, h2⟩ := h ⟨j, hc.1⟩ (by simp)
      have h3 : (fun r x jj => out ⟨⟨j, hc.1⟩, (r, x, jj)⟩) =
          (fun r x jj => out' ⟨⟨j, hc.1⟩, (r, x, jj)⟩) := by
        funext r x jj; exact h2 _
      rw [h1, h3]
    · rw [dif_neg hc, dif_neg hc]
abbrev SA (n : ℕ) (t : Fin n) : Type := SymF2 (t.val + 1) × Bits (t.val + 1)
abbrev SC (n k M : ℕ) (p : ℝ) (t : Fin n) : Type :=
  Fin (alg4Rounds n k M p t) × Bits (t.val + 1) × Bits (n - (t.val + 1))
abbrev SΩ (n k M : ℕ) (p : ℝ) (t : Fin n) : Type :=
  (Fin (alg4Rounds n k M p t) → SA n t) × (SC n k M p t → Bits n)
noncomputable def wt (n k M : ℕ) (p : ℝ) (ρ : Matrix (Bits n) (Bits n) ℂ) (t : Fin n)
    (a : SΩ n k M p t) : ℝ :=
  (Fintype.card (Fin (alg4Rounds n k M p t) → SA n t) : ℝ)⁻¹ *
    ∏ c : SC n k M p t, bornProb ρ (alg3Setting n (n - (t.val + 1)) (t.val + 1) c.2.1
      ((a.1 c.1).1.1.mulVec c.2.1 + (a.1 c.1).2)) (a.2 c)
def Φ (n k M : ℕ) (p : ℝ) (ω : ∀ t, SΩ n k M p t) :
    Alg4Rand n k M p × (Alg4Copy n k M p → Bits n) :=
  (fun t => (ω t).1, fun c => (ω c.1).2 c.2)
def ΦEquiv (n k M : ℕ) (p : ℝ) :
    (∀ t, SΩ n k M p t) ≃ Alg4Rand n k M p × (Alg4Copy n k M p → Bits n) where
  toFun := Φ n k M p
  invFun q := fun t => (q.1 t, fun c => q.2 ⟨t, c⟩)
  left_inv _ := rfl
  right_inv _ := rfl
theorem wt_nonneg (n k M : ℕ) (p : ℝ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ)
    (t : Fin n) (a : SΩ n k M p t) : 0 ≤ wt n k M p ρ t a :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun c _ => TOMO.born_nonneg hρ.1 _ _)
theorem wt_sum (n k M : ℕ) (p : ℝ) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ)
    (t : Fin n) : ∑ a, wt n k M p ρ t a = 1 := by
  unfold wt
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  have h1 : ∀ a1 : Fin (alg4Rounds n k M p t) → SA n t, ∑ o : SC n k M p t → Bits n,
      ∏ c : SC n k M p t, bornProb ρ (alg3Setting n (n - (t.val + 1)) (t.val + 1) c.2.1
        ((a1 c.1).1.1.mulVec c.2.1 + (a1 c.1).2)) (o c) = 1 := by
    intro a1
    rw [← Fintype.prod_sum (fun (c : SC n k M p t) (y : Bits n) =>
      bornProb ρ (alg3Setting n (n - (t.val + 1)) (t.val + 1) c.2.1
        ((a1 c.1).1.1.mulVec c.2.1 + (a1 c.1).2)) y)]
    simp [TOMO.born_sum_one hρ]
  simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : 0 < Fintype.card (Fin (alg4Rounds n k M p t) → SA n t) :=
    Fintype.card_pos_iff.2 ⟨fun _ => (⟨0, Matrix.isSymm_zero⟩, 0)⟩
  field_simp
theorem weight4_eq (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (ω : ∀ t, SΩ n k M p t) :
    (alg4Proto ch n k M p δL).weight ρ (Φ n k M p ω).1 (Φ n k M p ω).2 =
      ∏ t, wt n k M p ρ t (ω t) := by
  have hc : Fintype.card (alg4Proto ch n k M p δL).Rand =
      ∏ t : Fin n, Fintype.card (Fin (alg4Rounds n k M p t) → SA n t) := by
    show Fintype.card (Alg4Rand n k M p) = _
    exact Fintype.card_pi
  unfold PauliProtocol.weight wt
  rw [hc, Nat.cast_prod, ← Finset.prod_inv_distrib, Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_sigma _
noncomputable instance runFintype (n k M : ℕ) (p : ℝ) :
    Fintype (Alg4Rand n k M p × (Alg4Copy n k M p → Bits n)) :=
  @instFintypeProd _ _ inferInstance inferInstance
theorem prob4_eq (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (ρ : Matrix (Bits n) (Bits n) ℂ)
    (E : Alg4Rand n k M p → (Alg4Copy n k M p → Bits n) → Prop) [∀ r, DecidablePred (E r)] :
    (alg4Proto ch n k M p δL).prob ρ E =
      ∑ ω : (∀ t, SΩ n k M p t),
        if E (Φ n k M p ω).1 (Φ n k M p ω).2 then ∏ t, wt n k M p ρ t (ω t) else 0 := by
  classical
  unfold PauliProtocol.prob
  change (∑ r : Alg4Rand n k M p, ∑ y : Alg4Copy n k M p → Bits n,
      @ite _ (E r y) (Classical.propDecidable _)
        ((alg4Proto ch n k M p δL).weight ρ r y) 0) = _
  rw [← Fintype.sum_prod_type' (γ := ℝ), ← (ΦEquiv n k M p).sum_comp]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with h1 h2 h2
  · exact weight4_eq ch n k M p δL ρ ω
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl
end LPB
end QuantumOnePCA369.PauliPCA
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
namespace QuantumOnePCA369.PauliPCA.LPC
open MITMSynthesis QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.LPB
theorem stage_prob (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p' δL : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hρ : IsDensity ρ) (R : ℕ) (hR : R = alg3R ℓ k M p') (B : ℝ)
    (h : 1 - δL ≤ (alg3Protocol ch n ℓ m k₀ k M p' δL U).prob ρ
      (fun (rnd : Fin (alg3R ℓ k M p') → SymF2 m × Bits m)
          (out : Fin (alg3R ℓ k M p') × Bits m × Bits ℓ → Bits n) =>
        ∑ s ∈ Finset.univ.filter (fun s : Bits ℓ => p' ≤ prefixMass ℓ m ρ s),
            opNorm ((alg3Protocol ch n ℓ m k₀ k M p' δL U).output rnd out s -
                (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 /
              prefixMass ℓ m ρ s ≤ B)) :
    ∑ a : (Fin R → SymF2 m × Bits m) × (Fin R × Bits m × Bits ℓ → Bits n),
      (if (∑ s ∈ Finset.univ.filter (fun s : Bits ℓ => p' ≤ prefixMass ℓ m ρ s),
            opNorm ((alg3Decode ch n ℓ m k₀ k M p' δL R U a.1
                (fun r x j => a.2 (r, x, j))).val s -
              (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 /
            prefixMass ℓ m ρ s ≤ B) then 0 else
        (Fintype.card (Fin R → SymF2 m × Bits m) : ℝ)⁻¹ *
          ∏ c : Fin R × Bits m × Bits ℓ,
            bornProb ρ (alg3Setting n ℓ m c.2.1 ((a.1 c.1).1.1.mulVec c.2.1 + (a.1 c.1).2))
              (a.2 c)) ≤ δL := by
  classical
  subst hR
  set W : (Fin (alg3R ℓ k M p') → SymF2 m × Bits m) ×
      (Fin (alg3R ℓ k M p') × Bits m × Bits ℓ → Bits n) → ℝ := fun a =>
    (Fintype.card (Fin (alg3R ℓ k M p') → SymF2 m × Bits m) : ℝ)⁻¹ *
      ∏ c : Fin (alg3R ℓ k M p') × Bits m × Bits ℓ,
        bornProb ρ (alg3Setting n ℓ m c.2.1 ((a.1 c.1).1.1.mulVec c.2.1 + (a.1 c.1).2)) (a.2 c)
    with hW
  set G : (Fin (alg3R ℓ k M p') → SymF2 m × Bits m) ×
      (Fin (alg3R ℓ k M p') × Bits m × Bits ℓ → Bits n) → Prop := fun a =>
    ∑ s ∈ Finset.univ.filter (fun s : Bits ℓ => p' ≤ prefixMass ℓ m ρ s),
        opNorm ((alg3Decode ch n ℓ m k₀ k M p' δL (alg3R ℓ k M p') U a.1
            (fun r x j => a.2 (r, x, j))).val s -
          (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 /
        prefixMass ℓ m ρ s ≤ B with hG
  have hsum : ∑ a, W a = 1 := by
    rw [hW]; simp only
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    have h1 : ∀ a1 : Fin (alg3R ℓ k M p') → SymF2 m × Bits m,
        ∑ o : Fin (alg3R ℓ k M p') × Bits m × Bits ℓ → Bits n,
        ∏ c : Fin (alg3R ℓ k M p') × Bits m × Bits ℓ,
          bornProb ρ (alg3Setting n ℓ m c.2.1 ((a1 c.1).1.1.mulVec c.2.1 + (a1 c.1).2))
            (o c) = 1 := by
      intro a1
      rw [← Fintype.prod_sum (fun (c : Fin (alg3R ℓ k M p') × Bits m × Bits ℓ) (y : Bits n) =>
        bornProb ρ (alg3Setting n ℓ m c.2.1 ((a1 c.1).1.1.mulVec c.2.1 + (a1 c.1).2)) y)]
      simp [TOMO.born_sum_one hρ]
    simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : 0 < Fintype.card (Fin (alg3R ℓ k M p') → SymF2 m × Bits m) :=
      Fintype.card_pos_iff.2 ⟨fun _ => (⟨0, Matrix.isSymm_zero⟩, 0)⟩
    field_simp
  have hprob : (alg3Protocol ch n ℓ m k₀ k M p' δL U).prob ρ
      (fun (rnd : Fin (alg3R ℓ k M p') → SymF2 m × Bits m)
          (out : Fin (alg3R ℓ k M p') × Bits m × Bits ℓ → Bits n) =>
        ∑ s ∈ Finset.univ.filter (fun s : Bits ℓ => p' ≤ prefixMass ℓ m ρ s),
            opNorm ((alg3Protocol ch n ℓ m k₀ k M p' δL U).output rnd out s -
                (U s).conjTranspose * prefixBlock ℓ m ρ s * U s) ^ 2 /
              prefixMass ℓ m ρ s ≤ B) = ∑ a, (if G a then W a else 0) := by
    unfold PauliProtocol.prob
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  have hsplit : ∑ a, (if G a then 0 else W a) + ∑ a, (if G a then W a else 0) = ∑ a, W a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hprob] at h
  change ∑ a, (if G a then 0 else W a) ≤ δL
  linarith
noncomputable def tauOf (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (j : ℕ)
    (st : Σ w : ℕ, Bits (n - j) → Matrix (Bits j) (Fin w) ℂ)
    (rt : Fin (alg4Rounds n k M p j) → SymF2 (j + 1) × Bits (j + 1))
    (ot : Fin (alg4Rounds n k M p j) × Bits (j + 1) × Bits (n - (j + 1)) → Bits n) : ℝ :=
  ∑ s ∈ Finset.univ.filter
      (fun s : Bits (n - (j + 1)) => p / 2 ^ (n - (j + 1)) ≤ prefixMass (n - (j + 1)) (j + 1) ρ s),
    opNorm ((alg3Decode ch n (n - (j + 1)) (j + 1) (2 * st.1) k M (p / 2 ^ (n - (j + 1))) δL
        (alg4Rounds n k M p j)
        (fun s => mergeU (st.2 (childBits (n - j) s 0)) (st.2 (childBits (n - j) s 1)))
        rt (fun r x jj => ot (r, x, jj))).val s -
      (mergeU (J := j + 1) (st.2 (childBits (n - j) s 0)) (st.2 (childBits (n - j) s 1))).conjTranspose *
        prefixBlock (n - (j + 1)) (j + 1) ρ s *
        mergeU (st.2 (childBits (n - j) s 0)) (st.2 (childBits (n - j) s 1))) ^ 2 /
      prefixMass (n - (j + 1)) (j + 1) ρ s
theorem tau_eq (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n)
    (t : Fin n) :
    alg4Tau ch n k M p δL rnd out ρ t.val t.isLt =
      tauOf ch n k M p δL ρ t.val (alg4St ch n k M p δL rnd out t.val) (rnd t)
        (fun c => out ⟨t, c⟩) := rfl
theorem bound_mono (C : ℝ) (hC : 0 < C) (n k M ℓ : ℕ) (p δL : ℝ) (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hδ : 0 < δL) (hδ1 : δL < 1) (hℓ : ℓ + 1 ≤ n) :
    C * k * (ℓ + 1) * Real.log (k / (p / 2 ^ ℓ * δL)) / M ≤
      C * k * n * Real.log (k * 2 ^ n / (p * δL)) / M := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hℓ' : ((ℓ : ℝ) + 1) ≤ n := by exact_mod_cast hℓ
  have h2l : (0 : ℝ) < 2 ^ ℓ := by positivity
  have h2n : (2 : ℝ) ^ ℓ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpd : 0 < p * δL := mul_pos hp0 hδ
  have heq : (k : ℝ) / (p / 2 ^ ℓ * δL) = k * 2 ^ ℓ / (p * δL) := by field_simp
  have hX1 : 1 ≤ (k : ℝ) * 2 ^ ℓ / (p * δL) := by
    rw [le_div_iff₀ hpd]
    have : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
    nlinarith
  have hL1 : 0 ≤ Real.log (k / (p / 2 ^ ℓ * δL)) := by rw [heq]; exact Real.log_nonneg hX1
  have hL12 : Real.log (k / (p / 2 ^ ℓ * δL)) ≤ Real.log (k * 2 ^ n / (p * δL)) := by
    rw [heq]
    apply Real.log_le_log (by linarith)
    apply div_le_div_of_nonneg_right _ hpd.le
    exact mul_le_mul_of_nonneg_left h2n (by linarith)
  apply div_le_div_of_nonneg_right _ hM'.le
  have hCk : 0 ≤ C * k := by positivity
  have : ((ℓ : ℝ) + 1) * Real.log (k / (p / 2 ^ ℓ * δL)) ≤
      n * Real.log (k * 2 ^ n / (p * δL)) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc ((ℓ : ℝ) + 1) * Real.log (k / (p / 2 ^ ℓ * δL))
        ≤ n * Real.log (k / (p / 2 ^ ℓ * δL)) := mul_le_mul_of_nonneg_right hℓ' hL1
      _ ≤ n * Real.log (k * 2 ^ n / (p * δL)) := mul_le_mul_of_nonneg_left hL12 hn0
  calc C * k * (ℓ + 1) * Real.log (k / (p / 2 ^ ℓ * δL))
      = C * k * ((ℓ + 1) * Real.log (k / (p / 2 ^ ℓ * δL))) := by ring
    _ ≤ C * k * (n * Real.log (k * 2 ^ n / (p * δL))) := mul_le_mul_of_nonneg_left this hCk
    _ = C * k * n * Real.log (k * 2 ^ n / (p * δL)) := by ring
end LPC
end QuantumOnePCA369.PauliPCA
open QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.LPB QuantumOnePCA369.PauliPCA.LPC in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (k M : ℕ) (p δL : ℝ),
      1 ≤ n → IsDensity ρ → 1 ≤ k → 1 ≤ M → 0 < p → p ≤ 1 / 2 → 0 < δL → δL < 1 →
      1 - n * δL ≤ (alg4Proto ch n k M p δL).prob ρ (fun r y =>
        ∀ j : Fin n, (j.val + 1 = n ∨ k < 2 ^ (j.val + 1)) →
          alg4Tau ch n k M p δL r y ρ j.val j.isLt ≤
            C * k * n * Real.log (k * 2 ^ n / (p * δL)) / M) := by
  obtain ⟨C, hC, hall⟩ := subspace_tomography_error_all_k
  refine ⟨C, hC, ?_⟩
  intro ch n ρ k M p δL hn hρ hk hM hp0 hp1 hδ hδ1
  classical
  set B := C * k * n * Real.log (k * 2 ^ n / (p * δL)) / M with hB
  let E : Fin n → (∀ t, SΩ n k M p t) → Prop := fun t ω =>
    (t.val + 1 = n ∨ k < 2 ^ (t.val + 1)) →
      alg4Tau ch n k M p δL (Φ n k M p ω).1 (Φ n k M p ω).2 ρ t.val t.isLt ≤ B
  have hE : ∀ (t : Fin n) (ω : ∀ t, SΩ n k M p t),
      ∑ a, (if E t (Function.update ω t a) then 0 else wt n k M p ρ t a) ≤ δL := by
    intro t ω
    by_cases hc : t.val + 1 = n ∨ k < 2 ^ (t.val + 1)
    swap
    · have : ∀ a, E t (Function.update ω t a) := fun a h => absurd h hc
      simp only [this, if_true, Finset.sum_const_zero]
      exact hδ.le
    set st := alg4St ch n k M p δL (Φ n k M p ω).1 (Φ n k M p ω).2 t.val with hst
    have htau : ∀ a : SΩ n k M p t,
        alg4Tau ch n k M p δL (Φ n k M p (Function.update ω t a)).1
          (Φ n k M p (Function.update ω t a)).2 ρ t.val t.isLt =
        tauOf ch n k M p δL ρ t.val st a.1 a.2 := by
      intro a
      rw [tau_eq]
      have hloc : alg4St ch n k M p δL (Φ n k M p (Function.update ω t a)).1
          (Φ n k M p (Function.update ω t a)).2 t.val = st := by
        apply stages_local
        intro t' ht'
        have hne : t' ≠ t := fun h => by rw [h] at ht'; exact lt_irrefl _ ht'
        refine ⟨?_, fun c => ?_⟩
        · show (Function.update ω t a t').1 = (ω t').1
          rw [Function.update_of_ne hne]
        · show (Function.update ω t a t').2 c = (ω t').2 c
          rw [Function.update_of_ne hne]
      rw [hloc]
      show tauOf ch n k M p δL ρ t.val st (Function.update ω t a t).1
        (fun c => (Function.update ω t a t).2 c) = _
      rw [Function.update_self]
    have hwid := (stages_width ch n k M p δL (Φ n k M p ω).1 (Φ n k M p ω).2 hk t.val
      (by omega)).1
    have hk₀ : 2 * st.1 ≤ 2 * k := by
      have : st.1 ≤ k := hwid
      omega
    have hR : alg4Rounds n k M p t.val =
        alg3R (n - (t.val + 1)) k M (p / 2 ^ (n - (t.val + 1))) := by
      unfold alg4Rounds; rw [if_pos hc]
    have hp'0 : 0 < p / 2 ^ (n - (t.val + 1)) := by positivity
    have hp'1 : p / 2 ^ (n - (t.val + 1)) ≤ 1 / 2 :=
      (div_le_self hp0.le (one_le_pow₀ (by norm_num))).trans hp1
    have hU : ∀ s : Bits (n - (t.val + 1)), IsIsometry (mergeU (J := t.val + 1) (J' := t.val)
        (st.2 (childBits (n - t.val) s 0)) (st.2 (childBits (n - t.val) s 1))) :=
      fun s => mergeU_iso _ _ (stages_iso ch n k M p δL _ _ t.val _)
        (stages_iso ch n k M p δL _ _ t.val _)
    have hall' := (hall ch n (n - (t.val + 1)) (t.val + 1) (2 * st.1) k M
      (p / 2 ^ (n - (t.val + 1))) δL
      (fun s => mergeU (J := t.val + 1) (J' := t.val)
        (st.2 (childBits (n - t.val) s 0)) (st.2 (childBits (n - t.val) s 1))) ρ
      (by omega) hp'0 hp'1 hk hk₀ hM hU hρ).2.2 hδ
    have hstage := stage_prob ch n (n - (t.val + 1)) (t.val + 1) (2 * st.1) k M
      (p / 2 ^ (n - (t.val + 1))) δL
      (fun s => mergeU (J := t.val + 1) (J' := t.val)
        (st.2 (childBits (n - t.val) s 0)) (st.2 (childBits (n - t.val) s 1))) ρ hρ
      (alg4Rounds n k M p t.val) hR _ hall'
    have hmono := bound_mono C hC n k M (n - (t.val + 1)) p δL hk hM hp0 hp1 hδ hδ1 (by omega)
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) hstage
    show (if E t (Function.update ω t a) then 0 else wt n k M p ρ t a) ≤ _
    by_cases hEa : E t (Function.update ω t a)
    · rw [if_pos hEa]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun c _ => TOMO.born_nonneg hρ.1 _ _)
    · rw [if_neg hEa]
      have hbig : ¬ tauOf ch n k M p δL ρ t.val st a.1 a.2 ≤ B := by
        intro h; apply hEa; intro _; rw [htau a]; exact h
      rw [if_neg]
      · rfl
      · intro hsm
        apply hbig
        exact le_trans hsm hmono
  have key := LP.prod_union_bound (wt n k M p ρ) (wt_nonneg n k M p ρ hρ) (wt_sum n k M p ρ hρ)
    E (fun _ => δL) hE
  refine le_trans ?_ (le_of_eq (prob4_eq ch n k M p δL ρ _).symm)
  refine le_trans (le_of_eq ?_) (le_trans key (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)))
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · split_ifs <;> first | rfl | contradiction | (exfalso; simp_all)
