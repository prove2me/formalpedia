-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.algorithm4_success_const
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:08:51.417108+00:00
-- url     : https://prove2.me/submissions/90923175-c08d-46d8-874c-d4dcc3b90287

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
import Definitions.hex_e2.hex_81.Def_QuantumOnePCA369_PauliPCA_Alg4Run
import Theorems.hex_0d.hex_90.Thm_QuantumOnePCA369_PauliPCA_algorithm4_deterministic
import Theorems.hex_27.hex_ba.Thm_QuantumOnePCA369_PauliPCA_algorithm4_layers_prob
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder InnerProductSpace
namespace QuantumOnePCA369.PauliPCA
namespace SCB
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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open MeasureTheory ProbabilityTheory MITMSynthesis
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma braket_eq_inner (a b : ι → ℂ) :
    braket a b = ⟪(WithLp.toLp 2 a : EuclideanSpace ℂ ι), WithLp.toLp 2 b⟫_ℂ := by
  rw [braket, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]
lemma braket_sum (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (u v : ι → ℂ) :
    braket u v = ∑ i, star (braket (⇑(b i)) u) * braket (⇑(b i)) v := by
  rw [braket_eq_inner, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [braket_eq_inner, braket_eq_inner]
  congr 1
  rw [← inner_conj_symm]
  rfl
lemma braket_mulVec_herm (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (u v : ι → ℂ) :
    braket u (A.mulVec v) = braket (A.mulVec u) v := by
  simp only [braket]
  change star u ⬝ᵥ (A *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]
lemma braket_self_re (u : ι → ℂ) : (braket u u).re = normSq2 u := by
  simp [braket, normSq2, Complex.re_sum, Complex.normSq_apply, mul_comm]
lemma braket_smul_right (u v : ι → ℂ) (c : ℂ) : braket u (c • v) = c * braket u v := by
  simp [braket, Finset.mul_sum, mul_left_comm]
lemma braket_smul_left (u v : ι → ℂ) (c : ℂ) : braket (c • u) v = star c * braket u v := by
  simp [braket, Finset.mul_sum, mul_assoc]
lemma braket_rsmul_left (u v : ι → ℂ) (r : ℝ) : braket (r • u) v = (r : ℂ) * braket u v := by
  simp [braket, Finset.mul_sum, mul_assoc, Complex.real_smul]
lemma eig_le_one {n : ℕ} (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ) (ψ : Bits n → ℂ)
    (hψ : normSq2 ψ = 1) (lam : ℝ) (heig : ρ.mulVec ψ = (lam : ℂ) • ψ) : lam ≤ 1 := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  set b := hH.eigenvectorBasis
  have hnn : ∀ j, 0 ≤ hH.eigenvalues j := fun j => hρ.1.eigenvalues_nonneg j
  have htr : ∑ j, hH.eigenvalues j = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have := congrArg Complex.re h
    simpa [Complex.re_sum] using this.symm
  have hle1 : ∀ j, hH.eigenvalues j ≤ 1 := fun j => by
    rw [← htr]; exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)
  set c : (Bits n → ℂ) → Bits n → ℂ := fun u i => braket (⇑(b i)) u
  have hc_mul : ∀ u i, c (ρ.mulVec u) i = (hH.eigenvalues i : ℂ) * c u i := by
    intro u i
    simp only [c]
    rw [braket_mulVec_herm ρ hH, hH.mulVec_eigenvectorBasis, braket_rsmul_left]
  have hq : braket ψ (ρ.mulVec ψ) = ∑ i, (hH.eigenvalues i : ℂ) * (Complex.normSq (c ψ i) : ℂ) := by
    rw [braket_sum b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hc_mul ψ i
    simp only [c] at this ⊢
    rw [this, Complex.normSq_eq_conj_mul_self]
    simp [mul_comm, mul_left_comm]
  have hn : normSq2 ψ = ∑ i, Complex.normSq (c ψ i) := by
    rw [← braket_self_re, braket_sum b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.normSq_eq_conj_mul_self (z := c ψ i)
    simp only [c] at this ⊢
    rw [show star (braket (⇑(b i)) ψ) = (starRingEnd ℂ) (braket (⇑(b i)) ψ) from rfl, ← this,
      Complex.ofReal_re]
  have hlam : (braket ψ (ρ.mulVec ψ)).re = lam := by
    rw [heig, braket_smul_right, Complex.mul_re, braket_self_re, hψ]
    have : (braket ψ ψ).im = 0 := by
      simp [braket, Complex.im_sum, Complex.mul_im, mul_comm]
    rw [this]; simp
  rw [← hlam, hq, Complex.re_sum, ← hψ, hn]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (hle1 i)
lemma exists_orth {n : ℕ} (hn : 1 ≤ n) (ψ : Bits n → ℂ) :
    ∃ w : Bits n → ℂ, braket ψ w = 0 ∧ normSq2 w ≠ 0 := by
  set a : Bits n := fun _ => 0
  set a' : Bits n := fun i => if i.val = 0 then 1 else 0
  have haa : a ≠ a' := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp [a, a'] at this
  by_cases h0 : ψ a = 0 ∧ ψ a' = 0
  · refine ⟨Pi.single a 1, ?_, ?_⟩
    · simp [braket, Pi.single_apply, h0.1]
    · simp [normSq2, Pi.single_apply]
  · refine ⟨fun x => if x = a then star (ψ a') else if x = a' then -star (ψ a) else 0, ?_, ?_⟩
    · unfold braket
      rw [Fintype.sum_eq_add a a' haa]
      · simp [haa.symm, mul_comm]
      · intro x hx
        simp [hx.1, hx.2]
    · intro hz
      apply h0
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ Complex.normSq
          ((fun x => if x = a then star (ψ a') else if x = a' then -star (ψ a) else 0) k) :=
        fun k _ => Complex.normSq_nonneg _
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz a (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz a' (Finset.mem_univ _)
      simp [haa.symm] at h1 h2
      exact ⟨h2, h1⟩
lemma gap_le_one {n : ℕ} (hn : 1 ≤ n) (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : IsDensity ρ)
    (ψ : Bits n → ℂ) (hψ : normSq2 ψ = 1) (lam Δ : ℝ) (heig : ρ.mulVec ψ = (lam : ℂ) • ψ)
    (hgap : ∀ w : Bits n → ℂ, braket ψ w = 0 →
        (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w) : Δ ≤ 1 := by
  obtain ⟨w, hw, hw0⟩ := exists_orth hn ψ
  have hpos : 0 < normSq2 w := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (Ne.symm hw0)
  have h1 := hgap w hw
  have h2 : 0 ≤ (braket w (ρ.mulVec w)).re := by
    have := hρ.1.re_dotProduct_nonneg w
    simpa [braket, dotProduct, mul_comm] using this
  have h3 := eig_le_one ρ hρ ψ hψ lam heig
  nlinarith
theorem weight_nonneg {n : ℕ} {Out : Type} (P : PauliProtocol n Out) {ρ : Matrix (Bits n) (Bits n) ℂ}
    (hρ : ρ.PosSemidef) (r : P.Rand) (y : P.Copy → Bits n) : 0 ≤ P.weight ρ r y := by
  unfold PauliProtocol.weight
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun c _ => born_nonneg hρ _ _)
theorem prob_nonneg {n : ℕ} {Out : Type} (P : PauliProtocol n Out) {ρ : Matrix (Bits n) (Bits n) ℂ}
    (hρ : ρ.PosSemidef) (E : P.Rand → (P.Copy → Bits n) → Prop) : 0 ≤ P.prob ρ E := by
  unfold PauliProtocol.prob
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact weight_nonneg P hρ r y
  · exact le_rfl
theorem prob_mono {n : ℕ} {Out : Type} (P : PauliProtocol n Out) {ρ : Matrix (Bits n) (Bits n) ℂ}
    (hρ : ρ.PosSemidef) (E F : P.Rand → (P.Copy → Bits n) → Prop)
    (h : ∀ r y, E r y → F r y) : P.prob ρ E ≤ P.prob ρ F := by
  unfold PauliProtocol.prob
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hE : E r y
  · rw [if_pos hE, if_pos (h r y hE)]
  · rw [if_neg hE]
    split_ifs
    · exact weight_nonneg P hρ r y
    · exact le_rfl
theorem prob_univ {n : ℕ} {Out : Type} (P : PauliProtocol n Out) {ρ : Matrix (Bits n) (Bits n) ℂ}
    (hρ : IsDensity ρ) [Nonempty P.Rand] (E : P.Rand → (P.Copy → Bits n) → Prop)
    (h : ∀ r y, E r y) : P.prob ρ E = 1 := by
  unfold PauliProtocol.prob
  simp only [if_pos (h _ _)]
  have hy : ∀ r : P.Rand, ∑ y : P.Copy → Bits n, P.weight ρ r y = (Fintype.card P.Rand : ℝ)⁻¹ := by
    intro r
    unfold PauliProtocol.weight
    rw [← Finset.mul_sum]
    have : ∑ y : P.Copy → Bits n, ∏ c, bornProb ρ (P.setting r c) (y c) = 1 := by
      rw [← Fintype.prod_sum (fun c b => bornProb ρ (P.setting r c) b)]
      exact Finset.prod_eq_one fun c _ => born_sum_one hρ _
    rw [this, mul_one]
  simp only [hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card P.Rand : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := P.Rand); positivity
  field_simp
theorem ite_prop2 {α : Type 1} {c : Prop} [Decidable c] (P Q : α) (Φ : α → Prop)
    (hP : c → Φ P) (hQ : ¬c → Φ Q) : Φ (if c then P else Q) := by
  split
  next h => exact hP h
  next h => exact hQ h
theorem tau_nonneg (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ) (hp : 0 < p) (rnd : Alg4Rand n k M p)
    (out : Alg4Copy n k M p → Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ) (j : ℕ) (hj : j < n) :
    0 ≤ alg4Tau ch n k M p δL rnd out ρ j hj := by
  unfold alg4Tau
  refine Finset.sum_nonneg fun s hs => ?_
  have h := (Finset.mem_filter.mp hs).2
  have : 0 < p / 2 ^ (n - (j + 1)) := by positivity
  exact div_nonneg (sq_nonneg _) (by linarith)
end SCB
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace SCB
theorem key_real (n : ℕ) (Δ η ε δ CP k M T : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hη : ε ≤ η) (hδ : 0 < δ) (hδ1 : δ < 1) (hCP : 0 < CP)
    (hk1 : (n : ℝ) * η / (Δ * ε) ≤ k) (hk2 : k ≤ 2 * ((n : ℝ) * η / (Δ * ε)))
    (hM : (18 * CP + 1) * ((n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3)) *
      Real.log ((n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ)) ≤ M)
    (hT : T ≤ CP * k * n * Real.log (k * 2 ^ n / (ε * Δ / n * (δ / n))) / M) :
    (n : ℝ) * (T / Δ ^ 2 + k / Δ * T) ≤ ε := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hη0 : 0 < η := by linarith
  set Z := (n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ) with hZdef
  have hZ2 : 2 ≤ Z := by
    rw [hZdef, le_div_iff₀ (by positivity)]
    have h1 : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ.le hΔ1
    have h2 : 2 * ε ^ 2 ≤ ε := by nlinarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hnR
    calc 2 * (Δ ^ 2 * ε ^ 2 * δ) = Δ ^ 2 * (2 * ε ^ 2) * δ := by ring
      _ ≤ 1 * ε * 1 := by gcongr
      _ = 1 * ε := by ring
      _ ≤ (n : ℝ) ^ 3 * η := by gcongr
  have hl2 := Real.log_two_gt_d9
  set lz := Real.log Z with hlzdef
  have hlz : Real.log 2 ≤ lz := Real.log_le_log (by norm_num) hZ2
  have hlz0 : 0 < lz := by linarith
  set B := (n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3) with hB
  have hB0 : 0 < B := by positivity
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hX1 : 1 ≤ (n : ℝ) * η / (Δ * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hk0 : 0 < k := by linarith
  set W := (2 : ℝ) ^ n * (n : ℝ) ^ 2 / (ε * Δ * δ) with hW
  have hW0 : 0 < W := by positivity
  have harg : k * 2 ^ n / (ε * Δ / n * (δ / n)) = k * W := by
    rw [hW]; field_simp
  have hZW : 2 * ((n : ℝ) * η / (Δ * ε)) * W = 2 ^ (n + 1) * Z := by
    rw [hW, hZdef, pow_succ]; field_simp; ring
  have hla : Real.log (k * 2 ^ n / (ε * Δ / n * (δ / n))) ≤ 3 * n * lz := by
    rw [harg]
    have h1 : k * W ≤ 2 ^ (n + 1) * Z := by
      rw [← hZW]; exact mul_le_mul_of_nonneg_right hk2 hW0.le
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity : (2:ℝ) ^ (n + 1) ≠ 0) (by positivity : Z ≠ 0), Real.log_pow] at h2
    have h3 : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((n + 1 : ℕ) : ℝ) * lz :=
      mul_le_mul_of_nonneg_left hlz (by positivity)
    push_cast at h2 h3
    have h4 : lz ≤ n * lz := le_mul_of_one_le_left hlz0.le hnR
    linarith
  have hT2 : T ≤ 3 * CP * k * n ^ 2 / ((18 * CP + 1) * B) := by
    calc T ≤ CP * k * n * Real.log (k * 2 ^ n / (ε * Δ / n * (δ / n))) / M := hT
      _ ≤ CP * k * n * (3 * n * lz) / M := by gcongr
      _ ≤ CP * k * n * (3 * n * lz) / ((18 * CP + 1) * B * lz) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hM
      _ = 3 * CP * k * n ^ 2 / ((18 * CP + 1) * B) := by field_simp
  have hcoef : 0 ≤ (n : ℝ) * (1 / Δ ^ 2 + k / Δ) := by positivity
  calc (n : ℝ) * (T / Δ ^ 2 + k / Δ * T) = (n : ℝ) * (1 / Δ ^ 2 + k / Δ) * T := by ring
    _ ≤ (n : ℝ) * (1 / Δ ^ 2 + k / Δ) * (3 * CP * k * n ^ 2 / ((18 * CP + 1) * B)) := by gcongr
    _ = 3 * CP * ((k * Δ * ε) * ε + (k * Δ * ε) ^ 2) * ε / ((18 * CP + 1) * n ^ 2 * η ^ 2) := by
        rw [hB]; field_simp
    _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have hq : k * Δ * ε ≤ 2 * n * η := by
          have := hk2; rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this; linarith
        have hq0 : 0 ≤ k * Δ * ε := by positivity
        have hεn : ε ≤ n * η := by nlinarith
        have a1 : (k * Δ * ε) * ε ≤ (2 * n * η) * (n * η) := mul_le_mul hq hεn hε.le (by positivity)
        have a2 : (k * Δ * ε) ^ 2 ≤ (2 * n * η) ^ 2 := pow_le_pow_left₀ hq0 hq 2
        have : 3 * CP * ((k * Δ * ε) * ε + (k * Δ * ε) ^ 2) ≤ (18 * CP + 1) * n ^ 2 * η ^ 2 := by
          calc 3 * CP * ((k * Δ * ε) * ε + (k * Δ * ε) ^ 2)
              ≤ 3 * CP * ((2 * n * η) * (n * η) + (2 * n * η) ^ 2) :=
                mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity)
            _ = 18 * CP * ((n : ℝ) * η) ^ 2 := by ring
            _ ≤ 18 * CP * ((n : ℝ) * η) ^ 2 + ((n : ℝ) * η) ^ 2 := by linarith [sq_nonneg ((n : ℝ) * η)]
            _ = (18 * CP + 1) * n ^ 2 * η ^ 2 := by ring
        have h5 := mul_le_mul_of_nonneg_right this hε.le
        linarith
end SCB
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA.SCB
theorem final_step (CD C₀ ε A B S x : ℝ) (h : 1 - x ≤ CD * (A + B + S)) (h0 : 0 ≤ A + B + S)
    (h1 : A + B + S ≤ 3 * ε) (hC3 : 3 * max CD 0 ≤ C₀) (hε : 0 ≤ ε) : 1 - C₀ * ε ≤ x := by
  have a : CD * (A + B + S) ≤ max CD 0 * (A + B + S) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
  have b : max CD 0 * (A + B + S) ≤ max CD 0 * (3 * ε) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  have c := mul_le_mul_of_nonneg_right hC3 hε
  linarith
theorem ite_mono' {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q} (w : ℝ) (hw : 0 ≤ w) (h : P → Q) :
    @ite ℝ P dP w 0 ≤ @ite ℝ Q dQ w 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h hP)]
  · rw [if_neg hP]; split_ifs <;> linarith
theorem val_bind' {α β : Type} (x : MITMSynthesis.Timed α) (f : α → MITMSynthesis.Timed β) :
    (x >>= f).val = (f x.val).val := rfl
theorem val_op' {α : Type} (a : α) : (QuantumOnePCA369.PauliPCA.op a).val = a := rfl
end QuantumOnePCA369.PauliPCA.SCB
set_option maxHeartbeats 2000000 in
open QuantumOnePCA369.PauliPCA QuantumOnePCA369.PauliPCA.SCB in
theorem solution :
    ∃ CM C₀ : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (ψ : Bits n → ℂ) (lam Δ η ε δ : ℝ),
      1 ≤ n → IsDensity ρ → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 1 - η ≤ lam →
      (∀ w : Bits n → ℂ, braket ψ w = 0 →
        (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w) →
      0 < Δ → 0 < η → 0 < ε → ε ≤ η → 0 < δ →
      1 - δ ≤ (alg4 ch CM n Δ η ε δ).prob ρ
        (fun r y => 1 - C₀ * ε ≤ Complex.normSq (braket ((alg4 ch CM n Δ η ε δ).output r y).toVec ψ)) := by
  obtain ⟨CD, hD⟩ := algorithm4_deterministic
  obtain ⟨CP, hCP, hP⟩ := algorithm4_layers_prob
  refine ⟨18 * CP + 1, max (3 * max CD 0) 2, ?_⟩
  intro ch n ρ ψ lam Δ η ε δ hn hρ hψ heig hlam hgap hΔ hη0 hε hεη hδ
  have hΔ1 : Δ ≤ 1 := gap_le_one hn ρ hρ ψ hψ lam Δ heig hgap
  have hlam1 : lam ≤ 1 := eig_le_one ρ hρ ψ hψ lam heig
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC2 : (2 : ℝ) ≤ max (3 * max CD 0) 2 := le_max_right _ _
  have hC3 : 3 * max CD 0 ≤ max (3 * max CD 0) 2 := le_max_left _ _
  set C₀ := max (3 * max CD 0) 2 with hC₀
  unfold alg4
  refine ite_prop2 _ _ (fun P : PauliProtocol n (VecDesc n) => 1 - δ ≤ P.prob ρ
    (fun r y => 1 - C₀ * ε ≤ Complex.normSq (braket (P.output r y).toVec ψ))) ?_ ?_
  · intro hc
    by_cases hδ1 : 1 ≤ δ
    · exact le_trans (by linarith) (prob_nonneg _ hρ.1 _)
    · have hε1 : 1 ≤ ε := by tauto
      rw [@prob_univ _ _ _ _ hρ ⟨()⟩ _ (fun r y =>
        le_trans (by nlinarith : 1 - C₀ * ε ≤ 0) (Complex.normSq_nonneg _))]
      linarith
  · intro hc
    push_neg at hc
    obtain ⟨hε1, hδ1⟩ := hc
    have hne : Nonempty (Alg4Rand n (alg4k n Δ η ε) (alg4M (18 * CP + 1) n Δ η ε δ) (alg4p n Δ ε)) :=
      ⟨fun _ _ => (⟨0, Matrix.isSymm_zero⟩, 0)⟩
    by_cases hbig : 1 ≤ C₀ * ε
    · rw [@prob_univ _ _ _ _ hρ hne _ (fun r y =>
        le_trans (by linarith : 1 - C₀ * ε ≤ 0) (Complex.normSq_nonneg _))]
      linarith
    · push_neg at hbig
      have hε2 : ε ≤ 1 / 2 := by nlinarith
      set k := alg4k n Δ η ε with hkdef
      set M := alg4M (18 * CP + 1) n Δ η ε δ with hMdef
      set p := alg4p n Δ ε with hpdef
      have hX1 : 1 ≤ (n : ℝ) * η / (Δ * ε) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hk1 : (n : ℝ) * η / (Δ * ε) ≤ k := Nat.le_ceil _
      have hk2 : (k : ℝ) ≤ 2 * ((n : ℝ) * η / (Δ * ε)) := by
        have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ n * η / (Δ * ε) by linarith)
        rw [hkdef]; unfold alg4k; linarith
      have hnk : n ≤ k := by
        have : (n : ℝ) ≤ k := by
          refine le_trans ?_ hk1
          rw [le_div_iff₀ (by positivity)]
          have h1 : Δ * ε ≤ η := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact_mod_cast this
      have hk1' : 1 ≤ k := le_trans hn hnk
      have hp0 : 0 < p := by rw [hpdef]; unfold alg4p; positivity
      have hp1 : p ≤ ε := by
        rw [hpdef]; unfold alg4p; rw [div_le_iff₀ (by positivity)]; nlinarith
      have hlz : 0 < Real.log ((n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ)) := by
        apply Real.log_pos
        rw [lt_div_iff₀ (by positivity), one_mul]
        have h1 : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ.le hΔ1
        have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hnR
        calc Δ ^ 2 * ε ^ 2 * δ < 1 * ε * 1 := by
              have : ε ^ 2 < ε := by nlinarith
              have : Δ ^ 2 * ε ^ 2 ≤ 1 * ε ^ 2 := by gcongr
              nlinarith
          _ = 1 * ε := by ring
          _ ≤ (n : ℝ) ^ 3 * η := by gcongr
      have hMr : (18 * CP + 1) * ((n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3)) *
          Real.log ((n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ)) ≤ M := Nat.le_ceil _
      have hM1 : 1 ≤ M := by
        rw [hMdef]; unfold alg4M
        exact Nat.one_le_ceil_iff.mpr (by positivity)
      have hδL : 0 < δ / n := by positivity
      have hδL1 : δ / n < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hPr := hP ch n ρ k M p (δ / n) hn hρ hk1' hM1 hp0 (by linarith) hδL hδL1
      rw [show (n : ℝ) * (δ / n) = δ by field_simp] at hPr
      have hmain : ∀ (r : Alg4Rand n k M p) (y : Alg4Copy n k M p → Bits n),
          (∀ j : Fin n, (j.val + 1 = n ∨ k < 2 ^ (j.val + 1)) →
            alg4Tau ch n k M p (δ / n) r y ρ j.val j.isLt ≤
              CP * k * n * Real.log (k * 2 ^ n / (p * (δ / n))) / M) →
          1 - C₀ * ε ≤ Complex.normSq (braket ((alg4Final ch n k M p (δ / n) r y).val).toVec ψ) := by
        intro r y hE
        have hDb := hD ch n ρ ψ lam Δ k M p (δ / n) r y hn hρ hψ heig hgap hΔ hnk hp0 (by linarith)
        set T := CP * k * n * Real.log (k * 2 ^ n / (p * (δ / n))) / M with hTdef
        have hT0 : 0 ≤ T := by
          have : 1 ≤ (k : ℝ) * 2 ^ n / (p * (δ / n)) := by
            rw [le_div_iff₀ (by positivity), one_mul]
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk1'
            have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
            have : p * (δ / n) ≤ 1 * 1 := mul_le_mul (by linarith) hδL1.le hδL.le (by norm_num)
            nlinarith
          have := Real.log_nonneg this
          positivity
        have hkey := key_real n Δ η ε δ CP k M T hn hΔ hΔ1 hε hε2 hεη hδ hδ1 hCP hk1 hk2 hMr
          (by rw [hTdef, hpdef]; unfold alg4p; exact le_rfl)
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1'
        have hsum : ∑ j : Fin n, (if j.val + 1 = n then alg4Tau ch n k M p (δ / n) r y ρ j.val j.isLt / Δ ^ 2
              else if k < 2 ^ (j.val + 1) then
                k / Δ * alg4Tau ch n k M p (δ / n) r y ρ j.val j.isLt else 0) ≤
            n * (T / Δ ^ 2 + k / Δ * T) := by
          calc _ ≤ ∑ _j : Fin n, (T / Δ ^ 2 + k / Δ * T) := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hτ := tau_nonneg ch n k M p (δ / n) hp0 r y ρ j.val j.isLt
                have a1 : 0 ≤ T / Δ ^ 2 := by positivity
                have a2 : 0 ≤ (k : ℝ) / Δ * T := by positivity
                split_ifs with h1 h2
                · have := hE j (Or.inl h1)
                  have : alg4Tau ch n k M p (δ / n) r y ρ j.val j.isLt / Δ ^ 2 ≤ T / Δ ^ 2 := by gcongr
                  linarith
                · have := hE j (Or.inr h2)
                  have : (k : ℝ) / Δ * alg4Tau ch n k M p (δ / n) r y ρ j.val j.isLt ≤ k / Δ * T := by
                    gcongr
                  linarith
                · linarith
            _ = n * (T / Δ ^ 2 + k / Δ * T) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum0 : 0 ≤ ∑ j : Fin n, (if j.val + 1 = n then alg4Tau ch n k M p (δ / n) r y ρ j.val j.isLt / Δ ^ 2
              else if k < 2 ^ (j.val + 1) then
                k / Δ * alg4Tau ch n k M p (δ / n) r y ρ j.val j.isLt else 0) := by
          refine Finset.sum_nonneg fun j _ => ?_
          have hτ := tau_nonneg ch n k M p (δ / n) hp0 r y ρ j.val j.isLt
          split_ifs <;> positivity
        have hS1 : (n : ℝ) * p / Δ = ε := by rw [hpdef]; unfold alg4p; field_simp
        have hS2 : (n : ℝ) * (1 - lam) / (Δ * k) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have : (n : ℝ) * η ≤ ε * (Δ * k) := by
            have := hk1; rw [div_le_iff₀ (by positivity)] at this; linarith
          have : (n : ℝ) * (1 - lam) ≤ n * η := by gcongr; linarith
          linarith
        have hS20 : 0 ≤ (n : ℝ) * (1 - lam) / (Δ * k) := by
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)
        exact final_step CD C₀ ε _ _ _ _ hDb (by linarith) (by linarith) hC3 hε.le
      refine le_trans hPr ?_
      unfold PauliProtocol.prob PauliProtocol.weight PauliProtocol.output alg4Proto
      dsimp only
      simp only [SCB.val_bind', SCB.val_op']
      apply Finset.sum_le_sum; intro r _; apply Finset.sum_le_sum; intro y _
      exact ite_mono' _ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.prod_nonneg fun c _ => born_nonneg hρ.1 _ _)) (hmain r y)
