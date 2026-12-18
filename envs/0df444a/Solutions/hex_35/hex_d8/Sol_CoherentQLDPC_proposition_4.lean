-- Prove2me | solution 1 for CoherentQLDPC.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:27:34.719503+00:00
-- url     : https://prove2.me/submissions/4b2cf2e0-7cd6-4e8e-afd3-8fbc64858f99

import Mathlib
import Definitions.hex_b1.hex_5c.Def_CoherentQLDPC_Noise

open Matrix

open CoherentQLDPC

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace P4

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

def mergeS (S : Finset (Fin n)) (a : ↥S → Fin 2) (x : Qb n) : Qb n :=
  fun i => if h : i ∈ S then a ⟨i, h⟩ else x i

def splitE (S : Finset (Fin n)) : Qb n ≃ (↥Sᶜ → Fin 2) × (↥S → Fin 2) where
  toFun x := (restr Sᶜ x, restr S x)
  invFun p := fun i => if h : i ∈ S then p.2 ⟨i, h⟩ else p.1 ⟨i, Finset.mem_compl.mpr h⟩
  left_inv x := by
    funext i
    simp only [restr]
    split_ifs <;> rfl
  right_inv p := by
    obtain ⟨c, a⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext ⟨i, hi⟩
      have : i ∉ S := Finset.mem_compl.mp hi
      simp [restr, this]
    · funext ⟨i, hi⟩
      simp [restr, hi]

lemma sum_merge (S : Finset (Fin n)) (x : Qb n) (g : (↥S → Fin 2) → Qb n → ℂ) :
    ∑ x' : Qb n, (if (∀ i, i ∉ S → x i = x' i) then g (restr S x') x' else 0) =
      ∑ a : ↥S → Fin 2, g a (mergeS S a x) := by
  classical
  rw [← Equiv.sum_comp (splitE S).symm, Fintype.sum_prod_type,
    Finset.sum_eq_single (restr Sᶜ x)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : (splitE S).symm (restr Sᶜ x, a) = mergeS S a x := by
      funext i
      simp only [splitE, Equiv.coe_fn_symm_mk, mergeS, restr]
    rw [e1, if_pos]
    · congr 1
      funext ⟨i, hi⟩
      simp [mergeS, restr, hi]
    · intro i hi
      simp [mergeS, hi]
  · intro c _ hc
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    intro h
    apply hc
    funext ⟨i, hi⟩
    have hiS : i ∉ S := Finset.mem_compl.mp hi
    have := h i hiS
    simp only [splitE, Equiv.coe_fn_symm_mk, hiS, dif_neg, not_false_eq_true] at this
    simp only [restr]
    exact this.symm
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def extOp (S : Finset (Fin n)) (K : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => if (∀ i, i ∉ S → x i = y i) then K (restr S x) (restr S y) else 0

lemma extOp_mul (S : Finset (Fin n)) (A B : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    extOp S (A * B) = extOp S A * extOp S B := by
  ext x y
  simp only [extOp, Matrix.of_apply, Matrix.mul_apply]
  have h := sum_merge S x (fun a z => A (restr S x) a *
    (if (∀ i, i ∉ S → z i = y i) then B (restr S z) (restr S y) else 0))
  rw [show (∑ z : Qb n, (if (∀ i, i ∉ S → x i = z i) then A (restr S x) (restr S z) else 0) *
      (if (∀ i, i ∉ S → z i = y i) then B (restr S z) (restr S y) else 0)) =
      ∑ z : Qb n, (if (∀ i, i ∉ S → x i = z i) then A (restr S x) (restr S z) *
        (if (∀ i, i ∉ S → z i = y i) then B (restr S z) (restr S y) else 0) else 0) by
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp]
  rw [h]
  have hr : ∀ a : ↥S → Fin 2, restr S (mergeS S a x) = a := by
    intro a; funext ⟨i, hi⟩; simp [mergeS, restr, hi]
  by_cases hxy : ∀ i, i ∉ S → x i = y i
  · rw [if_pos hxy]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_pos, hr]
    intro i hi
    simp only [mergeS, hi, dif_neg, not_false_eq_true]
    exact hxy i hi
  · rw [if_neg hxy]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [if_neg, mul_zero]
    intro h'
    apply hxy
    intro i hi
    have := h' i hi
    simp only [mergeS, hi, dif_neg, not_false_eq_true] at this
    exact this

lemma extOp_one (S : Finset (Fin n)) : extOp S (1 : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) = 1 := by
  ext x y
  simp only [extOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exfalso; apply hxy; funext i
      by_cases hi : i ∈ S
      · have := congrFun h2 ⟨i, hi⟩; simpa [restr] using this
      · exact h1 i hi
    · rfl
    · rfl

lemma extOp_add (S : Finset (Fin n)) (A B : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    extOp S (A + B) = extOp S A + extOp S B := by
  ext x y; simp only [extOp, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma extOp_smul (S : Finset (Fin n)) (c : ℂ) (A : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    extOp S (c • A) = c • extOp S A := by
  ext x y; simp only [extOp, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

lemma extOp_star (S : Finset (Fin n)) (A : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    extOp S (star A) = star (extOp S A) := by
  ext x y
  simp only [extOp, Matrix.of_apply, Matrix.star_apply, star_eq_conjTranspose,
    Matrix.conjTranspose_apply]
  have : (∀ i, i ∉ S → x i = y i) ↔ (∀ i, i ∉ S → y i = x i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases h : ∀ i, i ∉ S → x i = y i
  · rw [if_pos h, if_pos (this.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h')), star_zero]

lemma extOp_injective (S : Finset (Fin n)) : Function.Injective (extOp S) := by
  intro A B hAB
  ext a b
  have := congrFun (congrFun hAB (mergeS S a (fun _ => 0))) (mergeS S b (fun _ => 0))
  simp only [extOp, Matrix.of_apply] at this
  have hr : ∀ c : ↥S → Fin 2, restr S (mergeS S c (fun _ => 0)) = c := by
    intro c; funext ⟨i, hi⟩; simp [mergeS, restr, hi]
  have hc : ∀ i, i ∉ S → mergeS S a (fun _ => 0) i = mergeS S b (fun _ => 0) i := by
    intro i hi; simp [mergeS, hi]
  rw [if_pos hc, if_pos hc, hr, hr] at this
  exact this

noncomputable def extHom (S : Finset (Fin n)) :
    Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ →⋆ₐ[ℂ] QOp n where
  toFun := extOp S
  map_one' := extOp_one S
  map_mul' := extOp_mul S
  map_zero' := by ext x y; simp [extOp]
  map_add' := extOp_add S
  commutes' := fun c => by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [extOp_smul, extOp_one]
  map_star' := extOp_star S

lemma supported_extOp {O : QOp n} {S : Finset (Fin n)} (h : SupportedOn O S) :
    ∃ f, O = extOp S f := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, by ext x y; rw [hf]; rfl⟩

lemma extOp_supported (S : Finset (Fin n)) (f : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    SupportedOn (extOp S f) S := ⟨f, fun x y => rfl⟩


lemma log_supported (S : Finset (Fin n)) (e : QOp n) (he : e ∈ unitary (QOp n))
    (hS : SupportedOn e S) :
    ∃ h : QOp n, h.IsHermitian ∧ opNorm h ≤ 1 / 2 ∧ SupportedOn h S ∧
      NormedSpace.exp ((-(Complex.I * ((2 * Real.pi : ℝ) : ℂ))) • h) = e := by
  obtain ⟨f, rfl⟩ := supported_extOp hS
  set fn : ℂ → ℂ := fun z => ((-(Complex.arg z) / (2 * Real.pi) : ℝ) : ℂ) with hfn
  have hfu : f ∈ unitary (Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) := by
    rw [Unitary.mem_iff] at he ⊢
    constructor
    · apply extOp_injective S
      rw [extOp_mul, extOp_star, extOp_one]; exact he.1
    · apply extOp_injective S
      rw [extOp_mul, extOp_star, extOp_one]; exact he.2
  have hnf : IsStarNormal f := isStarNormal_of_mem_unitary hfu
  have hne : IsStarNormal (extOp S f) := isStarNormal_of_mem_unitary he
  have hcont : ∀ a : QOp n, ∀ g : ℂ → ℂ, ContinuousOn g (spectrum ℂ a) := fun a g =>
    (Matrix.finite_spectrum a).continuousOn _
  have hcont' : ∀ g : ℂ → ℂ, ContinuousOn g (spectrum ℂ f) := fun g =>
    (Matrix.finite_spectrum f).continuousOn _
  have hφc : Continuous (extHom S) :=
    LinearMap.continuous_of_finiteDimensional (extHom S).toAlgHom.toLinearMap
  refine ⟨cfc fn (extOp S f), ?_, ?_, ?_, ?_⟩
  · show star (cfc fn (extOp S f)) = cfc fn (extOp S f)
    rw [← cfc_star]
    congr 1
    funext z
    simp [hfn]
  · show ‖cfc fn (extOp S f)‖ ≤ 1 / 2
    refine norm_cfc_le (by norm_num) fun z _ => ?_
    simp only [hfn, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [div_le_iff₀ (by positivity)]
    have := Complex.abs_arg_le_pi z
    linarith
  · have : cfc fn (extOp S f) = extOp S (cfc fn f) := by
      have := StarAlgHom.map_cfc (extHom S) fn f (hcont' fn) hφc hnf hne
      exact this.symm
    rw [this]
    exact extOp_supported S _
  · set c : ℂ := -(Complex.I * ((2 * Real.pi : ℝ) : ℂ)) with hc
    rw [← cfc_smul c fn (extOp S f) (hcont _ _)]
    rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) (p := IsStarNormal)
      (a := cfc (fun x => c • fn x) (extOp S f)) (cfc_predicate _ _)]
    rw [← cfc_comp NormedSpace.exp (fun x => c • fn x) (extOp S f) hne
      NormedSpace.exp_continuous.continuousOn (hcont _ _)]
    conv_rhs => rw [← cfc_id' ℂ (extOp S f) hne]
    refine cfc_congr fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by
      have := spectrum.subset_circle_of_unitary (𝕜 := ℂ) he hz
      simpa using this
    simp only [Function.comp_apply, hfn, smul_eq_mul, hc]
    rw [← Complex.exp_eq_exp_ℂ]
    have e1 : -(Complex.I * ((2 * Real.pi : ℝ) : ℂ)) * ((-(Complex.arg z) / (2 * Real.pi) : ℝ) : ℂ) =
        (Complex.arg z : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [e1]
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1] at this
    simpa using this


lemma extHom_injective (S : Finset (Fin n)) : Function.Injective (extHom S) := extOp_injective S

lemma exp_scalar_one {ι : Type} [Fintype ι] [DecidableEq ι] (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix ι ι ℂ)) = NormedSpace.exp z • (1 : Matrix ι ι ℂ) := by
  have h1 : z • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ => z) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, Matrix.exp_diagonal]
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]

lemma log_nonscalar (S : Finset (Fin n)) (hSne : S.Nonempty) (e : QOp n)
    (he : e ∈ unitary (QOp n)) (hS : SupportedOn e S) :
    ∃ h : QOp n, h.IsHermitian ∧ opNorm h ≤ 1 ∧ SupportedOn h S ∧ (∀ c : ℂ, h ≠ c • 1) ∧
      NormedSpace.exp ((-(Complex.I * ((2 * Real.pi : ℝ) : ℂ))) • h) = e := by
  set t : ℂ := -(Complex.I * ((2 * Real.pi : ℝ) : ℂ)) with ht
  by_cases hsc : ∃ μ : ℂ, e = μ • 1
  · obtain ⟨μ, rfl⟩ := hsc
    have hμ : ‖μ‖ = 1 := by
      have h1 := (Unitary.mem_iff.mp he).1
      rw [star_smul, star_one, smul_mul_smul, Matrix.one_mul] at h1
      have h2 : star μ * μ = 1 := by
        have := congrFun (congrFun h1 (fun _ => 0)) (fun _ => 0)
        simpa [Matrix.smul_apply, Matrix.one_apply] using this
      have h3 : (‖μ‖ : ℂ) ^ 2 = 1 := by
        rw [← Complex.conj_mul', ← h2]; rfl
      have h4 : ‖μ‖ ^ 2 = 1 := by exact_mod_cast h3
      nlinarith [norm_nonneg μ]
    set c : ℝ := -(Complex.arg μ) / (2 * Real.pi) with hc
    have hcb : |c| ≤ 1 / 2 := by
      rw [hc, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        div_le_iff₀ (by positivity)]
      have := Complex.abs_arg_le_pi μ
      linarith
    set c' : ℝ := if 0 ≤ c then c - 1 else c + 1 with hc'
    have hc'b : |c'| ≤ 1 := by
      rw [hc']
      split_ifs with h0
      · rw [abs_le] at hcb ⊢; constructor <;> linarith
      · rw [abs_le] at hcb ⊢; constructor <;> linarith
    have hcc' : c' ≠ c := by
      rw [hc']; split_ifs <;> intro h <;> linarith
    obtain ⟨i0, hi0⟩ := hSne
    set a0 : ↥S → Fin 2 := fun _ => 0
    set a1 : ↥S → Fin 2 := fun _ => 1
    have ha01 : a1 ≠ a0 := by
      intro h
      have := congrFun h ⟨i0, hi0⟩
      simp [a0, a1] at this
    set d : (↥S → Fin 2) → ℂ := fun a => ((if a = a0 then c' else c : ℝ) : ℂ) with hd
    set D : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ := Matrix.diagonal d with hD
    have hexpμ : ∀ x : ℝ, (x = c ∨ x = c') → NormedSpace.exp (t * (x : ℂ)) = μ := by
      intro x hx
      rw [← Complex.exp_eq_exp_ℂ]
      have hbase : Complex.exp (t * (c : ℂ)) = μ := by
        have e1 : t * (c : ℂ) = (Complex.arg μ : ℂ) * Complex.I := by
          rw [ht, hc]; push_cast; field_simp
        rw [e1]
        have := Complex.norm_mul_exp_arg_mul_I μ
        rw [hμ] at this
        simpa using this
      rcases hx with rfl | rfl
      · exact hbase
      · rw [hc']
        split_ifs
        · have : t * (((c - 1 : ℝ)) : ℂ) = t * (c : ℂ) + 2 * Real.pi * Complex.I := by
            rw [ht]; push_cast; ring
          rw [this, Complex.exp_add, hbase]
          rw [show (2 * Real.pi * Complex.I : ℂ) = (1 : ℤ) * (2 * Real.pi * Complex.I) by simp,
            Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · have : t * (((c + 1 : ℝ)) : ℂ) = t * (c : ℂ) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
            rw [ht]; push_cast; ring
          rw [this, Complex.exp_add, hbase, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine ⟨extOp S D, ?_, ?_, extOp_supported S D, ?_, ?_⟩
    · show star (extOp S D) = extOp S D
      rw [← extOp_star]
      congr 1
      rw [hD]
      ext a b
      simp only [Matrix.star_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; simp [hd]
      · simp [hab, Ne.symm hab]
    · show ‖extOp S D‖ ≤ 1
      have := NonUnitalStarAlgHom.norm_map (extHom S) (extHom_injective S) D
      rw [show extHom S D = extOp S D from rfl] at this
      rw [this, hD, Matrix.l2_opNorm_diagonal]
      refine pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun a => ?_
      simp only [hd, Complex.norm_real, Real.norm_eq_abs]
      split_ifs
      · exact hc'b
      · linarith
    · intro c0 hc0
      have h1 : extOp S D = extOp S (c0 • 1) := by rw [extOp_smul, extOp_one]; exact hc0
      have h2 := extOp_injective S h1
      have h3 := congrFun (congrFun h2 a0) a0
      have h4 := congrFun (congrFun h2 a1) a1
      simp only [hD, Matrix.diagonal_apply, if_true, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_one, hd, ha01, if_false] at h3 h4
      have : ((c' : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by rw [h3, h4]
      exact hcc' (by exact_mod_cast this)
    · have e1 : t • extOp S D = Matrix.diagonal (fun x => t * d (restr S x)) := by
        ext x y
        simp only [Matrix.smul_apply, extOp, Matrix.of_apply, hD, Matrix.diagonal_apply,
          smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; simp
        · rw [if_neg hxy]
          split_ifs with h1 h2
          · exfalso; apply hxy; funext i
            by_cases hi : i ∈ S
            · have := congrFun h2 ⟨i, hi⟩; simpa [restr] using this
            · exact h1 i hi
          · simp
          · simp
      rw [e1, Matrix.exp_diagonal]
      ext x y
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs with hxy
      · rw [mul_one, Pi.exp_def]
        simp only [hd]
        split_ifs
        · exact hexpμ c' (Or.inr rfl)
        · exact hexpμ c (Or.inl rfl)
      · simp
  · obtain ⟨h, hh, hn, hsupp, hexp⟩ := log_supported S e he hS
    refine ⟨h, hh, hn.trans (by norm_num), hsupp, fun c hc => hsc ⟨NormedSpace.exp (t * c), ?_⟩,
      hexp⟩
    rw [← hexp, hc, smul_smul, exp_scalar_one]


lemma supported_mul {A B : QOp n} {S : Finset (Fin n)} (hA : SupportedOn A S) (hB : SupportedOn B S) :
    SupportedOn (A * B) S := by
  obtain ⟨f, rfl⟩ := supported_extOp hA
  obtain ⟨g, rfl⟩ := supported_extOp hB
  rw [← extOp_mul]; exact extOp_supported S _

lemma supported_star {A : QOp n} {S : Finset (Fin n)} (hA : SupportedOn A S) :
    SupportedOn Aᴴ S := by
  obtain ⟨f, rfl⟩ := supported_extOp hA
  rw [← star_eq_conjTranspose, ← extOp_star]; exact extOp_supported S _

lemma supported_one (S : Finset (Fin n)) : SupportedOn (1 : QOp n) S := by
  rw [← extOp_one S]; exact extOp_supported S _

/-- Operators supported on disjoint sets commute. -/
lemma commute_disjoint {A B : QOp n} {S T : Finset (Fin n)} (hA : SupportedOn A S)
    (hB : SupportedOn B T) (hST : Disjoint S T) : A * B = B * A := by
  obtain ⟨f, hf⟩ := hA
  obtain ⟨g, hg⟩ := hB
  -- both products equal the same explicit kernel
  have key : ∀ (S T : Finset (Fin n)) (f : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ)
      (g : Matrix (↥T → Fin 2) (↥T → Fin 2) ℂ) (A B : QOp n),
      (∀ x y, A x y = if (∀ i, i ∉ S → x i = y i) then f (restr S x) (restr S y) else 0) →
      (∀ x y, B x y = if (∀ i, i ∉ T → x i = y i) then g (restr T x) (restr T y) else 0) →
      Disjoint S T → ∀ x y, (A * B) x y =
        if (∀ i, i ∉ S → i ∉ T → x i = y i) then
          f (restr S x) (restr S y) * g (restr T x) (restr T y) else 0 := by
    intro S T f g A B hf hg hST x y
    rw [Matrix.mul_apply]
    simp only [hf, hg]
    rw [show (∑ z : Qb n, (if (∀ i, i ∉ S → x i = z i) then f (restr S x) (restr S z) else 0) *
        (if (∀ i, i ∉ T → z i = y i) then g (restr T z) (restr T y) else 0)) =
        ∑ z : Qb n, (if (∀ i, i ∉ S → x i = z i) then f (restr S x) (restr S z) *
          (if (∀ i, i ∉ T → z i = y i) then g (restr T z) (restr T y) else 0) else 0) by
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp]
    rw [sum_merge S x (fun a z => f (restr S x) a *
      (if (∀ i, i ∉ T → z i = y i) then g (restr T z) (restr T y) else 0))]
    have hrT : ∀ a : ↥S → Fin 2, restr T (mergeS S a x) = restr T x := by
      intro a; funext ⟨i, hi⟩
      have : i ∉ S := Finset.disjoint_right.mp hST hi
      simp [mergeS, restr, this]
    simp only [hrT]
    by_cases hxy : ∀ i, i ∉ S → i ∉ T → x i = y i
    · rw [if_pos hxy, Finset.sum_eq_single (restr S y)]
      · rw [if_pos]
        intro i hi
        by_cases hiS : i ∈ S
        · simp [mergeS, hiS, restr]
        · simp only [mergeS, hiS, dif_neg, not_false_eq_true]; exact hxy i hiS hi
      · intro a _ ha
        rw [if_neg, mul_zero]
        intro h
        apply ha
        funext ⟨i, hi⟩
        have := h i (Finset.disjoint_left.mp hST hi)
        simpa [mergeS, hi, restr] using this
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg, mul_zero]
      intro h
      apply hxy
      intro i hiS hiT
      have := h i hiT
      simpa [mergeS, hiS] using this
  ext x y
  rw [key S T f g A B hf hg hST x y, key T S g f B A hg hf hST.symm x y]
  have : (∀ i, i ∉ S → i ∉ T → x i = y i) ↔ (∀ i, i ∉ T → i ∉ S → x i = y i) :=
    ⟨fun h i h1 h2 => h i h2 h1, fun h i h1 h2 => h i h2 h1⟩
  by_cases h : ∀ i, i ∉ S → i ∉ T → x i = y i
  · rw [if_pos h, if_pos (this.mp h), mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]


section layers

variable {D : ℕ} {size : Fin D → ℕ}

/-- The product of one layer, in `layeredProd` order. -/
def layerProd (g : Loc size → QOp n) (t : Fin D) : QOp n :=
  ((List.finRange (size t)).map (fun a => g ⟨t, a⟩)).reverse.prod

lemma prod_flatMap' {α : Type} (F : α → List (QOp n)) : ∀ L : List α,
    (L.flatMap F).prod = (L.map (fun t => (F t).prod)).prod := by
  intro L
  induction L with
  | nil => simp
  | cons t L ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

lemma layeredProd_eq (g : Loc size → QOp n) :
    layeredProd g = ((List.finRange D).map (layerProd g)).reverse.prod := by
  unfold layeredProd locList layerProd
  rw [List.map_flatMap, List.reverse_flatMap, prod_flatMap', List.map_reverse]
  congr 1
  simp only [List.map_map]
  rfl

/-- Conjugated layers for the telescoping identity. -/
def conjL {ι : Type} (E G : ι → QOp n) : List ι → List (QOp n)
  | [] => []
  | t :: L => ((L.map G).reverse.prod * E t * ((L.map G).reverse.prod)ᴴ) :: conjL E G L

lemma tele {ι : Type} (E G : ι → QOp n) (hG : ∀ t, (G t)ᴴ * G t = 1) :
    ∀ L : List ι, (L.map (fun t => E t * G t)).reverse.prod =
      (conjL E G L).reverse.prod * (L.map G).reverse.prod := by
  intro L
  induction L with
  | nil => simp [conjL]
  | cons t L ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, conjL]
    rw [ih]
    set P := (L.map G).reverse.prod
    have hP : Pᴴ * P = 1 := by
      have key : ∀ L' : List ι, ((L'.map G).reverse.prod)ᴴ * (L'.map G).reverse.prod = 1 := by
        intro L'
        induction L' with
        | nil => simp
        | cons t' L' ih' =>
          simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
            List.prod_nil, mul_one, Matrix.conjTranspose_mul]
          rw [show (G t')ᴴ * ((L'.map G).reverse.prod)ᴴ * ((L'.map G).reverse.prod * G t') =
            (G t')ᴴ * (((L'.map G).reverse.prod)ᴴ * (L'.map G).reverse.prod) * G t' by
              simp only [Matrix.mul_assoc], ih', Matrix.mul_one, hG]
      exact key L
    rw [show (conjL E G L).reverse.prod * P * (E t * G t) =
      (conjL E G L).reverse.prod * (P * E t * Pᴴ) * (P * G t) by
        rw [show (conjL E G L).reverse.prod * (P * E t * Pᴴ) * (P * G t) =
          (conjL E G L).reverse.prod * P * E t * (Pᴴ * P) * G t by simp only [Matrix.mul_assoc],
          hP, Matrix.mul_one]
        simp only [Matrix.mul_assoc]]

lemma conjL_eq {ι : Type} (E G : ι → QOp n) (t0 : ι) : ∀ L : List ι,
    conjL E G L = (List.range L.length).map (fun k =>
      ((L.drop (k + 1)).map G).reverse.prod * E (L.getD k t0) *
        (((L.drop (k + 1)).map G).reverse.prod)ᴴ) := by
  intro L
  induction L with
  | nil => simp [conjL]
  | cons t L ih =>
    rw [conjL, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1

end layers


section builder

/-- A layer of gates. -/
structure Lay (n : ℕ) where
  s : ℕ
  sp : Fin s → Finset (Fin n)
  gt : Fin s → QOp n

def Lay.prod (L : Lay n) : QOp n := ((List.finRange L.s).map L.gt).reverse.prod

def Lay.ok (R : ℕ) (L : Lay n) : Prop :=
  (∀ b, (L.sp b).Nonempty) ∧ (∀ b, (L.sp b).card ≤ R) ∧
    (∀ a b, a ≠ b → Disjoint (L.sp a) (L.sp b)) ∧ (∀ b, L.gt b ∈ unitary (QOp n)) ∧
      (∀ b, SupportedOn (L.gt b) (L.sp b))

def dfltLay : Lay n := ⟨0, Fin.elim0, Fin.elim0⟩

lemma dfltLay_ok (R : ℕ) : (dfltLay (n := n)).ok R :=
  ⟨fun b => b.elim0, fun b => b.elim0, fun a => a.elim0, fun b => b.elim0, fun b => b.elim0⟩

lemma getD_ok (R : ℕ) (Ls : List (Lay n)) (hok : ∀ L ∈ Ls, L.ok R) (k : ℕ) :
    (Ls.getD k dfltLay).ok R := by
  by_cases hk : k < Ls.length
  · rw [List.getD_eq_getElem _ _ hk]; exact hok _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]; exact dfltLay_ok R

lemma prod_getD (Ls : List (Lay n)) : ∀ D' : ℕ, Ls.length ≤ D' →
    ((List.range D').map (fun k => (Ls.getD k dfltLay).prod)).reverse.prod =
      (Ls.map Lay.prod).reverse.prod := by
  induction Ls with
  | nil =>
    intro D' _
    simp only [List.getD_nil, List.map_nil, List.reverse_nil, List.prod_nil]
    have : dfltLay.prod = (1 : QOp n) := by simp [Lay.prod, dfltLay]
    simp [this]
  | cons L Ls ih =>
    intro D' hD
    obtain ⟨D'', rfl⟩ : ∃ D'', D' = D'' + 1 := ⟨D' - 1, by simp at hD; omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.getD_cons_zero, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, List.map_cons]
    congr 1
    have := ih D'' (by simp at hD; omega)
    rw [← this]
    congr 2

theorem build (D' R : ℕ) (Ls : List (Lay n)) (hlen : Ls.length ≤ D')
    (hok : ∀ L ∈ Ls, L.ok R) :
    ∃ U : Circuit n D' R, (∀ (β : Loc U.size) (c : ℂ), U.gen β ≠ c • (1 : QOp n)) ∧
      U.unitary (2 * Real.pi) = (Ls.map Lay.prod).reverse.prod := by
  classical
  set lay : Fin D' → Lay n := fun j => Ls.getD j.val dfltLay with hlay
  have hok' : ∀ j, (lay j).ok R := fun j => getD_ok R Ls hok j.val
  have hlog : ∀ (j : Fin D') (b : Fin (lay j).s), ∃ h : QOp n, h.IsHermitian ∧ opNorm h ≤ 1 ∧
      SupportedOn h ((lay j).sp b) ∧ (∀ c : ℂ, h ≠ c • 1) ∧
      NormedSpace.exp ((-(Complex.I * ((2 * Real.pi : ℝ) : ℂ))) • h) = (lay j).gt b :=
    fun j b => log_nonscalar _ ((hok' j).1 b) _ ((hok' j).2.2.2.1 b) ((hok' j).2.2.2.2 b)
  let U : Circuit n D' R :=
    { size := fun j => (lay j).s
      supp := fun β => (lay β.1).sp β.2
      gen := fun β => Classical.choose (hlog β.1 β.2)
      supp_nonempty := fun β => (hok' β.1).1 β.2
      supp_card := fun β => (hok' β.1).2.1 β.2
      supp_disjoint := fun t a b hab => (hok' t).2.2.1 a b hab
      gen_hermitian := fun β => (Classical.choose_spec (hlog β.1 β.2)).1
      gen_norm := fun β => (Classical.choose_spec (hlog β.1 β.2)).2.1
      gen_supported := fun β => (Classical.choose_spec (hlog β.1 β.2)).2.2.1 }
  refine ⟨U, fun β c => (Classical.choose_spec (hlog β.1 β.2)).2.2.2.1 c, ?_⟩
  have hgate : ∀ β : Loc U.size, U.gate (2 * Real.pi) β = (lay β.1).gt β.2 := by
    intro β
    unfold Circuit.gate
    exact (Classical.choose_spec (hlog β.1 β.2)).2.2.2.2
  unfold Circuit.unitary
  rw [layeredProd_eq]
  have hl : ∀ j : Fin D', layerProd (U.gate (2 * Real.pi)) j = (lay j).prod := by
    intro j
    unfold layerProd Lay.prod
    congr 2
    refine List.map_congr_left fun b _ => ?_
    exact hgate ⟨j, b⟩
  rw [show (List.finRange D').map (layerProd (U.gate (2 * Real.pi))) =
    (List.finRange D').map (fun j => (lay j).prod) from List.map_congr_left (fun j _ => hl j)]
  rw [← prod_getD Ls D' hlen]
  congr 2
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

end builder


section caseA

variable {D : ℕ} {size : Fin D → ℕ}

lemma layeredProd_unitary (g : Loc size → QOp n)
    (hg : ∀ α, g α ∈ Matrix.unitaryGroup (Qb n) ℂ) :
    layeredProd g ∈ Matrix.unitaryGroup (Qb n) ℂ := by
  unfold layeredProd
  apply Submonoid.list_prod_mem
  intro x hx
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨α, _, rfl⟩ := hx
  exact hg α

lemma conj_reverse_prod (M : List (QOp n)) : (M.reverse.prod)ᴴ = (M.map (·ᴴ)).prod := by
  rw [Matrix.conjTranspose_list_prod, List.map_reverse, List.reverse_reverse]

def tildeLay (S : Loc size → Finset (Fin n)) (g' : Loc size → QOp n) (t : Fin D) : Lay n :=
  ⟨size t, fun b => S ⟨t, b⟩, fun b => g' ⟨t, b⟩⟩

def daggerLay (S : Loc size → Finset (Fin n)) (g : Loc size → QOp n) (t : Fin D) : Lay n :=
  ⟨size t, fun b => S ⟨t, Fin.rev b⟩, fun b => (g ⟨t, Fin.rev b⟩)ᴴ⟩

lemma daggerLay_prod (S : Loc size → Finset (Fin n)) (g : Loc size → QOp n) (t : Fin D) :
    (daggerLay S g t).prod = (layerProd g t)ᴴ := by
  unfold daggerLay Lay.prod layerProd
  dsimp only
  rw [conj_reverse_prod, List.map_map, ← List.map_reverse, List.finRange_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp [Fin.rev_rev]

theorem caseA (r : ℕ) (D' : ℕ) (hD' : 2 * D ≤ D') (S : Loc size → Finset (Fin n))
    (hS_ne : ∀ α, (S α).Nonempty) (hS_card : ∀ α, (S α).card ≤ r)
    (hS_disj : ∀ (t : Fin D) (a b : Fin (size t)), a ≠ b → Disjoint (S ⟨t, a⟩) (S ⟨t, b⟩))
    (g g' : Loc size → QOp n)
    (hg : ∀ α, g α ∈ Matrix.unitaryGroup (Qb n) ℂ ∧ SupportedOn (g α) (S α))
    (hg' : ∀ α, g' α ∈ Matrix.unitaryGroup (Qb n) ℂ ∧ SupportedOn (g' α) (S α)) :
    ∃ U : Circuit n D' (r ^ D), (∀ (β : Loc U.size) (c : ℂ), U.gen β ≠ c • (1 : QOp n)) ∧
      layeredProd g' = U.unitary (2 * Real.pi) * layeredProd g := by
  set Ls : List (Lay n) := ((List.finRange D).reverse.map (daggerLay S g)) ++
    ((List.finRange D).map (tildeLay S g')) with hLs
  have hlen : Ls.length ≤ D' := by
    rw [hLs, List.length_append, List.length_map, List.length_map, List.length_reverse,
      List.length_finRange]
    omega
  have hrD : ∀ t : Fin D, r ≤ r ^ D := by
    intro t
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · simp [h0]
    · exact Nat.le_self_pow (Nat.pos_iff_ne_zero.mp (Fin.pos t)) r
  have hok : ∀ L ∈ Ls, L.ok (r ^ D) := by
    intro L hL
    rw [hLs, List.mem_append, List.mem_map, List.mem_map] at hL
    rcases hL with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · refine ⟨fun b => hS_ne _, fun b => (hS_card _).trans (hrD t), fun a b hab => ?_,
        fun b => ?_, fun b => supported_star (hg _).2⟩
      · exact hS_disj t _ _ (fun h => hab (Fin.rev_injective h))
      · exact Unitary.star_mem (hg _).1
    · exact ⟨fun b => hS_ne _, fun b => (hS_card _).trans (hrD t), fun a b hab => hS_disj t a b hab,
        fun b => (hg' _).1, fun b => (hg' _).2⟩
  obtain ⟨U, hU, hUprod⟩ := build D' (r ^ D) Ls hlen hok
  refine ⟨U, hU, ?_⟩
  rw [hUprod, hLs, List.map_append, List.reverse_append, List.prod_append]
  have h1 : (((List.finRange D).map (tildeLay S g')).map Lay.prod).reverse.prod = layeredProd g' := by
    rw [layeredProd_eq, List.map_map]
    rfl
  have h2 : (((List.finRange D).reverse.map (daggerLay S g)).map Lay.prod).reverse.prod =
      (layeredProd g)ᴴ := by
    rw [layeredProd_eq, conj_reverse_prod, List.map_map, List.map_map, List.map_reverse,
      List.reverse_reverse]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    exact daggerLay_prod S g t
  rw [h1, h2, Matrix.mul_assoc]
  have hu := layeredProd_unitary g (fun α => (hg α).1)
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  rw [show (layeredProd g)ᴴ * layeredProd g = 1 from hu, Matrix.mul_one]

end caseA


section caseB

variable {D : ℕ} {size : Fin D → ℕ}

lemma comm_list {ι : Type} (A B : ι → QOp n)
    (hc : ∀ i j, i ≠ j → Commute (A i * (B i)ᴴ) ((B j)ᴴ)) :
    ∀ L : List ι, L.Nodup → (L.map (fun i => A i * (B i)ᴴ)).reverse.prod =
      (L.map A).reverse.prod * ((L.map B).reverse.prod)ᴴ := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons i L ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, Matrix.conjTranspose_mul]
    rw [ih hnd.2]
    set Q := ((L.map B).reverse.prod)ᴴ
    have hQ : Commute (A i * (B i)ᴴ) Q := by
      have hQe : Q = ((L.map B).map (·ᴴ)).prod := conj_reverse_prod _
      rw [hQe, List.map_map]
      apply Commute.list_prod_right
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact hc i j (fun h => hnd.1 (h ▸ hj))
    rw [Matrix.mul_assoc, hQ.symm.eq]
    simp only [Matrix.mul_assoc]

lemma conj_list_prod (W : QOp n) (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1) :
    ∀ L : List (QOp n), (L.map (fun x => W * x * Wᴴ)).prod = W * L.prod * Wᴴ := by
  intro L
  induction L with
  | nil => simp [hW2]
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
    rw [show W * x * Wᴴ * (W * L.prod * Wᴴ) = W * x * (Wᴴ * W) * L.prod * Wᴴ by
      simp only [Matrix.mul_assoc], hW1, Matrix.mul_one]
    simp only [Matrix.mul_assoc]

/-- Unitaries conjugating single-qubit operators to single-qubit operators. -/
def PW (W : QOp n) : Prop :=
  W ∈ Matrix.unitaryGroup (Qb n) ℂ ∧
    ∀ (X : QOp n) (q : Fin n), SupportedOn X {q} → SupportedOn (W * X * Wᴴ) {q}

lemma PW_one : PW (1 : QOp n) := ⟨Submonoid.one_mem _, fun X q h => by simpa using h⟩

lemma PW_mul {A B : QOp n} (hA : PW A) (hB : PW B) : PW (A * B) := by
  refine ⟨Submonoid.mul_mem _ hA.1 hB.1, fun X q h => ?_⟩
  have := hA.2 _ q (hB.2 X q h)
  rw [Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using this

lemma PW_gate {u : QOp n} {q' : Fin n} (hu : u ∈ Matrix.unitaryGroup (Qb n) ℂ)
    (hs : SupportedOn u {q'}) : PW u := by
  refine ⟨hu, fun X q h => ?_⟩
  by_cases hq : q' = q
  · subst hq
    exact supported_mul (supported_mul hs h) (supported_star hs)
  · have hdisj : Disjoint ({q'} : Finset (Fin n)) {q} := by simpa using hq
    rw [commute_disjoint hs h hdisj, Matrix.mul_assoc]
    rw [Matrix.mem_unitaryGroup_iff] at hu
    rw [show u * uᴴ = 1 from hu, Matrix.mul_one]
    exact h

lemma PW_list_prod : ∀ L : List (QOp n), (∀ x ∈ L, PW x) → PW L.prod := by
  intro L
  induction L with
  | nil => intro _; simpa using PW_one
  | cons x L ih =>
    intro h
    rw [List.prod_cons]
    exact PW_mul (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem caseB (R : ℕ) (hR : 1 ≤ R) (D' : ℕ) (hD' : D ≤ D') (S : Loc size → Finset (Fin n))
    (hS_ne : ∀ α, (S α).Nonempty) (hS_card : ∀ α, (S α).card ≤ 1)
    (hS_disj : ∀ (t : Fin D) (a b : Fin (size t)), a ≠ b → Disjoint (S ⟨t, a⟩) (S ⟨t, b⟩))
    (g g' : Loc size → QOp n)
    (hg : ∀ α, g α ∈ Matrix.unitaryGroup (Qb n) ℂ ∧ SupportedOn (g α) (S α))
    (hg' : ∀ α, g' α ∈ Matrix.unitaryGroup (Qb n) ℂ ∧ SupportedOn (g' α) (S α)) :
    ∃ U : Circuit n D' R, (∀ (β : Loc U.size) (c : ℂ), U.gen β ≠ c • (1 : QOp n)) ∧
      layeredProd g' = U.unitary (2 * Real.pi) * layeredProd g := by
  classical
  have hsing : ∀ α, ∃ q, S α = {q} := fun α =>
    Finset.card_eq_one.mp (le_antisymm (hS_card α) (Finset.card_pos.mpr (hS_ne α)))
  set G : Fin D → QOp n := layerProd g with hGdef
  set e : Loc size → QOp n := fun α => g' α * (g α)ᴴ with he
  set E : Fin D → QOp n := layerProd e with hE
  have hunit : ∀ α, (g α)ᴴ * g α = 1 ∧ g α * (g α)ᴴ = 1 := fun α => by
    have h := (hg α).1
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp h, Matrix.mem_unitaryGroup_iff.mp h⟩
  have hPg : ∀ α, PW (g α) := fun α => by
    obtain ⟨q, hq⟩ := hsing α
    exact PW_gate (hg α).1 (hq ▸ (hg α).2)
  have hPG : ∀ t, PW (G t) := fun t => by
    rw [hGdef]; unfold layerProd
    apply PW_list_prod
    intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact hPg _
  have hGu : ∀ t, (G t)ᴴ * G t = 1 := fun t => Matrix.mem_unitaryGroup_iff'.mp (hPG t).1
  -- `E_t = G'_t G_t†`
  have hEG : ∀ t, E t * G t = layerProd g' t := by
    intro t
    have h1 : E t = layerProd g' t * (G t)ᴴ := by
      rw [hE, hGdef]
      unfold layerProd
      refine comm_list (fun a => g' ⟨t, a⟩) (fun a => g ⟨t, a⟩) ?_ _ (List.nodup_finRange _)
      intro a b hab
      exact commute_disjoint (supported_mul (hg' _).2 (supported_star (hg _).2))
        (supported_star (hg _).2) (hS_disj t a b hab)
    rw [h1, Matrix.mul_assoc, hGu, Matrix.mul_one]
  -- the suffix products
  set W : Fin D → QOp n := fun t =>
    (((List.finRange D).drop (t.val + 1)).map G).reverse.prod with hW
  have hPW : ∀ t, PW (W t) := fun t => by
    rw [hW]
    apply PW_list_prod
    intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨t', _, rfl⟩ := hx
    exact hPG t'
  -- the layers of `U`
  set Lt : Fin D → Lay n := fun t =>
    ⟨size t, fun a => S ⟨t, a⟩, fun a => W t * e ⟨t, a⟩ * (W t)ᴴ⟩ with hLt
  set Ls := (List.finRange D).map Lt with hLs
  have hlen : Ls.length ≤ D' := by rw [hLs, List.length_map, List.length_finRange]; exact hD'
  have heu : ∀ α, e α ∈ Matrix.unitaryGroup (Qb n) ℂ := fun α =>
    Submonoid.mul_mem _ (hg' α).1 (Unitary.star_mem (hg α).1)
  have hok : ∀ L ∈ Ls, L.ok R := by
    intro L hL
    rw [hLs, List.mem_map] at hL
    obtain ⟨t, _, rfl⟩ := hL
    refine ⟨fun a => hS_ne _, fun a => (hS_card _).trans hR, fun a b hab => hS_disj t a b hab,
      fun a => ?_, fun a => ?_⟩
    · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hPW t).1 (heu _))
        (Unitary.star_mem (hPW t).1)
    · obtain ⟨q, hq⟩ := hsing ⟨t, a⟩
      show SupportedOn (W t * e ⟨t, a⟩ * (W t)ᴴ) (S ⟨t, a⟩)
      rw [hq]
      exact (hPW t).2 _ q (hq ▸ supported_mul (hg' _).2 (supported_star (hg _).2))
  obtain ⟨U, hU, hUprod⟩ := build D' R Ls hlen hok
  refine ⟨U, hU, ?_⟩
  rw [hUprod]
  have hLprod : ∀ t, (Lt t).prod = W t * E t * (W t)ᴴ := by
    intro t
    have hWu := (hPW t).1
    have h1 : (W t)ᴴ * W t = 1 := Matrix.mem_unitaryGroup_iff'.mp hWu
    have h2 : W t * (W t)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWu
    show (((List.finRange (size t)).map (fun a => W t * e ⟨t, a⟩ * (W t)ᴴ))).reverse.prod = _
    rw [← List.map_reverse]
    rw [show (List.map (fun a => W t * e ⟨t, a⟩ * (W t)ᴴ) (List.finRange (size t)).reverse) =
        ((List.finRange (size t)).reverse.map (fun a => e ⟨t, a⟩)).map
          (fun x => W t * x * (W t)ᴴ) by rw [List.map_map]; rfl, conj_list_prod (W t) h1 h2, hE]
    unfold layerProd
    rw [List.map_reverse]
  -- telescoping
  have htele := tele E G hGu (List.finRange D)
  rw [layeredProd_eq g', layeredProd_eq g]
  rw [show (List.finRange D).map (layerProd g') = (List.finRange D).map (fun t => E t * G t) from
    List.map_congr_left (fun t _ => (hEG t).symm), htele]
  congr 1
  rw [hLs, List.map_map]
  rcases Nat.eq_zero_or_pos D with hD0 | hDpos
  · subst hD0; simp [conjL]
  · rw [conjL_eq E G ⟨0, hDpos⟩, List.length_finRange, ← List.map_coe_finRange_eq_range,
      List.map_map]
    congr 1
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, hLprod]
    have hget : (List.finRange D).getD t.val ⟨0, hDpos⟩ = t := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    rw [hget]

end caseB

end P4

open P4 in
theorem solution {n D r : ℕ} (hr : 1 ≤ r) (size : Fin D → ℕ)
    (S : Loc size → Finset (Fin n))
    (hS_ne : ∀ α, (S α).Nonempty) (hS_card : ∀ α, (S α).card ≤ r)
    (hS_disj : ∀ (t : Fin D) (a b : Fin (size t)), a ≠ b → Disjoint (S ⟨t, a⟩) (S ⟨t, b⟩))
    (g g' : Loc size → QOp n)
    (hg : ∀ α, g α ∈ Matrix.unitaryGroup (Qb n) ℂ ∧ SupportedOn (g α) (S α))
    (hg' : ∀ α, g' α ∈ Matrix.unitaryGroup (Qb n) ℂ ∧ SupportedOn (g' α) (S α)) :
    ∃ η : ℝ, 0 ≤ η ∧
      (∃ h : Loc size → QOp n, ∀ α, (h α).IsHermitian ∧ opNorm (h α) ≤ 1 ∧
          SupportedOn (h α) (S α) ∧
          g' α = NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h α) * g α) ∧
      ∃ U : Circuit n (D * r ^ (2 * D - 1)) (r ^ D),
        (∀ (β : Loc U.size) (c : ℂ), U.gen β ≠ c • (1 : QOp n)) ∧
        layeredProd g' = U.unitary η * layeredProd g := by
  refine ⟨2 * Real.pi, by positivity, ?_, ?_⟩
  · have key : ∀ α, ∃ h : QOp n, h.IsHermitian ∧ opNorm h ≤ 1 / 2 ∧ SupportedOn h (S α) ∧
        NormedSpace.exp ((-(Complex.I * ((2 * Real.pi : ℝ) : ℂ))) • h) = g' α * (g α)ᴴ := by
      intro α
      exact log_supported (S α) (g' α * (g α)ᴴ)
        (Submonoid.mul_mem _ (hg' α).1 (Unitary.star_mem (hg α).1))
        (supported_mul (hg' α).2 (supported_star (hg α).2))
    choose h hh using key
    refine ⟨h, fun α => ⟨(hh α).1, (hh α).2.1.trans (by norm_num), (hh α).2.2.1, ?_⟩⟩
    rw [(hh α).2.2.2, Matrix.mul_assoc]
    have := Matrix.mem_unitaryGroup_iff'.mp (hg α).1
    rw [show (g α)ᴴ * g α = 1 from this, Matrix.mul_one]
  · rcases eq_or_lt_of_le hr with h1 | h2
    · subst h1
      exact caseB (1 ^ D) (by simp) (D * 1 ^ (2 * D - 1)) (by simp) S hS_ne hS_card hS_disj g g'
        hg hg'
    · apply caseA r (D * r ^ (2 * D - 1)) _ S hS_ne hS_card hS_disj g g' hg hg'
      rcases Nat.eq_zero_or_pos D with hD | hD
      · simp [hD]
      · have h2D : 2 ≤ r ^ (2 * D - 1) := by
          calc 2 ≤ r := h2
            _ = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ (2 * D - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
