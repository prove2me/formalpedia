-- Prove2me | solution 1 for GradDynFPA.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:48:28.003722+00:00
-- url     : https://prove2.me/submissions/4b714323-4a5d-4545-b465-f3821bb2cdc8

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil

open GradDynFPA Finset

namespace MLin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- The multilinear form `Φ(F) = ∑ₐ (∏ⱼ Fⱼ(aⱼ)) w(a)`. -/
noncomputable def Phi (w : (∀ j, A j) → ℝ) (F : Profile A) : ℝ :=
  ∑ a : (∀ j, A j), (∏ j, F j (a j)) * w a

/-- The pure-strategy indicator vector of `b`. -/
noncomputable def pure {α : Type*} [DecidableEq α] (b : α) : α → ℝ := fun c => if c = b then 1 else 0

lemma sum_prod_eq (F : Profile A) : ∑ a : (∀ j, A j), ∏ j, F j (a j) = ∏ j, ∑ b, F j b := by
  rw [Finset.prod_univ_sum]; simp

/-- `∇ᵢuᵢ(x)(aᵢ)` is the multilinear form at the profile where `i` plays `aᵢ` purely. -/
lemma utilGrad_eq_Phi (u : ι → (∀ i, A i) → ℝ) (i : ι) (x : Profile A) (ai : A i) :
    utilGrad u i x ai = Phi (u i) (Function.update x i (pure ai)) := by
  unfold Phi utilGrad
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  have : ∏ j ∈ univ.erase i, Function.update x i (pure ai) j (a j) =
      ∏ j ∈ univ.erase i, x j (a j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  simp only [Function.update_self, pure]
  split_ifs <;> simp

lemma abs_Phi_le (w : (∀ j, A j) → ℝ) (M : ℝ) (hw : ∀ a, |w a| ≤ M) (F : Profile A) :
    |Phi w F| ≤ M * ∏ j, ∑ b, |F j b| := by
  unfold Phi
  calc |∑ a : (∀ j, A j), (∏ j, F j (a j)) * w a|
      ≤ ∑ a : (∀ j, A j), |(∏ j, F j (a j)) * w a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : (∀ j, A j), (∏ j, |F j (a j)|) * M := sum_le_sum fun a _ => by
        rw [abs_mul, abs_prod]
        exact mul_le_mul_of_nonneg_left (hw a) (prod_nonneg fun j _ => abs_nonneg _)
    _ = M * ∏ j, ∑ b, |F j b| := by
        rw [← sum_mul, sum_prod_eq (fun j b => |F j b|), mul_comm]

lemma Phi_sub_update (w : (∀ j, A j) → ℝ) (H : Profile A) (k : ι) (f g : A k → ℝ) :
    Phi w (Function.update H k f) - Phi w (Function.update H k g) =
      Phi w (Function.update H k (f - g)) := by
  unfold Phi
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), ← Finset.mul_prod_erase univ _ (mem_univ k),
    ← Finset.mul_prod_erase univ _ (mem_univ k)]
  have e : ∀ h : A k → ℝ, ∏ j ∈ univ.erase k, Function.update H k h j (a j) =
      ∏ j ∈ univ.erase k, H j (a j) :=
    fun h => prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [e, e, e]
  simp only [Function.update_self, Pi.sub_apply]
  ring

/-- Hybrid telescoping: `|Φ(F) − Φ(G)| ≤ M ∑ⱼ ‖Fⱼ − Gⱼ‖₁` for sub-probability vectors. -/
lemma abs_Phi_sub_le (w : (∀ j, A j) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ a, |w a| ≤ M)
    (F G : Profile A) (hF : ∀ j, ∑ b, |F j b| ≤ 1) (hG : ∀ j, ∑ b, |G j b| ≤ 1) :
    |Phi w F - Phi w G| ≤ M * ∑ j, ∑ b, |F j b - G j b| := by
  classical
  let Hy : Finset ι → Profile A := fun J j => if j ∈ J then F j else G j
  have hHy : ∀ J j, ∑ b, |Hy J j b| ≤ 1 := fun J j => by
    simp only [Hy]; split_ifs; exacts [hF j, hG j]
  have key : ∀ J : Finset ι, |Phi w (Hy J) - Phi w G| ≤ M * ∑ j ∈ J, ∑ b, |F j b - G j b| := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      have : Hy ∅ = G := by funext j; simp [Hy]
      rw [this]; simp
    | insert k J hk ih =>
      have e1 : Hy (insert k J) = Function.update (Hy J) k (F k) := by
        funext j; by_cases hj : j = k
        · subst hj; simp [Hy]
        · simp [Hy, hj, Function.update_of_ne hj]
      have e2 : Hy J = Function.update (Hy J) k (G k) := by
        funext j; by_cases hj : j = k
        · subst hj; simp [Hy, hk]
        · simp [Function.update_of_ne hj]
      have hstep : |Phi w (Hy (insert k J)) - Phi w (Hy J)| ≤ M * ∑ b, |F k b - G k b| := by
        rw [e1]
        conv_lhs => rw [show Phi w (Hy J) = Phi w (Function.update (Hy J) k (G k)) from
          congrArg _ e2]
        rw [Phi_sub_update]
        refine le_trans (abs_Phi_le w M hw _) ?_
        apply mul_le_mul_of_nonneg_left _ hM
        rw [← Finset.mul_prod_erase univ _ (mem_univ k)]
        simp only [Function.update_self, Pi.sub_apply]
        have : ∏ j ∈ univ.erase k, ∑ b, |Function.update (Hy J) k (F k - G k) j b| ≤ 1 := by
          apply prod_le_one (fun j _ => sum_nonneg fun b _ => abs_nonneg _)
          intro j hj
          rw [Function.update_of_ne (ne_of_mem_erase hj)]
          exact hHy J j
        have h0 : 0 ≤ ∑ b, |F k b - G k b| := sum_nonneg fun b _ => abs_nonneg _
        calc (∑ b, |F k b - G k b|) * ∏ j ∈ univ.erase k,
              ∑ b, |Function.update (Hy J) k (F k - G k) j b|
            ≤ (∑ b, |F k b - G k b|) * 1 := mul_le_mul_of_nonneg_left this h0
          _ = ∑ b, |F k b - G k b| := mul_one _
      rw [sum_insert hk]
      calc |Phi w (Hy (insert k J)) - Phi w G|
          ≤ |Phi w (Hy (insert k J)) - Phi w (Hy J)| + |Phi w (Hy J) - Phi w G| :=
            abs_sub_le _ _ _
        _ ≤ M * ∑ b, |F k b - G k b| + M * ∑ j ∈ J, ∑ b, |F j b - G j b| := add_le_add hstep ih
        _ = M * (∑ b, |F k b - G k b| + ∑ j ∈ J, ∑ b, |F j b - G j b|) := by ring
  have : Hy univ = F := by funext j; simp [Hy]
  have := key univ
  rwa [‹Hy univ = F›] at this

lemma sum_abs_simplex {α : Type*} [Fintype α] {y : α → ℝ} (hy : y ∈ stdSimplex ℝ α) :
    ∑ b, |y b| = 1 := by
  rw [← hy.2]; exact sum_congr rfl fun b _ => abs_of_nonneg (hy.1 b)

lemma sum_abs_pure {α : Type*} [Fintype α] [DecidableEq α] (b0 : α) : ∑ b, |pure b0 b| = 1 := by
  simp [pure, apply_ite]

lemma sum_abs_update (x : Profile A) (hx : x ∈ mixedProfiles A) (i : ι) (ai : A i) (j : ι) :
    ∑ b, |Function.update x i (pure ai) j b| = 1 := by
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact sum_abs_pure ai
  · rw [Function.update_of_ne hj]; exact sum_abs_simplex (hx j)

/-- The marginal of the other players sums to one. -/
lemma Phi_one (x : Profile A) (hx : x ∈ mixedProfiles A) (i : ι) (ai : A i) :
    Phi (fun _ => (1:ℝ)) (Function.update x i (pure ai)) = 1 := by
  unfold Phi
  simp only [mul_one]
  rw [sum_prod_eq]
  apply prod_eq_one
  intro j _
  by_cases hj : j = i
  · subst hj; simp [pure]
  · rw [Function.update_of_ne hj]; exact (hx j).2

end MLin

open MLin

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ) (i : ι) :
    (∀ M : ℝ, (∀ (a : ∀ j, A j) (a' : A i), u i a - u i (Function.update a i a') ≤ M) →
      ∀ x ∈ mixedProfiles A,
        l2 (fun ai => utilGrad u i x ai -
            (1 / (Fintype.card (A i) : ℝ)) * ∑ b, utilGrad u i x b) ≤
          (Fintype.card (A i) : ℝ) * M) ∧
    (∀ M : ℝ, (∀ a : ∀ j, A j, |u i a| ≤ M) →
      ∀ x ∈ mixedProfiles A, ∀ y ∈ mixedProfiles A,
        l2 (utilGrad u i x - utilGrad u i y) ≤
          (∑ j, (Fintype.card (A j) : ℝ)) * M * pl2 (x - y)) := by
  constructor
  · intro M hM x hx
    -- pairwise differences of the utility gradient are at most M
    have hdiff : ∀ c d : A i, utilGrad u i x c - utilGrad u i x d ≤ M := by
      intro c d
      unfold utilGrad
      have hbij : ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = d),
            (∏ j ∈ univ.erase i, x j (a j)) * u i a =
          ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = c),
            (∏ j ∈ univ.erase i, x j (a j)) * u i (Function.update a i d) := by
        refine sum_nbij' (fun a => Function.update a i c) (fun a => Function.update a i d)
          ?_ ?_ ?_ ?_ ?_
        · intro a ha; simp
        · intro a ha; simp
        · intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          funext j; by_cases hj : j = i
          · subst hj; simp [ha]
          · simp [Function.update_of_ne hj]
        · intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          funext j; by_cases hj : j = i
          · subst hj; simp [ha]
          · simp [Function.update_of_ne hj]
        · intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          rw [Function.update_idem, Function.update_eq_self_iff.2 ha.symm]
          congr 1
          exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [hbij, ← sum_sub_distrib]
      have hone : ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = c),
          (∏ j ∈ univ.erase i, x j (a j)) = 1 := by
        have h1 := Phi_one x hx i c
        have h2 := utilGrad_eq_Phi (fun _ (_ : ∀ j, A j) => (1:ℝ)) i x c
        rw [h1] at h2
        simpa [utilGrad] using h2
      calc ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = c),
            ((∏ j ∈ univ.erase i, x j (a j)) * u i a -
              (∏ j ∈ univ.erase i, x j (a j)) * u i (Function.update a i d))
          ≤ ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = c),
              (∏ j ∈ univ.erase i, x j (a j)) * M := sum_le_sum fun a _ => by
            rw [← mul_sub]
            exact mul_le_mul_of_nonneg_left (hM a d)
              (prod_nonneg fun j _ => (hx j).1 _)
        _ = M := by rw [← sum_mul, hone, one_mul]
    set D : ℝ := (Fintype.card (A i) : ℝ)
    by_cases hD : Fintype.card (A i) = 0
    · have : IsEmpty (A i) := Fintype.card_eq_zero_iff.1 hD
      simp [l2, D, hD]
    have hDpos : 0 < D := by simp only [D]; exact_mod_cast Nat.pos_of_ne_zero hD
    have hM0 : 0 ≤ M := by
      have hne : Nonempty (A i) := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hD)
      obtain ⟨c⟩ := hne
      have := hdiff c c; linarith
    have hcomp : ∀ c, |utilGrad u i x c - 1 / D * ∑ b, utilGrad u i x b| ≤ M := by
      intro c
      have e : utilGrad u i x c - 1 / D * ∑ b, utilGrad u i x b =
          1 / D * ∑ b, (utilGrad u i x c - utilGrad u i x b) := by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        field_simp
        rfl
      rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / D)]
      have : |∑ b, (utilGrad u i x c - utilGrad u i x b)| ≤ D * M := by
        rw [abs_le]
        constructor
        · have := sum_le_sum (fun b (_ : b ∈ univ) => (hdiff b c))
          simp only [sum_const, card_univ, nsmul_eq_mul] at this
          have e2 : ∑ b, (utilGrad u i x c - utilGrad u i x b) =
              -∑ b, (utilGrad u i x b - utilGrad u i x c) := by
            rw [← sum_neg_distrib]; exact sum_congr rfl fun b _ => by ring
          rw [e2]; simp only [D]; linarith
        · have := sum_le_sum (fun b (_ : b ∈ univ) => (hdiff c b))
          simp only [sum_const, card_univ, nsmul_eq_mul] at this
          simp only [D]; linarith
      calc 1 / D * |∑ b, (utilGrad u i x c - utilGrad u i x b)| ≤ 1 / D * (D * M) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = M := by field_simp
    rw [l2, Real.sqrt_le_left (by positivity)]
    calc ∑ c, (utilGrad u i x c - 1 / D * ∑ b, utilGrad u i x b) ^ 2
        ≤ ∑ _c : A i, M ^ 2 := sum_le_sum fun c _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp c) 2
      _ = D * M ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (D * M) ^ 2 := by
          have : 1 ≤ D := by simp only [D]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hD
          nlinarith [sq_nonneg M]
  · intro M hM x hx y hy
    -- M ≥ 0 unless there are no outcomes
    by_cases hne : Nonempty (∀ j, A j)
    swap
    · -- no outcomes: some action set is empty, so there are no mixed profiles
      exfalso
      have : ∀ j, Nonempty (A j) := by
        intro j
        obtain ⟨b, hb⟩ : ∃ b, b ∈ (univ : Finset (A j)) := by
          by_contra hcon
          push Not at hcon
          have h1 := (hx j).2
          have : (univ : Finset (A j)) = ∅ := eq_empty_of_forall_notMem hcon
          rw [this, sum_empty] at h1
          norm_num at h1
        exact ⟨b⟩
      exact hne ⟨fun j => (this j).some⟩
    obtain ⟨a0⟩ := hne
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a0)
    set D : ℝ := ∑ j, (Fintype.card (A j) : ℝ)
    -- componentwise bound
    have hcomp : ∀ c, |utilGrad u i x c - utilGrad u i y c| ≤ M * ∑ j, ∑ b, |x j b - y j b| := by
      intro c
      rw [utilGrad_eq_Phi, utilGrad_eq_Phi]
      refine le_trans (abs_Phi_sub_le (u i) M hM0 hM _ _ (fun j => (sum_abs_update x hx i c j).le)
        (fun j => (sum_abs_update y hy i c j).le)) ?_
      apply mul_le_mul_of_nonneg_left _ hM0
      apply sum_le_sum
      intro j _
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, sub_self, abs_zero, sum_const_zero]
        exact sum_nonneg fun b _ => abs_nonneg _
      · simp [Function.update_of_ne hj]
    -- ℓ¹ ≤ √D ℓ²
    have hl1 : ∑ j, ∑ b, |x j b - y j b| ≤ Real.sqrt D * pl2 (x - y) := by
      have e1 : ∑ j, ∑ b, |x j b - y j b| =
          ∑ p ∈ univ.sigma (fun _ => univ), |x p.1 p.2 - y p.1 p.2| :=
        sum_sigma' _ _ (fun j b => |x j b - y j b|)
      have e2 : pl2 (x - y) = Real.sqrt (∑ p ∈ univ.sigma (fun (_ : ι) => (univ : Finset _)),
          (x p.1 p.2 - y p.1 p.2) ^ 2) := by
        rw [pl2]; congr 1
        exact sum_sigma' _ _ (fun j b => (x - y) j b ^ 2)
      have e3 : D = ((univ.sigma (fun (j : ι) => (univ : Finset (A j)))).card : ℝ) := by
        simp [D, card_sigma]
      rw [e1, e2, e3, ← Real.sqrt_mul (by positivity)]
      apply Real.le_sqrt_of_sq_le
      have := sq_sum_le_card_mul_sum_sq (s := univ.sigma (fun (j : ι) => (univ : Finset (A j))))
        (f := fun p => |x p.1 p.2 - y p.1 p.2|)
      simpa [sq_abs] using this
    have hDi : (Fintype.card (A i) : ℝ) ≤ D :=
      single_le_sum (f := fun j => (Fintype.card (A j) : ℝ)) (fun j _ => by positivity) (mem_univ i)
    have hpl := Real.sqrt_nonneg (∑ j, ∑ b, (x - y) j b ^ 2)
    set R := M * (Real.sqrt D * pl2 (x - y))
    have hR : 0 ≤ R := mul_nonneg hM0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hcomp' : ∀ c, |(utilGrad u i x - utilGrad u i y) c| ≤ R := fun c =>
      le_trans (hcomp c) (mul_le_mul_of_nonneg_left hl1 hM0)
    rw [l2, Real.sqrt_le_left (by positivity)]
    calc ∑ c, (utilGrad u i x - utilGrad u i y) c ^ 2 ≤ ∑ _c : A i, R ^ 2 :=
          sum_le_sum fun c _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp' c) 2
      _ = (Fintype.card (A i) : ℝ) * R ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ D * R ^ 2 := mul_le_mul_of_nonneg_right hDi (sq_nonneg _)
      _ = (D * M * pl2 (x - y)) ^ 2 := by
          have hD0le : 0 ≤ D := sum_nonneg fun j _ => by positivity
          simp only [R]
          rw [mul_pow, mul_pow, Real.sq_sqrt hD0le]
          ring
