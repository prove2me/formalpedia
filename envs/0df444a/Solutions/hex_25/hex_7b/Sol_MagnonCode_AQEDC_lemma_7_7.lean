-- Prove2me | solution 1 for MagnonCode.AQEDC.lemma_7_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:11:08.721984+00:00
-- url     : https://prove2.me/submissions/4e9df6f6-2b35-4ed2-8941-8cc615a36a18

import Mathlib
import Definitions.hex_53.hex_18.Def_MagnonCode_AQEDC_psiNorm

open scoped Matrix
open Finset

namespace MagnonCodeNormAux

open MagnonCode.AQEDC

/-- Set of sites carrying `0`. -/
def zs {n : ℕ} (y : Fin n → Fin 2) : Finset (Fin n) := univ.filter fun i => y i = 0

/-- Closed form of `S₋^r |Ψ⟩`. -/
noncomputable def F (n r : ℕ) (y : Fin n → Fin 2) : ℂ :=
  if (zs y).card = r + 1 then (r.factorial : ℂ) * ∑ j ∈ zs y, omega n ^ j.val else 0

lemma sMinus_mulVec {n : ℕ} (m : Fin n) (v : (Fin n → Fin 2) → ℂ) (y : Fin n → Fin 2) :
    (sMinus m *ᵥ v) y = if y m = 0 then v (Function.update y m 1) else 0 := by
  have key : ∀ x : Fin n → Fin 2, (x m = 1 ∧ y = Function.update x m 0) ↔
      (y m = 0 ∧ x = Function.update y m 1) := by
    intro x
    constructor
    · rintro ⟨hx, rfl⟩
      refine ⟨by simp, ?_⟩
      funext i
      by_cases hi : i = m
      · subst hi; simp [hx]
      · simp [hi]
    · rintro ⟨hy, rfl⟩
      refine ⟨by simp, ?_⟩
      funext i
      by_cases hi : i = m
      · subst hi; simp [hy]
      · simp [hi]
  simp only [Matrix.mulVec, dotProduct, sMinus, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp_rw [key]
  by_cases hy : y m = 0
  · simp [hy]
  · simp [hy]

lemma SMinus_mulVec {n : ℕ} (v : (Fin n → Fin 2) → ℂ) (y : Fin n → Fin 2) :
    (SMinus n *ᵥ v) y = ∑ m ∈ zs y, v (Function.update y m 1) := by
  rw [SMinus, Matrix.sum_mulVec, Finset.sum_apply]
  simp_rw [sMinus_mulVec]
  rw [zs, Finset.sum_filter]

lemma zs_update {n : ℕ} (y : Fin n → Fin 2) (m : Fin n) :
    zs (Function.update y m 1) = (zs y).erase m := by
  ext i
  by_cases hi : i = m
  · subst hi; simp [zs]
  · simp [zs, hi]

lemma star_omega_mul (n : ℕ) : star (omega n) * omega n = 1 := by
  rw [omega, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_exp]
  simp

lemma zs_eq_singleton {n : ℕ} (y : Fin n → Fin 2) (r : Fin n) :
    (y r = 0 ∧ Function.update y r 1 = fun _ => (1 : Fin 2)) ↔ zs y = {r} := by
  constructor
  · rintro ⟨hr, hu⟩
    ext i
    by_cases hi : i = r
    · subst hi; simp [zs, hr]
    · have := congrFun hu i
      simp [Function.update_of_ne hi] at this
      simp [zs, hi, this]
  · intro h
    have hm : ∀ i, y i = 0 ↔ i = r := fun i => by
      have := congrArg (i ∈ ·) h
      simpa [zs] using this
    refine ⟨(hm r).2 rfl, ?_⟩
    funext i
    by_cases hi : i = r
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      have := (hm i).not.2 hi
      omega

lemma Psi_eq (n : ℕ) : Psi n = F n 0 := by
  funext y
  simp only [Psi, Pi.smul_apply, Finset.sum_apply, sMinus_mulVec, smul_eq_mul]
  have h1 : ∀ r : Fin n, (if y r = 0 then
      (Pi.single (fun _ => (1 : Fin 2)) (1 : ℂ) : (Fin n → Fin 2) → ℂ) (Function.update y r 1)
      else 0) = if zs y = {r} then 1 else 0 := by
    intro r
    by_cases h : zs y = {r}
    · obtain ⟨h1, h2⟩ := (zs_eq_singleton y r).2 h
      simp [h, h1, h2]
    · rw [if_neg h]
      split_ifs with hr
      · rw [Pi.single_apply, if_neg]
        exact fun h2 => h ((zs_eq_singleton y r).1 ⟨hr, h2⟩)
      · rfl
  simp_rw [h1, mul_ite, mul_one, mul_zero]
  rw [F]
  by_cases hc : (zs y).card = 0 + 1
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc
    rw [if_pos hc, hj]
    simp_rw [Finset.singleton_inj]
    rw [Finset.sum_ite_eq]
    simp only [mem_univ, if_true, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [pow_succ, ← mul_assoc, mul_comm _ (omega n ^ _), mul_assoc, star_omega_mul, mul_one]
  · rw [if_neg hc, Finset.mul_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    · simp
    · intro h; apply hc; simp [h]

lemma SMinus_F (n r : ℕ) : SMinus n *ᵥ F n r = F n (r + 1) := by
  funext y
  rw [SMinus_mulVec]
  simp_rw [F, zs_update]
  set Z := zs y
  by_cases hc : Z.card = r + 1 + 1
  · rw [if_pos hc]
    have h1 : ∀ m ∈ Z, (if (Z.erase m).card = r + 1 then
        (r.factorial : ℂ) * ∑ j ∈ Z.erase m, omega n ^ j.val else 0) =
        (r.factorial : ℂ) * ((∑ j ∈ Z, omega n ^ j.val) - omega n ^ m.val) := by
      intro m hm
      rw [if_pos (by rw [Finset.card_erase_of_mem hm, hc]; rfl), Finset.sum_erase_eq_sub hm]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hc,
      Nat.factorial_succ]
    push_cast
    ring
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    rw [Finset.card_erase_of_mem hm]
    have := Finset.card_pos.2 ⟨m, hm⟩
    omega

lemma PsiDesc_eq (n r : ℕ) : PsiDesc n r = F n r := by
  induction r with
  | zero => simp [PsiDesc, Psi_eq]
  | succ r ih =>
    rw [← SMinus_F, ← ih, PsiDesc, PsiDesc, pow_succ', ← Matrix.mulVec_mulVec]

lemma sum_omega {n : ℕ} (hn : 2 ≤ n) : ∑ j : Fin n, omega n ^ j.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => omega n ^ j)]
  exact (Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero (by omega)

lemma card_count {n : ℕ} (r : ℕ) {j k : Fin n} (hjk : j ≠ k) :
    ((powersetCard (r + 1) (univ : Finset (Fin n))).filter (fun Z => j ∈ Z ∧ k ∉ Z)).card =
      (n - 2).choose r := by
  have hT : (((univ : Finset (Fin n)).erase j).erase k).card = n - 2 := by
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hjk]), Finset.card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  rw [← hT, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun Z => Z.erase j) (fun W => insert j W) ?_ ?_ ?_ ?_
  · intro Z hZ
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hZ
    simp only [mem_coe]
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [mem_erase] at hi ⊢
      exact ⟨fun h => hZ.2.2 (h ▸ hi.2), hi.1, mem_univ _⟩
    · rw [Finset.card_erase_of_mem hZ.2.1, hZ.1]; rfl
  · intro W hW
    simp only [mem_coe, Finset.mem_powersetCard] at hW
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq]
    have hjW : j ∉ W := fun h => by simpa using hW.1 h
    refine ⟨?_, mem_insert_self _ _, ?_⟩
    · rw [Finset.card_insert_of_notMem hjW, hW.2]
    · intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hjk h.symm
      · simpa using hW.1 h
  · intro Z hZ
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq] at hZ
    exact Finset.insert_erase hZ.2.1
  · intro W hW
    simp only [mem_coe, Finset.mem_powersetCard] at hW
    have hjW : j ∉ W := fun h => by simpa using hW.1 h
    exact Finset.erase_insert hjW

lemma key_sum {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ∑ Z ∈ powersetCard (r + 1) (univ : Finset (Fin n)),
      star (∑ j ∈ Z, omega n ^ j.val) * ∑ k ∈ Z, omega n ^ k.val =
        (n : ℂ) * ((n - 2).choose r : ℕ) := by
  set g : Fin n → Fin n → ℂ := fun j k => star (omega n ^ j.val) * omega n ^ k.val
  have hrow : ∀ j, ∑ k, g j k = 0 := fun j => by
    simp only [g]; rw [← Finset.mul_sum, sum_omega hn, mul_zero]
  have hdiag : ∀ j, g j j = 1 := fun j => by
    simp only [g, star_pow, ← mul_pow, star_omega_mul, one_pow]
  have step1 : ∀ Z : Finset (Fin n), star (∑ j ∈ Z, omega n ^ j.val) * ∑ k ∈ Z, omega n ^ k.val =
      -∑ j, ∑ k, if j ∈ Z ∧ k ∉ Z then g j k else 0 := by
    intro Z
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have : ∀ j ∈ Z, ∑ k ∈ Z, star (omega n ^ j.val) * omega n ^ k.val =
        -∑ k ∈ Zᶜ, g j k := by
      intro j _
      have := Finset.sum_add_sum_compl Z (g j)
      rw [hrow] at this
      simp only [g] at this ⊢
      linear_combination this
    rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
    congr 1
    simp only [ite_and, ← Finset.mem_compl, Finset.sum_ite_mem, univ_inter, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
  have hterm : ∀ j k, ∑ Z ∈ powersetCard (r + 1) (univ : Finset (Fin n)),
      (if j ∈ Z ∧ k ∉ Z then g j k else 0) =
        (((n - 2).choose r : ℕ) : ℂ) * g j k - if j = k then (((n - 2).choose r : ℕ) : ℂ) else 0 := by
    intro j k
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, hdiag, Finset.filter_false_of_mem (fun Z _ => by simp)]
      simp
    · rw [if_neg hjk, card_count r hjk, sub_zero]
  rw [Finset.sum_congr rfl (fun Z _ => step1 Z), Finset.sum_neg_distrib, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := powersetCard (r + 1) univ) (t := univ)]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, Finset.sum_ite_eq, mem_univ,
    if_true]
  simp

lemma sum_zs {n : ℕ} (G : Finset (Fin n) → ℂ) : ∑ y : Fin n → Fin 2, G (zs y) = ∑ Z, G Z := by
  let e : (Fin n → Fin 2) ≃ Finset (Fin n) :=
    { toFun := zs
      invFun := fun Z i => if i ∈ Z then 0 else 1
      left_inv := fun y => by
        funext i
        by_cases h : y i = 0
        · simp [zs, h]
        · simp [zs, h]; omega
      right_inv := fun Z => by ext i; by_cases h : i ∈ Z <;> simp [zs, h] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma inner_F {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    star (F n r) ⬝ᵥ F n s =
      if r = s then ((r.factorial : ℂ)) ^ 2 * ((n : ℂ) * ((n - 2).choose r : ℕ)) else 0 := by
  let Fz : ℕ → Finset (Fin n) → ℂ := fun r Z =>
    if Z.card = r + 1 then (r.factorial : ℂ) * ∑ j ∈ Z, omega n ^ j.val else 0
  have hF : ∀ r y, F n r y = Fz r (zs y) := fun _ _ => rfl
  simp only [dotProduct, Pi.star_apply, hF]
  rw [sum_zs (fun Z => star (Fz r Z) * Fz s Z)]
  split_ifs with hrs
  · subst hrs
    rw [← key_sum hn r, Finset.mul_sum, powersetCard_eq_filter, powerset_univ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Z _ => ?_
    simp only [Fz]
    split_ifs
    · simp only [star_mul', Complex.star_def, Complex.conj_natCast]
      rw [← Complex.star_def]
      ring
    · simp
  · refine Finset.sum_eq_zero fun Z _ => ?_
    simp only [Fz]
    split_ifs with h1 h2 <;> first | omega | simp

end MagnonCodeNormAux

open MagnonCode.AQEDC MagnonCodeNormAux in
theorem MagnonCodeNormAux.norm_psiDesc_copy (n r s : ℕ) (hr : r + 2 ≤ n) (hs : s + 2 ≤ n) :
    star (PsiDesc n r) ⬝ᵥ PsiDesc n s =
        (if r = s then
          (((n : ℝ) * (Nat.factorial (n - 2) : ℝ) * (Nat.factorial r : ℝ) /
            (Nat.factorial (n - 2 - r) : ℝ) : ℝ) : ℂ) else 0) ∧
      star (psiNorm n r) ⬝ᵥ psiNorm n s = if r = s then 1 else 0 := by
  have hn : 2 ≤ n := by omega
  have hP : star (PsiDesc n r) ⬝ᵥ PsiDesc n s =
      if r = s then ((r.factorial : ℂ)) ^ 2 * ((n : ℂ) * ((n - 2).choose r : ℕ)) else 0 := by
    rw [PsiDesc_eq, PsiDesc_eq, inner_F hn]
  have hC : ((n - 2).choose r : ℂ) * (r.factorial : ℂ) * ((n - 2 - r).factorial : ℂ) =
      ((n - 2).factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n - 2)
  have hfr : ((n - 2 - r).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hrf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hnf : ((n - 2).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  constructor
  · rw [hP]
    split_ifs with h
    · push_cast
      rw [eq_div_iff hfr]
      linear_combination (n : ℂ) * (r.factorial : ℂ) * hC
    · rfl
  · simp only [psiNorm, star_smul, smul_dotProduct, dotProduct_smul, hP]
    split_ifs with h
    · subst h
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      field_simp
      linear_combination hC
    · simp

namespace MagnonCode77Aux

open MagnonCode.AQEDC MagnonCodeNormAux

lemma omega_pow_n (n : ℕ) (hn : n ≠ 0) : omega n ^ n = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  have : (n : ℂ) * (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [this, Complex.exp_two_pi_mul_I]

lemma norm_omega (n : ℕ) : ‖omega n‖ = 1 := by
  have h := star_omega_mul n
  have h2 : (‖omega n‖ : ℂ) ^ 2 = 1 := by
    rw [← Complex.conj_mul']; exact h
  have : ‖omega n‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg (omega n)]

lemma norm_F_shift {n : ℕ} [NeZero n] (s : ℕ) (t : Fin n) (x : Fin n → Fin 2) :
    ‖F n s (fun j => x (j + t))‖ = ‖F n s x‖ := by
  have hz : (zs (fun j => x (j + t))).map (Equiv.addRight t).toEmbedding = zs x := by
    ext k
    simp only [zs, Finset.mem_map, Finset.mem_filter, mem_univ, true_and,
      Equiv.coe_toEmbedding, Equiv.coe_addRight]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hk; exact ⟨k - t, by simpa using hk, by simp⟩
  have hcard : (zs (fun j => x (j + t))).card = (zs x).card := by
    rw [← hz, Finset.card_map]
  have hsum : omega n ^ t.val * ∑ j ∈ zs (fun j => x (j + t)), omega n ^ j.val =
      ∑ j ∈ zs x, omega n ^ j.val := by
    rw [← hz, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, Fin.val_add]
    rw [← pow_add, pow_eq_pow_mod _ (omega_pow_n n (NeZero.ne n)), add_comm]
  simp only [F, hcard]
  split_ifs
  · rw [← hsum, norm_mul, norm_mul, norm_mul, norm_pow, norm_omega, one_pow, one_mul]
  · rfl

lemma psiNorm_eq (n s : ℕ) : ∃ c : ℂ, ∀ x, psiNorm n s x = c * F n s x :=
  ⟨_, fun x => by rw [psiNorm, PsiDesc_eq, Pi.smul_apply, smul_eq_mul]⟩

lemma total (n s : ℕ) (hs : s + 2 ≤ n) : ∑ x, ‖psiNorm n s x‖ ^ 2 = 1 := by
  have h := (norm_psiDesc_copy n s s hs hs).2
  rw [if_pos rfl, dotProduct] at h
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul'] at h
  exact_mod_cast h

lemma site_sum {n : ℕ} (s : ℕ) (hs : s + 2 ≤ n) (i : Fin n) :
    ∑ x, (if x i = 0 then ‖psiNorm n s x‖ ^ 2 else 0) = ((s : ℝ) + 1) / n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c, hc⟩ := psiNorm_eq n s
  set g : (Fin n → Fin 2) → ℝ := fun x => ‖psiNorm n s x‖ ^ 2
  have hshift : ∀ (t : Fin n) x, g (fun j => x (j + t)) = g x := fun t x => by
    simp only [g, hc, norm_mul, norm_F_shift]
  set f : Fin n → ℝ := fun i => ∑ x, if x i = 0 then g x else 0
  have hf : ∀ i j, f j = f i := by
    intro i j
    let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
      { toFun := fun x k => x (k + (i - j))
        invFun := fun y k => y (k - (i - j))
        left_inv := fun x => by funext k; simp
        right_inv := fun y => by funext k; simp }
    simp only [f]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (e x) j = x i := by simp [e]
    rw [this]
    simp only [e, Equiv.coe_fn_mk]
    rw [hshift]
  have hsumf : ∑ j, f j = ((s : ℝ) + 1) * ∑ x, g x := by
    simp only [f]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hzc : (univ.filter fun j => x j = 0) = zs x := rfl
    rw [hzc]
    by_cases hcard : (zs x).card = s + 1
    · rw [hcard]; push_cast; ring
    · have : g x = 0 := by simp [g, hc, F, hcard]
      rw [this]; ring
  have hall : ∑ j, f j = (n : ℝ) * f i := by
    rw [Finset.sum_congr rfl (fun j _ => hf i j), Finset.sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have htot : ∑ x, g x = 1 := total n s hs
  change f i = _
  rw [eq_div_iff hn]
  have h3 := hsumf.symm.trans hall
  rw [htot] at h3
  linarith [mul_comm (f i) (n : ℝ)]

end MagnonCode77Aux

open MagnonCode.AQEDC MagnonCode77Aux in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 1 ≤ s → s + 2 ≤ n → ∀ A : Finset (Fin n),
      1 - C * (A.card : ℝ) * (s : ℝ) / (n : ℝ) ≤
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 => ∀ i ∈ A, x i = 1),
          ‖psiNorm n s x‖ ^ 2 := by
  refine ⟨2, by norm_num, fun n s hs1 hs A => ?_⟩
  set g : (Fin n → Fin 2) → ℝ := fun x => ‖psiNorm n s x‖ ^ 2
  have hg : ∀ x, 0 ≤ g x := fun x => by positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : Fin n → Fin 2 => ∀ i ∈ A, x i = 1) g
  rw [total n s hs] at hsplit
  have hbad : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin 2 => ¬∀ i ∈ A, x i = 1), g x ≤
      ∑ i ∈ A, ∑ x, (if x i = 0 then g x else 0) := by
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnn : ∀ j ∈ A, 0 ≤ (if x j = 0 then g x else 0) := fun j _ => by
      split_ifs
      · exact hg x
      · exact le_refl 0
    split_ifs with h
    · exact Finset.sum_nonneg hnn
    · obtain ⟨i, hi, hx⟩ := not_forall₂.mp h
      have hx0 : x i = 0 := by omega
      calc g x = (if x i = 0 then g x else 0) := by rw [if_pos hx0]
        _ ≤ _ := Finset.single_le_sum (f := fun i => if x i = 0 then g x else 0) hnn hi
  rw [Finset.sum_congr rfl (fun i _ => site_sum s hs i), Finset.sum_const, nsmul_eq_mul] at hbad
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hA : (0 : ℝ) ≤ A.card := by positivity
  have key : (A.card : ℝ) * (((s : ℝ) + 1) / n) ≤ 2 * A.card * s / n := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hn]; nlinarith
  change 1 - 2 * (A.card : ℝ) * s / n ≤ ∑ x ∈ _, g x
  linarith
