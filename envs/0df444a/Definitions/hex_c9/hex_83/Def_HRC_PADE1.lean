-- Prove2me | Definitions.hex_c9.hex_83.Def_HRC_PADE1
-- name    : HRC_PADE1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:24.951016+00:00
-- url     : https://prove2.me/theorems/c9835fb0-e8bc-53a1-9de5-0f921aa51b74
-- title:
--   Hypergraph recovery library, part PADE1 (sparse recovery from power sums)
-- statement:
--   Part `HRC_PADE1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component PADE (sparse recovery from power sums).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Sparse recovery from power sums in linear workspace: the key equation solved by the extended Euclidean (Sugiyama) algorithm, Forney-type coefficient recovery, their correctness in the power-sum setting, and recovery with locations among a candidate list.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.PADE.Defs`: PADE/Defs — O(K)-space sparse recovery from power sums (computable algorithms)
--
--   - `Solutions.PADE.EEA`: PADE/EEA — correctness of the extended Euclidean (Sugiyama) locator computation
--
--   - `Solutions.PADE.Spec`: PADE/Spec — the power-sum setting: key equation, coprimality, `padeLam_spec`, Forney `padeCoef_spec`
--
--   - `Solutions.PADE.Among`: PADE/Among — `padeCheck` and recovery with locations among a candidate list
--
--   It builds on the parts `HRC_LA1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Appendix A.3

import Definitions.hex_b9.hex_ba.Def_HRC_LA1

section
namespace HypRecov.PADE
open HypRecov.LA
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F]
def eeaLoop (K : ℕ) : ℕ → List F → List F → List F → List F → Option (List F × List F)
  | 0, _, _, _, _ => none
  | n + 1, r0, r1, t0, t1 =>
    if (pTrim r1).length ≤ K then some (r1, t1)
    else
      let qr := pDivMod r0 r1
      let q := pTrim qr.1
      eeaLoop K n r1 (pTrim qr.2) t1 (pTrim (pSub t0 (pMul q t1)))
def monoList (N : ℕ) : List F := List.replicate N 0 ++ [1]
def padeLam (K : ℕ) (s : List F) : Option (List F) :=
  match eeaLoop K (2 * K + 2) (monoList (2 * K)) (pTrim (s.take (2 * K))) [] [1] with
  | none => none
  | some (_, t1) =>
    let a := t1.getD 0 0
    if a ≠ 0 ∧ (pTrim t1).length ≤ K + 1 then some (pTrim (pScale a⁻¹ t1)) else none
def padeOmega (K : ℕ) (s lam : List F) : List F := (pMul lam s).take K
def padeCoef (K : ℕ) (s lam : List F) (x : F) : F :=
  -x * pEval (padeOmega K s lam) x⁻¹ / pEval (pDeriv lam) x⁻¹
def powSum (pairs : List (F × F)) (j : ℕ) : F := (pairs.map (fun p => p.2 * p.1 ^ j)).sum
def padeCheck (K : ℕ) (s : List F) (pairs : List (F × F)) : Bool :=
  (List.range (2 * K)).all (fun j => decide (s.getD j 0 = powSum pairs j))
def padeAmong (K : ℕ) (s : List F) (cands : List F) : Option (List (F × F)) :=
  match padeLam K s with
  | none => none
  | some lam =>
    let xs := cands.filter (fun x => decide (x ≠ 0) && decide (pEval lam x⁻¹ = 0))
    if xs.length + 1 = lam.length then
      let pairs := xs.map (fun x => (x, padeCoef K s lam x))
      if xs.length ≤ K ∧ xs.Nodup ∧ (∀ p ∈ pairs, p.2 ≠ 0) ∧ padeCheck K s pairs = true then
        some pairs
      else none
    else none
end HypRecov.PADE

end
section
namespace HypRecov.PADE
open HypRecov.LA Polynomial
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F]
structure Inv (K N : ℕ) (S r0 r1 t0 t1 : F[X]) : Prop where
  bez : ∃ a0 a1 : F[X], r0 = a0 * X ^ N + t0 * S ∧ r1 = a1 * X ^ N + t1 * S ∧
      (a0 * t1 - a1 * t0 = 1 ∨ a0 * t1 - a1 * t0 = -1)
  dr : r1.degree < r0.degree
  dt : t0.degree < t1.degree
  nd : t1.natDegree + r0.natDegree = N
  kr : K ≤ r0.natDegree
theorem Inv.step {K N : ℕ} {S r0 r1 t0 t1 : F[X]} (h : Inv K N S r0 r1 t0 t1)
    (hK : (K : WithBot ℕ) ≤ r1.degree) :
    Inv K N S r1 (r0 % r1) t1 (t0 - (r0 / r1) * t1) := by
  obtain ⟨⟨a0, a1, h0, h1, hdet⟩, hdr, hdt, hnd, hkr⟩ := h
  have hr1 : r1 ≠ 0 := by
    intro h'; rw [h', degree_zero] at hK; exact absurd hK (by simp)
  have ht1 : t1 ≠ 0 := by
    intro h'; rw [h', degree_zero] at hdt; exact absurd hdt (by simp)
  set q := r0 / r1 with hq
  have hdm := EuclideanDomain.div_add_mod r0 r1
  rw [← hq] at hdm
  have hmod : (r0 % r1).degree < r1.degree := degree_mod_lt r0 hr1
  have hdeg0 : (r1 * q).degree = r0.degree := by
    have : r1 * q = r0 - r0 % r1 := by rw [eq_sub_iff_add_eq]; exact hdm
    rw [this, degree_sub_eq_left_of_degree_lt (hmod.trans hdr)]
  have hq0 : q ≠ 0 := by
    intro h'; rw [h', mul_zero, degree_zero] at hdeg0
    exact absurd hdeg0.symm (ne_of_gt (lt_of_le_of_lt bot_le hdr))
  have hr0 : r0 ≠ 0 := by
    intro h'; rw [h', degree_zero] at hdr; exact absurd hdr (by simp)
  have hnat0 : r1.natDegree + q.natDegree = r0.natDegree := by
    rw [← natDegree_mul hr1 hq0]; exact natDegree_eq_of_degree_eq hdeg0
  have hlt : r1.natDegree < r0.natDegree := natDegree_lt_natDegree hr1 hdr
  have hqpos : 0 < q.natDegree := by omega
  have hdt' : t0.degree < (q * t1).degree := by
    rw [degree_mul, degree_eq_natDegree hq0]
    refine hdt.trans_le ?_
    rw [degree_eq_natDegree ht1]; norm_cast; omega
  have hsub : (t0 - q * t1).degree = (q * t1).degree := degree_sub_eq_right_of_degree_lt hdt'
  refine ⟨⟨a1, a0 - q * a1, h1, ?_, ?_⟩, hmod, ?_, ?_, ?_⟩
  · rw [EuclideanDomain.mod_eq_sub_mul_div, ← hq, h0, h1]; ring
  · rcases hdet with hd | hd
    · right; linear_combination (-1 : F[X]) * hd
    · left; linear_combination (-1 : F[X]) * hd
  · rw [hsub, degree_mul, degree_eq_natDegree hq0, degree_eq_natDegree ht1]
    norm_cast; omega
  · rw [natDegree_eq_of_degree_eq hsub, natDegree_mul hq0 ht1]; omega
  · exact le_natDegree_of_coe_le_degree hK
theorem length_pTrim_le_iff (l : List F) (m : ℕ) :
    (pTrim l).length ≤ m ↔ (toPoly l).degree < m := by
  by_cases h : toPoly l = 0
  · rw [h, degree_zero, (pTrim_eq_nil_iff l).mpr h]; simp
  · rw [pTrim_length_eq l h, degree_eq_natDegree h]; norm_cast
theorem eeaLoop_spec (K N : ℕ) (S : F[X]) :
    ∀ (n : ℕ) (r0 r1 t0 t1 : List F),
      Inv K N S (toPoly r0) (toPoly r1) (toPoly t0) (toPoly t1) → (pTrim r1).length ≤ n + K →
      ∃ r0' r t0' t, eeaLoop K (n + 1) r0 r1 t0 t1 = some (r, t) ∧
        Inv K N S (toPoly r0') (toPoly r) (toPoly t0') (toPoly t) ∧ (toPoly r).degree < K := by
  intro n
  induction n with
  | zero =>
    intro r0 r1 t0 t1 hI hL
    refine ⟨r0, r1, t0, t1, ?_, hI, (length_pTrim_le_iff r1 K).mp (by omega)⟩
    simp [eeaLoop, show (pTrim r1).length ≤ K by omega]
  | succ n ih =>
    intro r0 r1 t0 t1 hI hL
    by_cases hstop : (pTrim r1).length ≤ K
    · exact ⟨r0, r1, t0, t1, by simp [eeaLoop, hstop], hI, (length_pTrim_le_iff r1 K).mp hstop⟩
    · have hK : (K : WithBot ℕ) ≤ (toPoly r1).degree := by
        have := (length_pTrim_le_iff r1 K).not.mp hstop
        exact not_lt.mp this
      have hI' := hI.step hK
      set qr := pDivMod r0 r1 with hqr
      have hI'' : Inv K N S (toPoly r1) (toPoly (pTrim qr.2)) (toPoly t1)
          (toPoly (pTrim (pSub t0 (pMul (pTrim qr.1) t1)))) := by
        simpa [hqr, (pDivMod_spec r0 r1).1, (pDivMod_spec r0 r1).2] using hI'
      have hL' : (pTrim (pTrim qr.2)).length ≤ n + K := by
        rw [length_pTrim_le_iff]
        have h1 := hI''.dr
        have hr1 : toPoly r1 ≠ 0 := by
          intro h'; rw [h', degree_zero] at hK; exact absurd hK (by simp)
        have h2 := pTrim_length_eq r1 hr1
        refine h1.trans_le ?_
        rw [degree_eq_natDegree hr1]
        exact_mod_cast (by omega : (toPoly r1).natDegree ≤ n + K)
      obtain ⟨r0', r, t0', t, he, hI3, hd⟩ := ih r1 (pTrim qr.2) t1 _ hI'' hL'
      refine ⟨r0', r, t0', t, ?_, hI3, hd⟩
      rw [eeaLoop, if_neg hstop]
      exact he
theorem degree_mul_lt_of {p q : F[X]} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.degree < b) :
    (p * q).degree < ((a + b : ℕ) : WithBot ℕ) := by
  by_cases hq0 : q = 0
  · simp [hq0]
  by_cases hp0 : p = 0
  · simp [hp0]
  rw [degree_eq_natDegree (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0]
  rw [degree_eq_natDegree hq0] at hq
  have : q.natDegree < b := by exact_mod_cast hq
  exact_mod_cast (by omega : p.natDegree + q.natDegree < a + b)
theorem eq_zero_of_X_pow_mul_degree_lt {N : ℕ} {P Q : F[X]} (hP : P = X ^ N * Q)
    (hd : P.degree < N) : Q = 0 := by
  by_contra hQ
  have hX : (X ^ N : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [hP, degree_eq_natDegree (mul_ne_zero hX hQ), natDegree_mul hX hQ, natDegree_X_pow] at hd
  have : N + Q.natDegree < N := by exact_mod_cast hd
  omega
theorem final_step {K : ℕ} {S R0 R1 T0 T1 Λ Ω : F[X]} (h : Inv K (2 * K) S R0 R1 T0 T1)
    (hR1 : R1.degree < K) (hΛd : Λ.natDegree ≤ K) (hΩd : Ω.degree < K) (hΛ0 : Λ ≠ 0)
    (hcop : IsCoprime Λ Ω) (hkey : X ^ (2 * K) ∣ Λ * S - Ω) :
    ∃ μ : F, μ ≠ 0 ∧ T1 = C μ * Λ := by
  obtain ⟨⟨a0, a1, -, h1, hdet⟩, -, -, hnd, hkr⟩ := h
  obtain ⟨B, hB⟩ := hkey
  have hT1 : T1.natDegree ≤ K := by omega
  have hP : Λ * R1 - T1 * Ω = X ^ (2 * K) * (Λ * a1 + T1 * B) := by
    rw [h1]; linear_combination T1 * hB
  have hdeg : (Λ * R1 - T1 * Ω).degree < ((2 * K : ℕ) : WithBot ℕ) := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · have := degree_mul_lt_of hΛd hR1; rwa [show K + K = 2 * K by ring] at this
    · have := degree_mul_lt_of hT1 hΩd; rwa [show K + K = 2 * K by ring] at this
  have hQ := eq_zero_of_X_pow_mul_degree_lt hP hdeg
  have hEq : Λ * R1 = T1 * Ω := by
    have := hP; rw [hQ, mul_zero] at this; exact sub_eq_zero.mp this
  have hdvd : Λ ∣ T1 * Ω := ⟨R1, hEq.symm⟩
  obtain ⟨μ, hμ⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have ha1 : a1 = -(μ * B) := by
    apply mul_left_cancel₀ hΛ0
    rw [hμ] at hQ; linear_combination hQ
  have hunit : IsUnit μ := by
    rcases hdet with hd | hd
    · refine IsUnit.of_mul_eq_one (a0 * Λ + B * T0) ?_
      rw [hμ, ha1] at hd; linear_combination hd
    · refine IsUnit.of_mul_eq_one (-(a0 * Λ + B * T0)) ?_
      rw [hμ, ha1] at hd; linear_combination -hd
  obtain ⟨r, hr, hrμ⟩ := Polynomial.isUnit_iff.mp hunit
  exact ⟨r, hr.ne_zero, by rw [hμ, ← hrμ, mul_comm]⟩
theorem toPoly_monoList (N : ℕ) : toPoly (monoList N : List F) = X ^ N := by
  induction N with
  | zero => simp [monoList]
  | succ N ih =>
    simp only [monoList, List.replicate_succ, List.cons_append, toPoly_cons, map_zero, zero_add] at ih ⊢
    rw [ih, pow_succ, mul_comm]
theorem padeLam_of_key (K : ℕ) (s : List F) (Λ Ω : F[X]) (hΛ0 : Λ.coeff 0 = 1)
    (hΛd : Λ.natDegree ≤ K) (hΩd : Ω.degree < K) (hcop : IsCoprime Λ Ω)
    (hkey : X ^ (2 * K) ∣ Λ * toPoly (s.take (2 * K)) - Ω) :
    ∃ l, padeLam K s = some l ∧ toPoly l = Λ ∧ Trimmed l := by
  set S := toPoly (s.take (2 * K)) with hS
  have hΛne : Λ ≠ 0 := by intro h'; rw [h'] at hΛ0; simp at hΛ0
  have hI : Inv K (2 * K) S (toPoly (monoList (2 * K))) (toPoly (pTrim (s.take (2 * K))))
      (toPoly ([] : List F)) (toPoly [(1 : F)]) := by
    rw [toPoly_monoList, toPoly_pTrim, ← hS]
    refine ⟨⟨1, 0, by simp, by simp, Or.inl (by simp)⟩, ?_, ?_, ?_, ?_⟩
    · rw [degree_X_pow]
      refine (degree_toPoly_lt _).trans_le ?_
      exact_mod_cast (List.length_take_le _ _)
    · simp
    · simp
    · simp; omega
  have hL : (pTrim (pTrim (s.take (2 * K)))).length ≤ (2 * K + 1) + K := by
    have := length_pTrim_le (pTrim (s.take (2 * K))); have := length_pTrim_le (s.take (2 * K))
    have := List.length_take_le (2 * K) s; omega
  obtain ⟨R0, R1, T0, T1, he, hI', hd⟩ := eeaLoop_spec K (2 * K) S _ _ _ _ _ hI hL
  obtain ⟨μ, hμ, hT⟩ := final_step hI' hd hΛd hΩd hΛne hcop (by rw [hS]; exact hkey)
  have ha : T1.getD 0 0 = μ := by
    rw [← coeff_toPoly, hT, coeff_C_mul, hΛ0, mul_one]
  have hlen : (pTrim T1).length ≤ K + 1 := by
    rw [length_pTrim_le_iff, hT, degree_C_mul hμ]
    exact (degree_le_of_natDegree_le hΛd).trans_lt (by exact_mod_cast Nat.lt_succ_self K)
  refine ⟨pTrim (pScale (T1.getD 0 0)⁻¹ T1), ?_, ?_, pTrim_trimmed _⟩
  · simp only [padeLam, he, ha]
    rw [if_pos ⟨hμ, hlen⟩]
  · rw [toPoly_pTrim, toPoly_pScale, ha, hT, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hμ, C_1, one_mul]
end HypRecov.PADE

end
section
namespace HypRecov.PADE
open HypRecov.LA Polynomial Finset
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {t : ℕ}
noncomputable def lamPoly (x : Fin t → F) : F[X] := ∏ i, (1 - C (x i) * X)
noncomputable def lamExcept (x : Fin t → F) (i : Fin t) : F[X] := ∏ l ∈ univ.erase i, (1 - C (x l) * X)
noncomputable def omegaPoly (x c : Fin t → F) : F[X] := ∑ i, C (c i) * lamExcept x i
theorem lamPoly_eq_mul (x : Fin t → F) (i : Fin t) :
    lamPoly x = (1 - C (x i) * X) * lamExcept x i :=
  (Finset.mul_prod_erase univ (fun l => 1 - C (x l) * X) (mem_univ i)).symm
theorem lamPoly_coeff_zero (x : Fin t → F) : (lamPoly x).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, lamPoly, eval_prod]; simp
theorem lamPoly_ne_zero (x : Fin t → F) : lamPoly x ≠ 0 := by
  intro h; have := lamPoly_coeff_zero x; rw [h] at this; simp at this
theorem natDegree_factor_le (a : F) : (1 - C a * X).natDegree ≤ 1 := by compute_degree
theorem natDegree_factor (a : F) (ha : a ≠ 0) : (1 - C a * X).natDegree = 1 := by
  compute_degree!
theorem degree_factor (a : F) (ha : a ≠ 0) : (1 - C a * X).degree = 1 := by
  compute_degree!
theorem natDegree_lamPoly_le (x : Fin t → F) : (lamPoly x).natDegree ≤ t := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (1 - C (x i) * X).natDegree ≤ ∑ _i : Fin t, 1 :=
        sum_le_sum (f := fun i => (1 - C (x i) * X).natDegree) fun i _ => natDegree_factor_le _
    _ = t := by simp
theorem natDegree_lamPoly (x : Fin t → F) (hx0 : ∀ i, x i ≠ 0) : (lamPoly x).natDegree = t := by
  rw [lamPoly, natDegree_prod _ _ (fun i _ => ?_)]
  · simp [natDegree_factor _ (hx0 _)]
  · intro h; have := natDegree_factor _ (hx0 i); rw [h] at this; simp at this
theorem degree_omegaPoly_lt (x c : Fin t → F) : (omegaPoly x c).degree < t := by
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht; simp [omegaPoly]
  have : (omegaPoly x c).natDegree ≤ t - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ l ∈ univ.erase i, (1 - C (x l) * X).natDegree ≤ ∑ _l ∈ univ.erase i, 1 :=
          sum_le_sum (f := fun l => (1 - C (x l) * X).natDegree) fun l _ => natDegree_factor_le _
      _ = t - 1 := by simp [card_erase_of_mem]
  refine (degree_le_natDegree).trans_lt ?_
  exact_mod_cast (by omega : (omegaPoly x c).natDegree < t)
theorem prodExcept_ne_zero {x : Fin t → F} (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (i : Fin t) : ∏ l ∈ univ.erase i, (1 - x l * (x i)⁻¹) ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro l hl
  rw [sub_ne_zero, ne_comm, Ne, mul_inv_eq_one₀ (hx0 i)]
  exact fun h => (mem_erase.mp hl).1 (hx h)
theorem eval_lamExcept_other (x : Fin t → F) (hx0 : ∀ i, x i ≠ 0) {i j : Fin t} (hij : j ≠ i) :
    (lamExcept x j).eval (x i)⁻¹ = 0 := by
  rw [lamExcept, eval_prod]
  refine prod_eq_zero (i := i) (mem_erase.mpr ⟨fun h => hij h.symm, mem_univ _⟩) ?_
  simp [hx0 i]
theorem eval_lamExcept_self (x : Fin t → F) (i : Fin t) :
    (lamExcept x i).eval (x i)⁻¹ = ∏ l ∈ univ.erase i, (1 - x l * (x i)⁻¹) := by
  rw [lamExcept, eval_prod]; simp
theorem eval_omegaPoly (x c : Fin t → F) (hx0 : ∀ i, x i ≠ 0) (i : Fin t) :
    (omegaPoly x c).eval (x i)⁻¹ = c i * ∏ l ∈ univ.erase i, (1 - x l * (x i)⁻¹) := by
  rw [omegaPoly, eval_finsetSum, sum_eq_single i]
  · rw [eval_mul, eval_C, eval_lamExcept_self]
  · intro j _ hj; rw [eval_mul, eval_lamExcept_other x hx0 hj, mul_zero]
  · intro h; exact absurd (mem_univ i) h
theorem eval_derivative_lamPoly (x : Fin t → F) (hx0 : ∀ i, x i ≠ 0) (i : Fin t) :
    (derivative (lamPoly x)).eval (x i)⁻¹ = (∏ l ∈ univ.erase i, (1 - x l * (x i)⁻¹)) * -(x i) := by
  rw [lamPoly, derivative_prod_finset, eval_finsetSum, sum_eq_single i]
  · rw [eval_mul, ← lamExcept, eval_lamExcept_self]; simp
  · intro j _ hj; rw [eval_mul, ← lamExcept, eval_lamExcept_other x hx0 hj, zero_mul]
  · intro h; exact absurd (mem_univ i) h
theorem isCoprime_lam_omega {x c : Fin t → F} (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hc : ∀ i, c i ≠ 0) : IsCoprime (lamPoly x) (omegaPoly x c) := by
  refine IsCoprime.prod_left fun i _ => ?_
  refine (irreducible_of_degree_eq_one (degree_factor _ (hx0 i))).coprime_iff_not_dvd.mpr ?_
  intro hd
  have h0 : (1 - C (x i) * X).eval (x i)⁻¹ = 0 := by simp [hx0 i]
  have := eval_eq_zero_of_dvd_of_eval_eq_zero hd h0
  rw [eval_omegaPoly x c hx0] at this
  exact mul_ne_zero (hc i) (prodExcept_ne_zero hx hx0 i) this
theorem key_eq (x c : Fin t → F) (N : ℕ) (s' : List F)
    (hs : ∀ j < N, s'.getD j 0 = ∑ i, c i * x i ^ j) :
    X ^ N ∣ lamPoly x * toPoly s' - omegaPoly x c := by
  set G : F[X] := ∑ i, C (c i) * ∑ j ∈ range N, (C (x i) * X) ^ j with hG
  have h1 : X ^ N ∣ toPoly s' - G := by
    refine X_pow_dvd_iff.mpr fun d hd => ?_
    rw [coeff_sub, coeff_toPoly, hs d hd, hG, finsetSum_coeff, sub_eq_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul, finsetSum_coeff]
    simp only [mul_pow, ← C_pow, coeff_C_mul_X_pow]
    rw [sum_ite_eq]; simp [hd]
  have h2 : lamPoly x * G - omegaPoly x c = ∑ i, -(C (c i) * lamExcept x i * (C (x i) * X) ^ N) := by
    rw [hG, omegaPoly, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [lamPoly_eq_mul x i]
    have := mul_neg_geom_sum (C (x i) * X) N
    linear_combination (C (c i) * lamExcept x i) * this
  have h3 : X ^ N ∣ lamPoly x * G - omegaPoly x c := by
    rw [h2]
    exact dvd_sum fun i _ => ⟨-(C (c i) * lamExcept x i * C (x i) ^ N), by ring⟩
  have : lamPoly x * toPoly s' - omegaPoly x c =
      lamPoly x * (toPoly s' - G) + (lamPoly x * G - omegaPoly x c) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) h3
theorem getD_take_of_lt (s : List F) {n j : ℕ} (hj : j < n) : (s.take n).getD j 0 = s.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj]
theorem padeLam_spec (K : ℕ) (s : List F) (x c : Fin t → F) (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (hc : ∀ i, c i ≠ 0) (htK : t ≤ K)
    (hs : ∀ j < 2 * K, s.getD j 0 = ∑ i, c i * x i ^ j) :
    ∃ l, padeLam K s = some l ∧ toPoly l = ∏ i, (1 - C (x i) * X) ∧ Trimmed l ∧
      l.length = t + 1 := by
  obtain ⟨l, hl, hlt, htr⟩ := padeLam_of_key K s (lamPoly x) (omegaPoly x c) (lamPoly_coeff_zero x)
    ((natDegree_lamPoly_le x).trans htK)
    ((degree_omegaPoly_lt x c).trans_le (by exact_mod_cast htK))
    (isCoprime_lam_omega hx hx0 hc)
    (key_eq x c _ _ fun j hj => by rw [getD_take_of_lt s hj, hs j hj])
  refine ⟨l, hl, hlt, htr, ?_⟩
  have h1 := htr.natDegree
  rw [hlt, natDegree_lamPoly x hx0] at h1
  have : l ≠ [] := by
    intro h; rw [h, toPoly_nil] at hlt; exact lamPoly_ne_zero x hlt.symm
  have := List.length_pos_iff.mpr this
  omega
theorem toPoly_padeOmega (K : ℕ) (s : List F) (x c : Fin t → F) (htK : t ≤ K)
    (hs : ∀ j < 2 * K, s.getD j 0 = ∑ i, c i * x i ^ j) (lam : List F)
    (hlam : toPoly lam = lamPoly x) : toPoly (padeOmega K s lam) = omegaPoly x c := by
  have hkey := key_eq x c (2 * K) s hs
  ext j
  rw [coeff_toPoly, padeOmega, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs with hj
  · rw [← List.getD_eq_getElem?_getD, ← coeff_toPoly, toPoly_pMul, hlam]
    have := X_pow_dvd_iff.mp hkey j (by omega)
    rwa [coeff_sub, sub_eq_zero] at this
  · simp only [Option.getD_none]
    symm
    refine coeff_eq_zero_of_degree_lt ((degree_omegaPoly_lt x c).trans_le ?_)
    exact_mod_cast (by omega : t ≤ j)
theorem padeCoef_spec (K : ℕ) (s : List F) (x c : Fin t → F) (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (htK : t ≤ K)
    (hs : ∀ j < 2 * K, s.getD j 0 = ∑ i, c i * x i ^ j) (lam : List F)
    (hlam : toPoly lam = ∏ i, (1 - C (x i) * X)) (i : Fin t) :
    padeCoef K s lam (x i) = c i := by
  have hlam' : toPoly lam = lamPoly x := hlam
  rw [padeCoef, pEval_eq, pEval_eq, toPoly_padeOmega K s x c htK hs lam hlam', toPoly_pDeriv, hlam',
    eval_omegaPoly x c hx0, eval_derivative_lamPoly x hx0]
  have hP := prodExcept_ne_zero hx hx0 i
  have hxi := hx0 i
  set P := ∏ l ∈ univ.erase i, (1 - x l * (x i)⁻¹)
  rw [show -x i * (c i * P) = c i * (P * -x i) by ring, mul_div_assoc,
    div_self (mul_ne_zero hP (neg_ne_zero.mpr hxi)), mul_one]
end HypRecov.PADE

end
section
namespace HypRecov.PADE
open HypRecov.LA Polynomial Finset
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {t : ℕ}
theorem padeCheck_iff (K : ℕ) (s : List F) (pairs : List (F × F)) :
    padeCheck K s pairs = true ↔ ∀ j < 2 * K, s.getD j 0 = powSum pairs j := by
  simp [padeCheck, List.all_eq_true]
theorem powSum_perm {L L' : List (F × F)} (h : L.Perm L') (j : ℕ) : powSum L j = powSum L' j := by
  unfold powSum; exact (h.map _).sum_eq
theorem powSum_ofFn (x c : Fin t → F) (j : ℕ) :
    powSum (List.ofFn fun i => (x i, c i)) j = ∑ i, c i * x i ^ j := by
  simp [powSum, List.map_ofFn, List.sum_ofFn]
theorem eval_lam_inv_eq_zero_iff (x : Fin t → F) (lam : List F)
    (hlam : toPoly lam = ∏ i, (1 - C (x i) * X)) {y : F} (hy : y ≠ 0) :
    pEval lam y⁻¹ = 0 ↔ ∃ i, x i = y := by
  rw [pEval_eq, hlam, eval_prod, prod_eq_zero_iff]
  simp only [mem_univ, true_and, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  refine exists_congr fun i => ?_
  rw [sub_eq_zero, eq_comm, mul_inv_eq_one₀ hy]
theorem padeAmong_complete (K : ℕ) (s : List F) (x c : Fin t → F) (hx : Function.Injective x)
    (hx0 : ∀ i, x i ≠ 0) (hc : ∀ i, c i ≠ 0) (htK : t ≤ K)
    (hs : ∀ j < 2 * K, s.getD j 0 = ∑ i, c i * x i ^ j)
    (cands : List F) (hcands : ∀ i, x i ∈ cands) (hnd : cands.Nodup) :
    ∃ L, padeAmong K s cands = some L ∧ L.Perm (List.ofFn fun i => (x i, c i)) := by
  obtain ⟨lam, hl, hlt, -, hlen⟩ := padeLam_spec K s x c hx hx0 hc htK hs
  set xs := cands.filter (fun y => decide (y ≠ 0) && decide (pEval lam y⁻¹ = 0)) with hxs
  have hmem : ∀ y, y ∈ xs ↔ y ∈ List.ofFn x := by
    intro y
    rw [hxs, List.mem_filter, List.mem_ofFn]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨-, hy, h⟩; exact (eval_lam_inv_eq_zero_iff x lam hlt hy).mp h
    · rintro ⟨i, rfl⟩
      exact ⟨hcands i, hx0 i, (eval_lam_inv_eq_zero_iff x lam hlt (hx0 i)).mpr ⟨i, rfl⟩⟩
  have hxsnd : xs.Nodup := hnd.filter _
  have hperm : xs.Perm (List.ofFn x) :=
    (List.perm_ext_iff_of_nodup hxsnd (List.nodup_ofFn.mpr hx)).mpr hmem
  have hxlen : xs.length = t := by rw [hperm.length_eq, List.length_ofFn]
  set g : F → F × F := fun y => (y, padeCoef K s lam y) with hg
  have hpairs : (xs.map g).Perm (List.ofFn fun i => (x i, c i)) := by
    refine (hperm.map g).trans ?_
    rw [List.map_ofFn]
    refine List.Perm.of_eq (congrArg List.ofFn (funext fun i => ?_))
    simp [hg, padeCoef_spec K s x c hx hx0 htK hs lam hlt i]
  have hnz : ∀ p ∈ xs.map g, p.2 ≠ 0 := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hpairs.mem_iff.mp hp)
    exact hc i
  have hchk : padeCheck K s (xs.map g) = true := by
    rw [padeCheck_iff]
    intro j hj
    rw [powSum_perm hpairs, powSum_ofFn, hs j hj]
  refine ⟨xs.map g, ?_, hpairs⟩
  simp only [padeAmong, hl]
  rw [← hxs, if_pos (by rw [hxlen, hlen]), if_pos ⟨hxlen ▸ htK, hxsnd, hnz, hchk⟩]
theorem padeAmong_sound (K : ℕ) (s cands : List F) (L : List (F × F))
    (h : padeAmong K s cands = some L) :
    (∀ j < 2 * K, s.getD j 0 = powSum L j) ∧ L.length ≤ K ∧ (L.map Prod.fst).Nodup ∧
      ∀ p ∈ L, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ∈ cands := by
  unfold padeAmong at h
  split at h
  · exact absurd h (by simp)
  rename_i lam _
  simp only at h
  split_ifs at h with h1 h2
  obtain ⟨hK, hnd, hnz, hchk⟩ := h2
  cases h
  refine ⟨(padeCheck_iff K s _).mp hchk, by simpa using hK, by rw [List.map_map]; convert hnd; exact List.map_id' _, ?_⟩
  intro p hp
  refine ⟨?_, hnz p hp, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    have := (List.mem_filter.mp hy).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    exact (List.mem_filter.mp hy).1
theorem padeLam_length_le (K : ℕ) (s l : List F) (h : padeLam K s = some l) :
    l.length ≤ K + 1 ∧ Trimmed l := by
  unfold padeLam at h
  split at h
  · exact absurd h (by simp)
  rename_i r t1 _
  simp only at h
  split_ifs at h with h1
  cases h
  refine ⟨?_, pTrim_trimmed _⟩
  rw [length_pTrim_le_iff, toPoly_pScale, degree_C_mul (inv_ne_zero h1.1)]
  exact (length_pTrim_le_iff t1 _).mp h1.2
end HypRecov.PADE

end


