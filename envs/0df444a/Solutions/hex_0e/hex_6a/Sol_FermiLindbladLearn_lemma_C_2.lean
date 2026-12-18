-- Prove2me | solution 1 for FermiLindbladLearn.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:07:43.435912+00:00
-- url     : https://prove2.me/submissions/2062e763-3700-4d96-9664-37d11cac1ae2

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator
import Definitions.hex_9e.hex_26.Def_FermiLindbladLearn_Recovery
import Theorems.hex_b7.hex_5a.Thm_FermiLindbladLearn_proposition_5_8
import Theorems.hex_28.hex_01.Thm_FermiLindbladLearn_theorem_5_9

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators Matrix ComplexOrder
open FermiLindbladLearn FermiCap.Gaussian LindbladTolerant.Testing

namespace Maj

/-! ### Pauli strings -/

lemma ps_mul {n : ℕ} (σ τ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString σ * pauliString τ = pauliString (fun k => σ k * τ k) := by
  ext x z
  simp only [pauliString, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k b => σ k (x k) b * τ k b (z k))).symm

lemma ps_one {n : ℕ} : pauliString (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x z
  simp only [pauliString, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ z k := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma ps_smul {n : ℕ} (c : Fin n → ℂ) (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    pauliString (fun k => c k • σ k) = (∏ k, c k) • pauliString σ := by
  ext x z
  simp only [pauliString, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma ps_conjTranspose {n : ℕ} (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliString σ)ᴴ = pauliString (fun k => (σ k)ᴴ) := by
  ext x z
  simp only [pauliString, Matrix.conjTranspose_apply, star_prod]

/-! ### Single-qubit Pauli algebra -/

lemma X_herm : pauliXᴴ = pauliX := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX]
lemma Y_herm : pauliYᴴ = pauliY := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY]
lemma Z_herm : pauliZᴴ = pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ]
lemma X_sq : pauliX * pauliX = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
lemma Y_sq : pauliY * pauliY = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
lemma Z_sq : pauliZ * pauliZ = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma XZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma YZ : pauliY * pauliZ = -(pauliZ * pauliY) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
lemma XY : pauliX * pauliY = -(pauliY * pauliX) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]


/-! ### Jordan–Wigner Majoranas -/

/-- The site factor of `γ_p` at site `k`. -/
noncomputable def sig (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k.val < p.val / 2 then pauliZ
  else if k.val = p.val / 2 then (if p.val % 2 = 0 then pauliX else pauliY) else 1

lemma maj_eq (n : ℕ) (p : Fin (2 * n)) : majorana n p = pauliString (sig n p) := rfl

lemma sig_herm (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : (sig n p k)ᴴ = sig n p k := by
  unfold sig
  split_ifs <;> simp [X_herm, Y_herm, Z_herm]

lemma sig_sq (n : ℕ) (p : Fin (2 * n)) (k : Fin n) : sig n p k * sig n p k = 1 := by
  unfold sig
  split_ifs <;> simp [X_sq, Y_sq, Z_sq]

lemma maj_herm (n : ℕ) (p : Fin (2 * n)) : (majorana n p)ᴴ = majorana n p := by
  rw [maj_eq, ps_conjTranspose]
  simp only [sig_herm]

lemma maj_sq (n : ℕ) (p : Fin (2 * n)) : majorana n p * majorana n p = 1 := by
  rw [maj_eq, ps_mul]
  simp only [sig_sq]
  exact ps_one

lemma sig_anti (n : ℕ) (p q : Fin (2 * n)) (hpq : p.val < q.val) (k : Fin n) :
    sig n p k * sig n q k =
      (if k.val = p.val / 2 then (-1 : ℂ) else 1) • (sig n q k * sig n p k) := by
  unfold sig
  by_cases h1 : k.val < p.val / 2
  · have h2 : k.val < q.val / 2 := by omega
    have h3 : k.val ≠ p.val / 2 := by omega
    simp [h1, h2, h3]
  · by_cases h3 : k.val = p.val / 2
    · rw [if_neg h1, if_pos h3, if_pos h3]
      by_cases h4 : k.val < q.val / 2
      · rw [if_pos h4]
        split_ifs <;> simp [XZ, YZ]
      · have h5 : k.val = q.val / 2 := by omega
        have hp : p.val % 2 = 0 := by omega
        have hq : ¬ (q.val % 2 = 0) := by omega
        rw [if_neg h4, if_pos h5, if_pos hp, if_neg hq]
        simp [XY]
    · rw [if_neg h1, if_neg h3, if_neg h3]
      simp

lemma maj_anti (n : ℕ) (p q : Fin (2 * n)) (hpq : p ≠ q) :
    majorana n p * majorana n q = -(majorana n q * majorana n p) := by
  have key : ∀ p q : Fin (2 * n), p.val < q.val →
      majorana n p * majorana n q = -(majorana n q * majorana n p) := by
    intro p q h
    rw [maj_eq, maj_eq, ps_mul, ps_mul]
    simp only [sig_anti n p q h]
    rw [ps_smul]
    have : ∏ k : Fin n, (if k.val = p.val / 2 then (-1 : ℂ) else 1) = -1 := by
      have hk : p.val / 2 < n := by have := p.isLt; omega
      rw [Finset.prod_eq_single (⟨p.val / 2, hk⟩ : Fin n)]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h'; exact hb (Fin.ext h')
      · simp
    rw [this, neg_one_smul]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with h | h
  · exact key p q h
  · rw [key q p h, neg_neg]

/-- The parity anticommutes with every Majorana. -/
lemma par_anti (n : ℕ) (p : Fin (2 * n)) :
    majorana n p * parity n = -(parity n * majorana n p) := by
  rw [maj_eq, parity, ps_mul, ps_mul]
  have hs : ∀ k : Fin n, sig n p k * pauliZ =
      (if k.val = p.val / 2 then (-1 : ℂ) else 1) • (pauliZ * sig n p k) := by
    intro k
    unfold sig
    split_ifs with h1 h2 h3 h3 <;> first | (exfalso; omega) | simp [XZ, YZ]
  simp only [hs]
  rw [ps_smul]
  have : ∏ k : Fin n, (if k.val = p.val / 2 then (-1 : ℂ) else 1) = -1 := by
    have hk : p.val / 2 < n := by have := p.isLt; omega
    rw [Finset.prod_eq_single (⟨p.val / 2, hk⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'; exact hb (Fin.ext h')
    · simp
  rw [this, neg_one_smul]

lemma par_sq (n : ℕ) : parity n * parity n = 1 := by
  rw [parity, ps_mul]
  simp only [Z_sq]
  exact ps_one


/-! ### Words in the Majoranas -/

/-- The ordered product of the Majoranas of a word. -/
noncomputable def pg (n : ℕ) (L : List (Fin (2 * n))) : Op n := (L.map (majorana n)).prod

lemma pg_cons (n : ℕ) (a : Fin (2 * n)) (L : List (Fin (2 * n))) :
    pg n (a :: L) = majorana n a * pg n L := by simp [pg]

lemma pg_append (n : ℕ) (L L' : List (Fin (2 * n))) : pg n (L ++ L') = pg n L * pg n L' := by
  simp [pg]

lemma pg_mul_gam (n : ℕ) (c : Fin (2 * n)) (W : List (Fin (2 * n))) :
    pg n W * majorana n c = ((-1 : ℂ) ^ (W.length + W.count c)) • (majorana n c * pg n W) := by
  induction W with
  | nil => simp [pg]
  | cons b W ih =>
    rw [pg_cons, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc]
    by_cases hb : b = c
    · subst hb
      rw [List.count_cons_self, List.length_cons, Matrix.mul_assoc]
      congr 1
      ring
    · rw [maj_anti n b c hb, List.count_cons_of_ne hb, List.length_cons,
        Matrix.neg_mul, smul_neg, ← neg_smul, Matrix.mul_assoc]
      congr 1
      ring

lemma pg_mul_par (n : ℕ) (W : List (Fin (2 * n))) :
    pg n W * parity n = ((-1 : ℂ) ^ W.length) • (parity n * pg n W) := by
  induction W with
  | nil => simp [pg]
  | cons b W ih =>
    rw [pg_cons, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, par_anti,
      Matrix.neg_mul, smul_neg, ← neg_smul, List.length_cons, Matrix.mul_assoc]
    congr 1
    ring

lemma pg_reverse (n : ℕ) (L : List (Fin (2 * n))) (hL : L.Nodup) :
    (L.reverse.map (majorana n)).prod = ((-1 : ℂ) ^ (L.length.choose 2)) • pg n L := by
  induction L with
  | nil => simp [pg]
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.reverse_cons, List.map_append, List.prod_append, ih hL.2]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [Matrix.smul_mul, pg_mul_gam, List.count_eq_zero_of_not_mem hL.1, add_zero, smul_smul,
      ← pg_cons, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right]
    congr 1
    ring

lemma pg_mul_rev (n : ℕ) (L : List (Fin (2 * n))) :
    pg n L * (L.reverse.map (majorana n)).prod = 1 := by
  induction L with
  | nil => simp [pg]
  | cons a L ih =>
    rw [pg_cons, List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
    rw [show majorana n a * pg n L * ((L.reverse.map (majorana n)).prod * majorana n a) =
      majorana n a * (pg n L * (L.reverse.map (majorana n)).prod) * majorana n a by
        simp only [Matrix.mul_assoc], ih, Matrix.mul_one, maj_sq]

lemma pg_herm (n : ℕ) (L : List (Fin (2 * n))) :
    (pg n L)ᴴ = (L.reverse.map (majorana n)).prod := by
  rw [pg, Matrix.conjTranspose_list_prod, List.map_map]
  have : (Matrix.conjTranspose ∘ majorana n) = majorana n := funext fun p => maj_herm n p
  rw [this, List.map_reverse]

lemma trace_zero_of_anti (n : ℕ) (M g : Op n) (hg : g * g = 1) (hMg : M * g = -(g * M)) :
    M.trace = 0 := by
  have key : M.trace = -M.trace := by
    calc M.trace = (M * g * g).trace := by rw [Matrix.mul_assoc, hg, Matrix.mul_one]
      _ = (g * (M * g)).trace := Matrix.trace_mul_comm _ _
      _ = (g * (-(g * M))).trace := by rw [hMg]
      _ = -(g * g * M).trace := by rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -M.trace := by rw [hg, Matrix.one_mul]
  have h2 : (2 : ℂ) * M.trace = 0 := by linear_combination key
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact h

lemma trace_pg_zero (n : ℕ) (W : List (Fin (2 * n))) (c : Fin (2 * n))
    (h : Odd (W.length + W.count c) ∨ Odd W.length) : (pg n W).trace = 0 := by
  rcases h with h | h
  · apply trace_zero_of_anti n _ (majorana n c) (maj_sq n c)
    rw [pg_mul_gam, h.neg_one_pow, neg_one_smul]
  · apply trace_zero_of_anti n _ (parity n) (par_sq n)
    rw [pg_mul_par, h.neg_one_pow, neg_one_smul]


/-! ### Majorana monomials -/

/-- The increasing list of the elements of `A`. -/
def LA (m : ℕ) (A : Lab m) : List (Fin (2 * m)) :=
  (List.finRange (2 * m)).filter (fun p => decide (p ∈ A))

lemma LA_nodup (m : ℕ) (A : Lab m) : (LA m A).Nodup := (List.nodup_finRange _).filter _

lemma mem_LA (m : ℕ) (A : Lab m) (c : Fin (2 * m)) : c ∈ LA m A ↔ c ∈ A := by
  simp [LA, List.mem_filter]

lemma length_LA (m : ℕ) (A : Lab m) : (LA m A).length = A.card := by
  have h1 : (LA m A).toFinset = A := by
    ext c; simp [List.mem_toFinset, mem_LA]
  rw [← List.toFinset_card_of_nodup (LA_nodup m A), h1]

lemma monomial_eq (m : ℕ) (A : Lab m) :
    monomial m (fun p => decide (p ∈ A)) = pg m (LA m A) := by
  have key : ∀ L : List (Fin (2 * m)),
      (L.map (fun p => if decide (p ∈ A) = true then majorana m p else 1)).prod =
        pg m (L.filter (fun p => decide (p ∈ A))) := by
    intro L
    induction L with
    | nil => simp [pg]
    | cons b L ih =>
      rw [List.map_cons, List.prod_cons, ih, List.filter_cons]
      by_cases hb : b ∈ A
      · simp [hb, pg_cons]
      · simp [hb]
  exact key _

lemma Gam_eq (m : ℕ) (A : Lab m) :
    Gam m A = (Complex.I ^ (A.card * (A.card - 1) / 2)) • pg m (LA m A) := by
  unfold Gam
  rw [monomial_eq]

lemma Gam_herm (m : ℕ) (A : Lab m) : (Gam m A)ᴴ = Gam m A := by
  rw [Gam_eq, Matrix.conjTranspose_smul, pg_herm, pg_reverse m _ (LA_nodup m A), smul_smul,
    length_LA, Nat.choose_two_right]
  congr 1
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
  congr 1
  ring

lemma Gam_sq (m : ℕ) (A : Lab m) : Gam m A * Gam m A = 1 := by
  calc Gam m A * Gam m A = Gam m A * (Gam m A)ᴴ := by rw [Gam_herm]
    _ = 1 := by
      rw [Gam_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pg_herm,
        pg_mul_rev, star_pow, Complex.star_def, Complex.conj_I, ← mul_pow,
        show (Complex.I * -Complex.I) = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_pow,
        one_smul]

lemma Gam_trace_ne (m : ℕ) (A B : Lab m) (hAB : A ≠ B) : (Gam m A * Gam m B).trace = 0 := by
  rw [Gam_eq, Gam_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    ← pg_append]
  obtain ⟨c, hc⟩ : ∃ c, c ∈ symmDiff A B := by
    by_contra h; push Not at h
    exact hAB (Finset.symmDiff_eq_empty.mp (Finset.eq_empty_of_forall_notMem h))
  have hcount : (LA m A ++ LA m B).count c = 1 := by
    rw [List.count_append]
    rw [Finset.mem_symmDiff] at hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [List.count_eq_one_of_mem (LA_nodup m A) ((mem_LA m A c).mpr h1),
        List.count_eq_zero_of_not_mem (fun h => h2 ((mem_LA m B c).mp h))]
    · rw [List.count_eq_zero_of_not_mem (fun h => h2 ((mem_LA m A c).mp h)),
        List.count_eq_one_of_mem (LA_nodup m B) ((mem_LA m B c).mpr h1)]
  have hlen : (LA m A ++ LA m B).length = A.card + B.card := by
    rw [List.length_append, length_LA, length_LA]
  rw [trace_pg_zero m _ c (by
    rcases Nat.even_or_odd (A.card + B.card) with he | ho
    · left; rw [hcount, hlen]; exact he.add_one
    · right; rw [hlen]; exact ho), smul_zero]


/-! ### Completeness -/

lemma card_fock (m : ℕ) : Fintype.card (Fock m) = 2 ^ m := by
  simp [Fock, Qubits]

lemma Gam_orth (m : ℕ) (A B : Lab m) :
    ∑ p : Fock m, ∑ q : Fock m, Gam m A p q * star (Gam m B p q) =
      if A = B then (2 : ℂ) ^ m else 0 := by
  have h1 : ∀ p q, star (Gam m B p q) = Gam m B q p := by
    intro p q
    have := congrFun (congrFun (Gam_herm m B) q) p
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [h1]
  have h2 : ∑ p : Fock m, ∑ q : Fock m, Gam m A p q * Gam m B q p = (Gam m A * Gam m B).trace := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h2]
  split_ifs with hAB
  · subst hAB
    rw [Gam_sq, Matrix.trace_one, card_fock]
    push_cast; ring
  · exact Gam_trace_ne m A B hAB

/-- The completeness relation in the form `Σ_A conj(Γ_A)_{pq} (Γ_A)_{p'q'} = d δ δ`. -/
lemma Gam_complete (m : ℕ) (p q p' q' : Fock m) :
    ∑ A : Lab m, star (Gam m A p q) * Gam m A p' q' =
      if p = p' ∧ q = q' then (2 : ℂ) ^ m else 0 := by
  let W : Matrix (Lab m) (Fock m × Fock m) ℂ := Matrix.of fun A pq => Gam m A pq.1 pq.2
  have hW : W * Wᴴ = ((2 : ℂ) ^ m) • (1 : Matrix (Lab m) (Lab m) ℂ) := by
    ext A B
    simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
    rw [Gam_orth]
    split_ifs <;> simp
  have hcard : Fintype.card (Lab m) = Fintype.card (Fock m × Fock m) := by
    rw [Fintype.card_prod, card_fock]
    simp [Lab, Fintype.card_finset]
    ring
  let e : Lab m ≃ Fock m × Fock m := Fintype.equivOfCardEq hcard
  let W' : Matrix (Fock m × Fock m) (Fock m × Fock m) ℂ := W.submatrix e.symm id
  have hW' : W' * W'ᴴ = ((2 : ℂ) ^ m) • (1 : Matrix (Fock m × Fock m) (Fock m × Fock m) ℂ) := by
    have : W' * W'ᴴ = (W * Wᴴ).submatrix e.symm e.symm := by
      simp only [W', Matrix.conjTranspose_submatrix]
      rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    rw [this, hW]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.symm.injective.eq_iff]
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h1 : (((2 : ℂ) ^ m)⁻¹ • W') * W'ᴴ = 1 := by
    rw [Matrix.smul_mul, hW', smul_smul, inv_mul_cancel₀ hd, one_smul]
  have h2 : W'ᴴ * (((2 : ℂ) ^ m)⁻¹ • W') = 1 := mul_eq_one_comm.mp h1
  have h3 : W'ᴴ * W' = ((2 : ℂ) ^ m) • (1 : Matrix (Fock m × Fock m) (Fock m × Fock m) ℂ) := by
    rw [Matrix.mul_smul] at h2
    have := congrArg (fun M => ((2 : ℂ) ^ m) • M) h2
    simp only [smul_smul, mul_inv_cancel₀ hd, one_smul] at this
    exact this
  have h4 := congrFun (congrFun h3 (p, q)) (p', q')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, W', W, Matrix.submatrix_apply, id, Matrix.of_apply] at h4
  rw [← Equiv.sum_comp e] at h4
  simp only [Equiv.symm_apply_apply] at h4
  rw [h4]
  simp only [Prod.mk.injEq]
  split_ifs <;> simp

/-- (26). -/
lemma eq26 (m : ℕ) (p q r s : Fock m) :
    ∑ A : Lab m, Gam m A p q * Gam m A r s =
      (2 : ℂ) ^ m * (if p = s then 1 else 0) * (if q = r then 1 else 0) := by
  have h := Gam_complete m q p r s
  have hs : ∀ A : Lab m, star (Gam m A q p) = Gam m A p q := by
    intro A
    have := congrFun (congrFun (Gam_herm m A) p) q
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [hs] at h
  rw [h]
  by_cases h1 : q = r <;> by_cases h2 : p = s <;> simp [h1, h2]


lemma sum_conj (m : ℕ) (X : MOp m) :
    ∑ A : Lab m, Gam m A * X * Gam m A = ((2 : ℂ) ^ m * X.trace) • (1 : MOp m) := by
  ext p s
  have e1 : (∑ A : Lab m, Gam m A * X * Gam m A) p s =
      ∑ q : Fock m, ∑ r : Fock m, X r q * ∑ A : Lab m, Gam m A p r * Gam m A q s := by
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Finset.sum_congr rfl fun A _ => by ring
  rw [e1]
  simp only [eq26]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  by_cases hps : p = s
  · simp only [hps, if_true, mul_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single q]
    · simp; ring
    · intro r _ hr; simp [hr]
    · simp
  · simp [hps]


lemma trace_pairs (m : ℕ) (M X : MOp m) :
    (M * X).trace = ∑ x : Fock m × Fock m, M x.1 x.2 * X x.2 x.1 := by
  rw [Fintype.sum_prod_type]
  simp [Matrix.trace, Matrix.mul_apply]

lemma sum_trace_trace (m : ℕ) (X Y : MOp m) :
    ∑ A : Lab m, (Gam m A * X).trace * (Gam m A * Y).trace = (2 : ℂ) ^ m * (X * Y).trace := by
  simp only [trace_pairs, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have e1 : ∀ x : Fock m × Fock m, ∑ A : Lab m, ∑ y : Fock m × Fock m,
      Gam m A x.1 x.2 * X x.2 x.1 * (Gam m A y.1 y.2 * Y y.2 y.1) =
      ∑ y : Fock m × Fock m, X x.2 x.1 * Y y.2 y.1 *
        ∑ A : Lab m, Gam m A x.1 x.2 * Gam m A y.1 y.2 := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring
  simp only [e1, eq26]
  have e2 : ∀ x : Fock m × Fock m, ∑ y : Fock m × Fock m, X x.2 x.1 * Y y.2 y.1 *
      ((2 : ℂ) ^ m * (if x.1 = y.2 then 1 else 0) * (if x.2 = y.1 then 1 else 0)) =
      (2 : ℂ) ^ m * (X x.2 x.1 * Y x.1 x.2) := by
    intro x
    rw [Finset.sum_eq_single (x.2, x.1)]
    · simp; ring
    · intro y _ hy
      by_cases h1 : x.1 = y.2
      · by_cases h2 : x.2 = y.1
        · exfalso; apply hy; ext <;> simp [h1, h2]
        · simp [h2]
      · simp [h1]
    · simp
  simp only [e2]
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun x => rfl)


lemma eq27 (m : ℕ) (X Y Z W : MOp m) :
    ∑ C : Lab m, ∑ D : Lab m,
      (Gam m C * X * Gam m D * Y).trace * (Gam m C * Z * Gam m D * W).trace =
        ((2 : ℂ) ^ m) ^ 2 * (X * W).trace * (Y * Z).trace := by
  rw [Finset.sum_comm]
  have h1 : ∀ D : Lab m, ∑ C : Lab m,
      (Gam m C * X * Gam m D * Y).trace * (Gam m C * Z * Gam m D * W).trace =
      (2 : ℂ) ^ m * (W * X * (Gam m D * (Y * Z) * Gam m D)).trace := by
    intro D
    have h := sum_trace_trace m (X * Gam m D * Y) (Z * Gam m D * W)
    have e : ∀ C : Lab m, Gam m C * (X * Gam m D * Y) = Gam m C * X * Gam m D * Y := by
      intro C; simp only [Matrix.mul_assoc]
    have e' : ∀ C : Lab m, Gam m C * (Z * Gam m D * W) = Gam m C * Z * Gam m D * W := by
      intro C; simp only [Matrix.mul_assoc]
    simp only [e, e'] at h
    rw [h]
    congr 1
    have e2 : X * Gam m D * Y * (Z * Gam m D * W) = (X * Gam m D * (Y * Z) * Gam m D) * W := by
      simp only [Matrix.mul_assoc]
    rw [e2, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [h1]
  rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_conj, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm W X]
  ring

lemma pg_mul_gam_notin (n : ℕ) (c : Fin (2 * n)) (W : List (Fin (2 * n))) (hc : c ∉ W) :
    pg n W * majorana n c = ((-1 : ℂ) ^ W.length) • (majorana n c * pg n W) := by
  rw [pg_mul_gam, List.count_eq_zero_of_not_mem hc, add_zero]

lemma par_conj_pg (n : ℕ) (W : List (Fin (2 * n))) :
    parity n * pg n W * parity n = ((-1 : ℂ) ^ W.length) • pg n W := by
  rw [Matrix.mul_assoc, pg_mul_par, Matrix.mul_smul, ← Matrix.mul_assoc, par_sq, Matrix.one_mul]

lemma par_conj_Gam (m : ℕ) (C : Lab m) :
    parityOp m * Gam m C * parityOp m = ((-1 : ℂ) ^ C.card) • Gam m C := by
  rw [Gam_eq, parityOp, Matrix.mul_smul, Matrix.smul_mul, par_conj_pg, length_LA, smul_smul,
    smul_smul, mul_comm]

lemma neg_one_pow_card (m : ℕ) (A : Lab m) (q : ℕ) :
    (-1 : ℂ) ^ (A.card * q) = (-1 : ℂ) ^ (par A * q) := by
  rw [pow_mul, pow_mul, neg_one_pow_eq_pow_mod_two (R := ℂ) (n := A.card)]
  rfl

lemma app_add (m : ℕ) (L1 L2 : SOp m) (X : MOp m) : app (L1 + L2) X = app L1 X + app L2 X := by
  ext i j; simp [app, applySuper, add_mul, Finset.sum_add_distrib]

lemma app_sub (m : ℕ) (L1 L2 : SOp m) (X : MOp m) : app (L1 - L2) X = app L1 X - app L2 X := by
  ext i j; simp [app, applySuper, sub_mul, Finset.sum_sub_distrib]

lemma app_smul (m : ℕ) (c : ℂ) (L : SOp m) (X : MOp m) : app (c • L) X = c • app L X := by
  ext i j; simp [app, applySuper, Finset.mul_sum, mul_assoc]

lemma app_sum (m : ℕ) {ι : Type*} (s : Finset ι) (L : ι → SOp m) (X : MOp m) :
    app (∑ i ∈ s, L i) X = ∑ i ∈ s, app (L i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [app, applySuper]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, app_add, ih]

lemma app_lr (m : ℕ) (a b X : MOp m) : app (lr a b) X = a * X * b := by
  ext i j
  simp only [app, lr, applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring

lemma app_smul_right (m : ℕ) (L : SOp m) (c : ℂ) (X : MOp m) : app L (c • X) = c • app L X := by
  ext i j; simp [app, applySuper, Finset.mul_sum, mul_left_comm]

lemma app_zero_left (m : ℕ) (X : MOp m) : app (0 : SOp m) X = 0 := by
  ext i j; simp [app, applySuper]

lemma maj_anti_sq (m : ℕ) (a b : Fin (2 * m)) (hab : a ≠ b) :
    (Complex.I • (majorana m a * majorana m b)) * (Complex.I • (majorana m a * majorana m b)) = 1 := by
  have h : majorana m a * majorana m b * (majorana m a * majorana m b) = -1 := by
    calc majorana m a * majorana m b * (majorana m a * majorana m b)
        = majorana m a * (majorana m b * majorana m a) * majorana m b := by
          simp only [Matrix.mul_assoc]
      _ = majorana m a * (-(majorana m a * majorana m b)) * majorana m b := by
          rw [maj_anti m b a (Ne.symm hab)]
      _ = -(majorana m a * majorana m a * (majorana m b * majorana m b)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [maj_sq, maj_sq, Matrix.one_mul]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, h, smul_neg, neg_one_smul,
    neg_neg]


/-! ### Extension by one idle mode -/

/-- The inclusion of Majorana labels `[2m] ⊆ [2m+2]`. -/
def emb (m : ℕ) (p : Fin (2 * m)) : Fin (2 * (m + 1)) := ⟨p.val, by omega⟩

lemma pg_ps (n : ℕ) (W : List (Fin (2 * n))) :
    pg n W = pauliString (fun k => (W.map (fun p => sig n p k)).prod) := by
  induction W with
  | nil => simp only [pg, List.map_nil, List.prod_nil]; exact ps_one.symm
  | cons a W ih =>
    rw [pg_cons, ih, maj_eq, ps_mul]
    simp only [List.map_cons, List.prod_cons]

lemma sig_emb (m : ℕ) (p : Fin (2 * m)) (k : Fin (m + 1)) :
    sig (m + 1) (emb m p) k = if h : k.val < m then sig m p ⟨k.val, h⟩ else 1 := by
  have hp := p.isLt
  by_cases hk : k.val < m
  · rw [dif_pos hk]
    simp only [sig, emb]
    rfl
  · rw [dif_neg hk]
    have h1 : ¬ (k.val < (emb m p).val / 2) := by simp only [emb]; omega
    have h2 : ¬ (k.val = (emb m p).val / 2) := by simp only [emb]; omega
    simp only [sig, if_neg h1, if_neg h2]

lemma trace_ps (n : ℕ) (σ : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliString σ).trace = ∏ k, (σ k).trace := by
  simp only [Matrix.trace, Matrix.diag, pauliString]
  exact (Fintype.prod_sum (fun k b => σ k b b)).symm

lemma site_emb (m : ℕ) (W : List (Fin (2 * m))) (k : Fin m) :
    ((W.map (emb m)).map (fun p => sig (m + 1) p (Fin.castSucc k))).prod =
      (W.map (fun p => sig m p k)).prod := by
  rw [List.map_map]
  congr 1

lemma site_emb_last (m : ℕ) (W : List (Fin (2 * m))) :
    ((W.map (emb m)).map (fun p => sig (m + 1) p (Fin.last m))).prod = 1 := by
  rw [List.map_map]
  have : ∀ p ∈ W, ((fun q => sig (m + 1) q (Fin.last m)) ∘ emb m) p = 1 := by
    intro p _
    simp only [Function.comp_apply, sig_emb, Fin.val_last, lt_irrefl, dif_neg, not_false_eq_true]
  rw [List.map_congr_left this]
  simp

lemma trace_pg_emb (m : ℕ) (W : List (Fin (2 * m))) :
    (pg (m + 1) (W.map (emb m))).trace = 2 * (pg m W).trace := by
  rw [pg_ps, pg_ps, trace_ps, trace_ps, Fin.prod_univ_castSucc]
  simp only [site_emb, site_emb_last, Matrix.trace_one, Fintype.card_fin]
  push_cast
  ring

lemma sig_eta (m : ℕ) (k : Fin (m + 1)) :
    sig (m + 1) (etaLab m) k = if k.val < m then pauliZ else pauliX := by
  have hk := k.isLt
  by_cases h : k.val < m
  · rw [if_pos h]
    have : k.val < (etaLab m).val / 2 := by simp only [etaLab]; omega
    simp only [sig, if_pos this]
  · rw [if_neg h]
    have h1 : ¬ k.val < (etaLab m).val / 2 := by simp only [etaLab]; omega
    have h2 : k.val = (etaLab m).val / 2 := by simp only [etaLab]; omega
    have h3 : (etaLab m).val % 2 = 0 := by simp only [etaLab]; omega
    simp only [sig, if_neg h1, if_pos h2, if_pos h3]

lemma trace_pg_emb_eta (m : ℕ) (W : List (Fin (2 * m))) :
    (pg (m + 1) (W.map (emb m)) * majorana (m + 1) (etaLab m)).trace = 0 := by
  rw [pg_ps, maj_eq, ps_mul, trace_ps]
  apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last m))
  rw [site_emb_last, sig_eta, if_neg (by simp), Matrix.one_mul]
  simp [Matrix.trace, pauliX, Fin.sum_univ_two]

lemma eta_notin (m : ℕ) (W : List (Fin (2 * m))) : etaLab m ∉ W.map (emb m) := by
  intro h
  obtain ⟨p, _, hp⟩ := List.mem_map.mp h
  have := congrArg Fin.val hp
  simp only [emb, etaLab] at this
  omega

lemma LA_emb (m : ℕ) (A : Lab m) : LA (m + 1) (embedLab m 1 A) = (LA m A).map (emb m) := by
  have hs1 : (LA (m + 1) (embedLab m 1 A)).Pairwise (· < ·) :=
    ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))).filter _
  have hs2 : ((LA m A).map (emb m)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    have h0 : (LA m A).Pairwise (· < ·) :=
      ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))).filter _
    refine h0.imp ?_
    intro a b hab
    simp only [emb, Fin.mk_lt_mk]
    exact hab
  refine hs1.eq_of_mem_iff hs2 ?_
  intro x
  rw [mem_LA, List.mem_map]
  simp only [embedLab, Finset.mem_map, Function.Embedding.coeFn_mk, mem_LA]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

lemma card_embedLab (m : ℕ) (A : Lab m) : (embedLab m 1 A).card = A.card := by
  simp [embedLab]

lemma Gam_emb (m : ℕ) (A : Lab m) :
    Gam (m + 1) (embedLab m 1 A) =
      (Complex.I ^ (A.card * (A.card - 1) / 2)) • pg (m + 1) ((LA m A).map (emb m)) := by
  rw [Gam_eq, LA_emb, card_embedLab]


lemma gam_eq_maj (m : ℕ) (a : Fin (2 * m)) : gam m a = majorana m a := rfl

/-- Embedded monomial. -/
noncomputable abbrev Ge (m : ℕ) (A : Lab m) : MOp (m + 1) := Gam (m + 1) (embedLab m 1 A)

/-- The marker Majorana. -/
noncomputable abbrev eta (m : ℕ) : MOp (m + 1) := majorana (m + 1) (etaLab m)

lemma smul4 {n : Type*} [Fintype n] [DecidableEq n] (a b c d : ℂ) (P Q R S : Matrix n n ℂ) :
    (a • P) * (b • Q) * (c • R) * (d • S) = (a * b * c * d) • (P * Q * R * S) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

lemma quad_emb (m : ℕ) (C A D B : Lab m) :
    (Ge m C * Ge m A * Ge m D * Ge m B).trace =
      2 * (Gam m C * Gam m A * Gam m D * Gam m B).trace := by
  simp only [Ge, Gam_emb, Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, smul4,
    Matrix.trace_smul, smul_eq_mul]
  rw [← pg_append, ← pg_append, ← pg_append, ← pg_append, ← pg_append, ← pg_append,
    ← List.map_append, ← List.map_append, ← List.map_append, trace_pg_emb]
  ring

lemma quad_emb_eta (m : ℕ) (X1 X2 X3 X4 : Lab m) :
    (Ge m X1 * Ge m X2 * Ge m X3 * Ge m X4 * eta m).trace = 0 := by
  simp only [Ge, Gam_emb]
  rw [smul4, Matrix.smul_mul, Matrix.trace_smul, ← pg_append, ← pg_append, ← pg_append,
    ← List.map_append, ← List.map_append, ← List.map_append, trace_pg_emb_eta, smul_zero]

lemma Ge_eta (m : ℕ) (X : Lab m) : Ge m X * eta m = ((-1 : ℂ) ^ X.card) • (eta m * Ge m X) := by
  simp only [Ge, Gam_emb, Matrix.smul_mul, Matrix.mul_smul]
  rw [pg_mul_gam_notin (m + 1) (etaLab m) _ (eta_notin m _), List.length_map, length_LA,
    smul_smul, smul_smul, mul_comm]

lemma eta_Ge (m : ℕ) (X : Lab m) : eta m * Ge m X = ((-1 : ℂ) ^ X.card) • (Ge m X * eta m) := by
  rw [Ge_eta, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

lemma eta_sq (m : ℕ) : eta m * eta m = 1 := maj_sq (m + 1) (etaLab m)

lemma par_lt (m : ℕ) (A : Lab m) : par A = 0 ∨ par A = 1 := Nat.mod_two_eq_zero_or_one _

lemma neg_one_pow_card_par (m : ℕ) (A : Lab m) : (-1 : ℂ) ^ A.card = (-1 : ℂ) ^ par A := by
  have := neg_one_pow_card m A 1
  simpa using this

lemma trJ (m : ℕ) (C A D B : Lab m) :
    (Jeta C * (Ge m A * Jeta D * Ge m B)).trace =
      if par C = par D then 2 * (-1 : ℂ) ^ (par D * A.card) *
        (Gam m C * Gam m A * Gam m D * Gam m B).trace else 0 := by
  have hJ : ∀ X : Lab m, Jeta X = if par X = 0 then Ge m X else Complex.I • (Ge m X * eta m) := by
    intro X; rfl
  rw [hJ C, hJ D]
  rcases par_lt m C with hC | hC <;> rcases par_lt m D with hD | hD
  · rw [if_pos hC, if_pos hD, if_pos (hC.trans hD.symm), hD, zero_mul, pow_zero, mul_one,
      ← quad_emb]
    simp only [Matrix.mul_assoc]
  · rw [if_pos hC, if_neg (by omega), if_neg (by omega)]
    rw [show Ge m C * (Ge m A * (Complex.I • (Ge m D * eta m)) * Ge m B) =
      Complex.I • ((Ge m C * Ge m A * Ge m D * eta m) * Ge m B) by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc],
      Matrix.trace_smul, Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
    rw [quad_emb_eta, smul_zero]
  · rw [if_neg (by omega), if_pos hD, if_neg (by omega)]
    rw [show (Complex.I • (Ge m C * eta m)) * (Ge m A * Ge m D * Ge m B) =
      Complex.I • ((Ge m C * eta m) * (Ge m A * Ge m D * Ge m B)) by
        simp only [Matrix.smul_mul],
      Matrix.trace_smul, Matrix.trace_mul_comm]
    simp only [← Matrix.mul_assoc]
    rw [quad_emb_eta, smul_zero]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (hC.trans hD.symm), hD, one_mul]
    have hsD : (-1 : ℂ) ^ D.card = -1 := by rw [neg_one_pow_card_par, hD, pow_one]
    have e1 : (Complex.I • (Ge m C * eta m)) * (Ge m A * (Complex.I • (Ge m D * eta m)) * Ge m B) =
        (Complex.I * Complex.I) • (Ge m C * ((eta m * Ge m A) * (Ge m D * (eta m * Ge m B)))) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have e2 : (eta m * Ge m A) * (Ge m D * (eta m * Ge m B)) =
        ((-1 : ℂ) ^ A.card * (-1 : ℂ) ^ D.card) • (Ge m A * (Ge m D * Ge m B)) := by
      rw [eta_Ge, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (eta m) (Ge m D),
        eta_Ge, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (eta m) (eta m), eta_sq,
        Matrix.one_mul, Matrix.mul_smul, smul_smul]
    rw [e1, e2, Matrix.mul_smul, smul_smul, Matrix.trace_smul, hsD, Complex.I_mul_I]
    rw [show Ge m C * (Ge m A * (Ge m D * Ge m B)) = Ge m C * Ge m A * Ge m D * Ge m B by
      simp only [Matrix.mul_assoc], quad_emb, smul_eq_mul]
    ring


/-! ### Parity covariance kills mixed-parity coefficients -/

lemma par_offdiag (m : ℕ) (x y : Fock m) (h : x ≠ y) : parityOp m x y = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
    by_contra hc; push Not at hc; exact h (funext hc)
  simp only [parityOp, parity, pauliString]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  revert hk
  generalize x k = a
  generalize y k = b
  intro hab
  fin_cases a <;> fin_cases b <;> simp_all [pauliZ]

lemma par_conj_apply (m : ℕ) (M : MOp m) (i j : Fock m) :
    (parityOp m * M * parityOp m) i j = parityOp m i i * M i j * parityOp m j j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro r _ hr; rw [par_offdiag m i r (Ne.symm hr), zero_mul]
    · simp
  · intro s _ hs; rw [par_offdiag m s j hs, mul_zero]
  · simp

lemma sgn_sq (m : ℕ) (x : Fock m) : parityOp m x x * parityOp m x x = 1 := by
  have h := congrFun (congrFun (par_sq m) x) x
  rw [Matrix.mul_apply, Finset.sum_eq_single x] at h
  · simpa [parityOp] using h
  · intro z _ hz; rw [show parity m x z = 0 from par_offdiag m x z (Ne.symm hz), zero_mul]
  · simp

lemma Gam_entry_sign (m : ℕ) (A : Lab m) (i r : Fock m) (h : Gam m A i r ≠ 0) :
    parityOp m i i * parityOp m r r = (-1 : ℂ) ^ A.card := by
  have h1 := congrFun (congrFun (par_conj_Gam m A) i) r
  rw [par_conj_apply, Matrix.smul_apply, smul_eq_mul] at h1
  have : (parityOp m i i * parityOp m r r - (-1 : ℂ) ^ A.card) * Gam m A i r = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp this with h2 | h2
  · linear_combination h2
  · exact absurd h2 h

lemma cov_entry (m : ℕ) (L : SOp m) (hL : IsParityCov L) (i j r s : Fock m) :
    parityOp m r r * parityOp m s s * L (i, j) (r, s) =
      parityOp m i i * parityOp m j j * L (i, j) (r, s) := by
  have h := congrFun (congrFun (hL (Matrix.single r s 1)) i) j
  have e1 : ∀ X : MOp m, app L X i j = ∑ r', ∑ s', L (i, j) (r', s') * X r' s' := fun X => rfl
  have hX : parityOp m * Matrix.single r s 1 * parityOp m =
      (parityOp m r r * parityOp m s s) • Matrix.single r s (1 : ℂ) := by
    ext a b
    rw [par_conj_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases h : r = a ∧ s = b
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp [h]
  rw [hX, par_conj_apply, e1, e1] at h
  have e2 : ∀ c : ℂ, ∑ r', ∑ s', L (i, j) (r', s') * (c • Matrix.single r s (1 : ℂ)) r' s' =
      c * L (i, j) (r, s) := by
    intro c
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp [Matrix.single_apply]; ring
      · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro c' _; simp [Matrix.single_apply, Ne.symm hb]
    · simp
  have e3 := e2 1
  simp only [one_smul] at e3
  rw [e2, e3] at h
  linear_combination h

lemma chi_par_zero (m : ℕ) (L : SOp m) (hL : IsParityCov L) (A B : Lab m) (hAB : par A ≠ par B) :
    chi L A B = 0 := by
  unfold chi frobeniusInner
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ _
  apply Finset.sum_eq_zero
  rintro ⟨r, s⟩ _
  simp only [lr, leftRight]
  by_contra hne
  have h1 : Gam m A i r ≠ 0 := by
    intro h0; apply hne; simp [h0]
  have h2 : Gam m B s j ≠ 0 := by
    intro h0; apply hne; simp [h0]
  have h3 : L (i, j) (r, s) ≠ 0 := by
    intro h0; apply hne; simp [h0]
  have sA := Gam_entry_sign m A i r h1
  have sB := Gam_entry_sign m B s j h2
  have hc := cov_entry m L hL i j r s
  have hc' : parityOp m r r * parityOp m s s = parityOp m i i * parityOp m j j := by
    have : (parityOp m r r * parityOp m s s - parityOp m i i * parityOp m j j) * L (i, j) (r, s) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h h3
  have hsign : (-1 : ℂ) ^ A.card * (-1 : ℂ) ^ B.card = -1 := by
    rw [neg_one_pow_card_par, neg_one_pow_card_par]
    rcases par_lt m A with ha | ha <;> rcases par_lt m B with hb | hb <;>
      simp_all
  have key : (parityOp m i i * parityOp m r r) * (parityOp m s s * parityOp m j j) = 1 := by
    calc (parityOp m i i * parityOp m r r) * (parityOp m s s * parityOp m j j)
        = (parityOp m i i * parityOp m j j) * (parityOp m r r * parityOp m s s) := by ring
      _ = (parityOp m i i * parityOp m j j) * (parityOp m i i * parityOp m j j) := by rw [hc']
      _ = (parityOp m i i * parityOp m i i) * (parityOp m j j * parityOp m j j) := by ring
      _ = 1 := by rw [sgn_sq, sgn_sq, one_mul]
  rw [sA, sB, hsign] at key
  norm_num at key


lemma app_ext (m : ℕ) (L : SOp m) (Z : MOp (m + 1)) :
    app (FermiLindbladLearn.ext 1 L) Z = ∑ A : Lab m, ∑ B : Lab m, chi L A B • (Ge m A * Z * Ge m B) := by
  unfold FermiLindbladLearn.ext
  simp only [app_sum, app_smul, app_lr]

lemma trace_pg_odd (n : ℕ) (W : List (Fin (2 * n))) (h : Odd W.length) : (pg n W).trace = 0 := by
  apply trace_zero_of_anti n _ (parity n) (par_sq n)
  rw [pg_mul_par, h.neg_one_pow, neg_one_smul]

lemma quad_trace_odd (m : ℕ) (C A D B : Lab m) (hCD : par C ≠ par D) (hAB : par A = par B) :
    (Gam m C * Gam m A * Gam m D * Gam m B).trace = 0 := by
  rw [Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, smul4, Matrix.trace_smul, ← pg_append,
    ← pg_append, ← pg_append, trace_pg_odd, smul_zero]
  simp only [List.length_append, length_LA]
  unfold par at hCD hAB
  rw [Nat.odd_iff]
  omega

lemma sign_par (m : ℕ) (k : ℕ) (A : Lab m) : (-1 : ℂ) ^ (k * A.card) = (-1 : ℂ) ^ (k * par A) := by
  rw [mul_comm, pow_mul, neg_one_pow_card_par, ← pow_mul, mul_comm]


lemma eq28 {m : ℕ} (hm : 1 ≤ m) (L : SOp m) (hL : IsParityCov L) (C D : Lab m) :
    Lam L C D = ((2 : ℂ) ^ m)⁻¹ *
        ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
          (-1 : ℂ) ^ (par D * par B) * chi L A B *
            (Gam m C * Gam m A * Gam m D * Gam m B).trace ∧
    (par C ≠ par D → Lam L C D = 0 ∧
      ((2 : ℂ) ^ m)⁻¹ * ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
          (-1 : ℂ) ^ (par D * par B) * chi L A B *
            (Gam m C * Gam m A * Gam m D * Gam m B).trace = 0) := by
  have hLam : Lam L C D = ((2 : ℂ) ^ (m + 1))⁻¹ * ∑ A : Lab m, ∑ B : Lab m, chi L A B *
      (if par C = par D then 2 * (-1 : ℂ) ^ (par D * A.card) *
        (Gam m C * Gam m A * Gam m D * Gam m B).trace else 0) := by
    unfold Lam
    rw [app_ext, Finset.mul_sum, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trJ, smul_eq_mul]
  have hR0 : par C ≠ par D → ((2 : ℂ) ^ m)⁻¹ *
      ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
        (-1 : ℂ) ^ (par D * par B) * chi L A B *
          (Gam m C * Gam m A * Gam m D * Gam m B).trace = 0 := by
    intro hCD
    rw [Finset.sum_eq_zero, mul_zero]
    intro A _
    apply Finset.sum_eq_zero
    intro B hB
    rw [Finset.mem_filter] at hB
    rw [quad_trace_odd m C A D B hCD hB.2, mul_zero]
  have hL0 : par C ≠ par D → Lam L C D = 0 := by
    intro hCD
    rw [hLam]
    simp [hCD]
  by_cases hCD : par C = par D
  · refine ⟨?_, fun h => absurd hCD h⟩
    rw [hLam]
    simp only [hCD, if_true]
    have h2 : ((2 : ℂ) ^ (m + 1))⁻¹ * 2 = ((2 : ℂ) ^ m)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hAB : par A = par B
    · rw [if_pos hAB, sign_par, hAB, ← h2]
      ring
    · rw [if_neg hAB, chi_par_zero m L hL A B hAB]
      ring
  · exact ⟨by rw [hL0 hCD, hR0 hCD], fun _ => ⟨hL0 hCD, hR0 hCD⟩⟩

lemma trace_par_pg_odd (n : ℕ) (W : List (Fin (2 * n))) (h : Odd W.length) :
    (parity n * pg n W).trace = 0 := by
  apply trace_zero_of_anti n _ (parity n) (par_sq n)
  rw [Matrix.mul_assoc, pg_mul_par, h.neg_one_pow, neg_one_smul, Matrix.mul_neg,
    ← Matrix.mul_assoc, par_sq, Matrix.one_mul]

lemma twisted_sum (m : ℕ) (s : ℕ) (Y : MOp m) :
    ∑ D : Lab m, (-1 : ℂ) ^ (par D * s) • (Gam m D * Y * Gam m D) =
      if Even s then ((2 : ℂ) ^ m * Y.trace) • (1 : MOp m)
      else ((2 : ℂ) ^ m * (parity m * Y).trace) • parity m := by
  split_ifs with hs
  · rw [← sum_conj]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [mul_comm, pow_mul, hs.neg_one_pow, one_pow, one_smul]
  · have hs' : Odd s := Nat.not_even_iff_odd.mp hs
    have e : ∀ D : Lab m, (-1 : ℂ) ^ (par D * s) • (Gam m D * Y * Gam m D) =
        parity m * (Gam m D * (parity m * Y) * Gam m D) := by
      intro D
      rw [mul_comm, pow_mul, hs'.neg_one_pow, ← neg_one_pow_card_par, ← Matrix.smul_mul,
        ← Matrix.smul_mul, ← par_conj_Gam, parityOp]
      simp only [Matrix.mul_assoc]
    simp only [e]
    rw [← Matrix.mul_sum, sum_conj, Matrix.mul_smul, Matrix.mul_one]

lemma tr_GG (m : ℕ) (B' B : Lab m) :
    (Gam m B' * Gam m B).trace = if B' = B then (2 : ℂ) ^ m else 0 := by
  split_ifs with h
  · subst h; rw [Gam_sq, Matrix.trace_one, card_fock]; push_cast; ring
  · exact Gam_trace_ne m B' B h


lemma S_eval (m : ℕ) (A B A' B' : Lab m) :
    ∑ C : Lab m, ∑ D : Lab m, (-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B') *
      (Gam m C * Gam m A' * Gam m D * Gam m B').trace *
        (Gam m C * Gam m B * Gam m D * Gam m A).trace =
      ((2 : ℂ) ^ m) ^ 4 * (if A' = A ∧ B' = B then 1 else 0) := by
  rw [Finset.sum_comm]
  have e1 : ∀ D : Lab m, ∑ C : Lab m, (-1 : ℂ) ^ (par D * par B) * (-1 : ℂ) ^ (par D * par B') *
      (Gam m C * Gam m A' * Gam m D * Gam m B').trace *
        (Gam m C * Gam m B * Gam m D * Gam m A).trace =
      (-1 : ℂ) ^ (par D * (par B + par B')) * ((2 : ℂ) ^ m *
        (Gam m A * Gam m A' * (Gam m D * (Gam m B' * Gam m B) * Gam m D)).trace) := by
    intro D
    have h := sum_trace_trace m (Gam m A' * Gam m D * Gam m B') (Gam m B * Gam m D * Gam m A)
    have ea : ∀ C : Lab m, Gam m C * (Gam m A' * Gam m D * Gam m B') =
        Gam m C * Gam m A' * Gam m D * Gam m B' := by intro C; simp only [Matrix.mul_assoc]
    have eb : ∀ C : Lab m, Gam m C * (Gam m B * Gam m D * Gam m A) =
        Gam m C * Gam m B * Gam m D * Gam m A := by intro C; simp only [Matrix.mul_assoc]
    simp only [ea, eb] at h
    have cyc : (Gam m A' * Gam m D * Gam m B' * (Gam m B * Gam m D * Gam m A)).trace =
        (Gam m A * Gam m A' * (Gam m D * (Gam m B' * Gam m B) * Gam m D)).trace := by
      rw [show Gam m A' * Gam m D * Gam m B' * (Gam m B * Gam m D * Gam m A) =
        (Gam m A' * (Gam m D * (Gam m B' * Gam m B) * Gam m D)) * Gam m A by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [← cyc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [mul_add, pow_add]
    ring
  simp only [e1]
  have e2 : ∑ D : Lab m, (-1 : ℂ) ^ (par D * (par B + par B')) * ((2 : ℂ) ^ m *
      (Gam m A * Gam m A' * (Gam m D * (Gam m B' * Gam m B) * Gam m D)).trace) =
      (2 : ℂ) ^ m * (Gam m A * Gam m A' * ∑ D : Lab m, (-1 : ℂ) ^ (par D * (par B + par B')) •
        (Gam m D * (Gam m B' * Gam m B) * Gam m D)).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [e2, twisted_sum]
  split_ifs with hs h1 h1
  · obtain ⟨rfl, rfl⟩ := h1
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, tr_GG, if_pos rfl,
      tr_GG, if_pos rfl]
    ring
  · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, tr_GG, tr_GG]
    by_cases hA : A = A'
    · have hB : B' ≠ B := fun hB => h1 ⟨hA.symm, hB⟩
      rw [if_neg hB]; ring
    · rw [if_neg hA]; ring
  · exfalso
    obtain ⟨rfl, rfl⟩ := h1
    apply hs
    rw [← two_mul]; exact even_two_mul _
  · have hodd : Odd (LA m B' ++ LA m B).length := by
      rw [List.length_append, length_LA, length_LA]
      have h2 := Nat.not_even_iff_odd.mp hs
      unfold par at h2
      rw [Nat.odd_iff] at h2 ⊢
      omega
    have htr : (parity m * (Gam m B' * Gam m B)).trace = 0 := by
      rw [Gam_eq m B', Gam_eq m B, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, ← pg_append,
        trace_par_pg_odd m _ hodd, smul_zero, smul_zero]
    rw [htr]
    simp

lemma rearr {α β : Type*} [Fintype α] [Fintype β] (s : β → Finset β) (f : α → α → β → β → ℂ) :
    ∑ C : α, ∑ D : α, ∑ A' : β, ∑ B' ∈ s A', f C D A' B' =
      ∑ A' : β, ∑ B' ∈ s A', ∑ C : α, ∑ D : α, f C D A' B' := by
  calc ∑ C : α, ∑ D : α, ∑ A' : β, ∑ B' ∈ s A', f C D A' B'
      = ∑ C : α, ∑ A' : β, ∑ D : α, ∑ B' ∈ s A', f C D A' B' :=
        Finset.sum_congr rfl fun C _ => Finset.sum_comm
    _ = ∑ C : α, ∑ A' : β, ∑ B' ∈ s A', ∑ D : α, f C D A' B' :=
        Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun A' _ => Finset.sum_comm
    _ = ∑ A' : β, ∑ C : α, ∑ B' ∈ s A', ∑ D : α, f C D A' B' := Finset.sum_comm
    _ = ∑ A' : β, ∑ B' ∈ s A', ∑ C : α, ∑ D : α, f C D A' B' :=
        Finset.sum_congr rfl fun A' _ => Finset.sum_comm

lemma pg_comm_disjoint (n : ℕ) (W V : List (Fin (2 * n))) (h : ∀ c ∈ V, c ∉ W) :
    pg n W * pg n V = ((-1 : ℂ) ^ (W.length * V.length)) • (pg n V * pg n W) := by
  induction V with
  | nil => simp [pg]
  | cons b V ih =>
    have hb : b ∉ W := h b (by simp)
    have hV : ∀ c ∈ V, c ∉ W := fun c hc => h c (by simp [hc])
    rw [pg_cons, ← Matrix.mul_assoc, pg_mul_gam_notin n b W hb, Matrix.smul_mul,
      Matrix.mul_assoc, ih hV, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pg_cons,
      List.length_cons]
    congr 1
    ring

lemma Gam_comm_disjoint (m : ℕ) (A C : Lab m) (h : Disjoint A C) :
    Gam m A * Gam m C = ((-1 : ℂ) ^ (A.card * C.card)) • (Gam m C * Gam m A) := by
  have hdis : ∀ c ∈ LA m C, c ∉ LA m A := by
    intro c hcC hcA
    rw [mem_LA] at hcC hcA
    exact Finset.disjoint_left.mp h hcA hcC
  rw [Gam_eq m A, Gam_eq m C, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pg_comm_disjoint m _ _ hdis, length_LA, length_LA, smul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul]
  congr 1
  ring

lemma par_pow_sq (m : ℕ) (a : ℕ) : parityOp m ^ a * parityOp m ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, show parityOp m ^ 2 = 1 by rw [sq, parityOp, par_sq],
    one_pow]

lemma par_pow_conj_Gam (m : ℕ) (a : ℕ) (C : Lab m) :
    parityOp m ^ a * Gam m C * parityOp m ^ a = ((-1 : ℂ) ^ (a * C.card)) • Gam m C := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : parityOp m ^ (a + 1) * Gam m C * parityOp m ^ (a + 1) =
        parityOp m ^ a * (parityOp m * Gam m C * parityOp m) * parityOp m ^ a := by
      rw [show parityOp m ^ (a + 1) * Gam m C * parityOp m ^ (a + 1) =
        (parityOp m ^ a * parityOp m) * Gam m C * (parityOp m * parityOp m ^ a) by
          rw [← pow_succ, ← pow_succ']]
      simp only [Matrix.mul_assoc]
    rw [h1, par_conj_Gam, Matrix.mul_smul, Matrix.smul_mul, ih, smul_smul, ← pow_add]
    congr 1
    ring

lemma Gam_mul_span (m : ℕ) (e e' : Finset (Fin m)) (hdisj : Disjoint e e') (A : Lab m)
    (hA : A ⊆ Mset e) (Z : MOp m) (hZ : InAlg e' Z) :
    Gam m A * Z = (parityOp m ^ A.card * Z * parityOp m ^ A.card) * Gam m A := by
  unfold InAlg at hZ
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro a ha hc
      have h1 := hA ha
      have h2 := (hC : C ⊆ Mset e') hc
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Finset.disjoint_left.mp hdisj h1 h2
    rw [Gam_comm_disjoint m A C hAC, par_pow_conj_Gam, Matrix.smul_mul]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, hx, hy, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  | smul c x _ hx =>
    rw [Matrix.mul_smul, hx, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

lemma par_pow_conj_hom (m : ℕ) (q a : ℕ) (Y : MOp m) (hY : HasParity q Y) :
    parityOp m ^ a * Y * parityOp m ^ a = ((-1 : ℂ) ^ (a * q)) • Y := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : parityOp m ^ (a + 1) * Y * parityOp m ^ (a + 1) =
        parityOp m ^ a * (parityOp m * Y * parityOp m) * parityOp m ^ a := by
      rw [show parityOp m ^ (a + 1) * Y * parityOp m ^ (a + 1) =
        (parityOp m ^ a * parityOp m) * Y * (parityOp m * parityOp m ^ a) by
          rw [← pow_succ, ← pow_succ']]
      simp only [Matrix.mul_assoc]
    rw [h1, hY, Matrix.mul_smul, Matrix.smul_mul, ih, smul_smul, ← pow_add]
    congr 1
    ring

lemma Gam_mul_hom (m : ℕ) (e e' : Finset (Fin m)) (hdisj : Disjoint e e') (A : Lab m)
    (hA : A ⊆ Mset e) (Y : MOp m) (q : ℕ) (hY : InAlg e' Y) (hYp : HasParity q Y) :
    Gam m A * Y = ((-1 : ℂ) ^ (A.card * q)) • (Y * Gam m A) := by
  rw [Gam_mul_span m e e' hdisj A hA Y hY, par_pow_conj_hom m q _ Y hYp, Matrix.smul_mul]

lemma hom_mul_Gam (m : ℕ) (e e' : Finset (Fin m)) (hdisj : Disjoint e e') (A : Lab m)
    (hA : A ⊆ Mset e) (Y : MOp m) (q : ℕ) (hY : InAlg e' Y) (hYp : HasParity q Y) :
    Y * Gam m A = ((-1 : ℂ) ^ (A.card * q)) • (Gam m A * Y) := by
  rw [Gam_mul_hom m e e' hdisj A hA Y q hY hYp, smul_smul, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul]

lemma app_termTwist (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (q : ℕ) (Z : MOp m) :
    app (termTwist e τ q) Z =
      (-Complex.I) • (termHam e τ * Z - Z * termHam e τ) +
        ∑ p : Fin 2, ∑ A ∈ Iep e p.val, ∑ B ∈ Iep e p.val,
          τ.K p A B • (((-1 : ℂ) ^ (p.val * q)) • (Gam m A * Z * Gam m B) -
            (1 / 2 : ℂ) • (Gam m B * Gam m A * Z + Z * (Gam m B * Gam m A))) := by
  unfold termTwist hamSuper
  simp only [app_add, app_smul, app_sub, app_sum, app_lr, Matrix.mul_one, Matrix.one_mul]

lemma LA_singleton (m : ℕ) (a : Fin (2 * m)) : LA m {a} = [a] := by
  have hlen : (LA m {a}).length = 1 := by rw [length_LA]; simp
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
  have : x ∈ LA m {a} := by rw [hx]; simp
  rw [mem_LA, Finset.mem_singleton] at this
  rw [hx, this]

lemma Gam_singleton (m : ℕ) (a : Fin (2 * m)) : Gam m {a} = majorana m a := by
  rw [Gam_eq, LA_singleton]
  simp [pg]

lemma Gam_empty (m : ℕ) : Gam m ∅ = 1 := by
  rw [Gam_eq]
  have : LA m ∅ = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_LA]; simp
  rw [this]; simp [pg]

lemma maj_InAlg (m : ℕ) (a : Fin (2 * m)) (e : Finset (Fin m)) (ha : modeOf a ∈ e) :
    InAlg e (majorana m a) := by
  rw [← Gam_singleton]
  apply Submodule.subset_span
  refine ⟨{a}, ?_, rfl⟩
  intro x hx
  rw [Finset.mem_singleton] at hx
  subst hx
  simp [Mset, ha]

lemma maj_par (m : ℕ) (a : Fin (2 * m)) : HasParity 1 (majorana m a) := by
  unfold HasParity
  rw [parityOp, Matrix.mul_assoc, par_anti, Matrix.mul_neg, ← Matrix.mul_assoc, par_sq,
    Matrix.one_mul, pow_one, neg_one_smul]

lemma maj_mul_Gam (m : ℕ) (b : Fin (2 * m)) (A : Lab m) (hb : b ∉ A) :
    majorana m b * Gam m A = ((-1 : ℂ) ^ A.card) • (Gam m A * majorana m b) := by
  have hpg : pg m (LA m A) * majorana m b =
      ((-1 : ℂ) ^ A.card) • (majorana m b * pg m (LA m A)) := by
    rw [pg_mul_gam_notin m b _ (by rw [mem_LA]; exact hb), length_LA]
  have h1 : ((-1 : ℂ) ^ A.card) * ((-1 : ℂ) ^ A.card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [Gam_eq, Matrix.mul_smul, Matrix.smul_mul, hpg, smul_smul, smul_smul]
  congr 1
  linear_combination (-(Complex.I ^ (A.card * (A.card - 1) / 2))) * h1

lemma Iep_sub (m : ℕ) (e : Finset (Fin m)) (p : ℕ) (A : Lab m) (hA : A ∈ Iep e p) :
    A ⊆ Mset e ∧ par A = p := by
  simp only [Iep, Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨hA.1, hA.2.2⟩

lemma not_mem_of_mode (m : ℕ) (e : Finset (Fin m)) (A : Lab m) (hA : A ⊆ Mset e)
    (c : Fin (2 * m)) (hc : modeOf c ∉ e) : c ∉ A := by
  intro h
  have := hA h
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact hc this

lemma graded_fact {m : ℕ} (e e' : Finset (Fin m)) (τ : TermData m)
    (hdisj : Disjoint e e') (X Y : MOp m) (q : ℕ)
    (hY : InAlg e' Y) (hYpar : HasParity q Y) :
    app (termSuper e τ) (X * Y) = app (termTwist e τ q) X * Y ∧
    app (termSuper e τ) (Y * X) = Y * app (termTwist e τ q) X := by
  have hIep : ∀ (p : Fin 2) (A : Lab m), A ∈ Iep e p.val → A ⊆ Mset e ∧ par A = p.val := by
    intro p A hA
    simp only [Iep, Finset.mem_filter, Finset.mem_powerset] at hA
    exact ⟨hA.1, hA.2.2⟩
  have hsign : ∀ (p : Fin 2) (A : Lab m), A ∈ Iep e p.val →
      (-1 : ℂ) ^ (A.card * q) = (-1 : ℂ) ^ (p.val * q) := by
    intro p A hA
    rw [neg_one_pow_card, (hIep p A hA).2]
  -- `Γ_A Y = ± Y Γ_A` and `Y Γ_A = ± Γ_A Y`
  have hGY : ∀ (p : Fin 2) (A : Lab m), A ∈ Iep e p.val →
      Gam m A * Y = ((-1 : ℂ) ^ (p.val * q)) • (Y * Gam m A) := by
    intro p A hA
    rw [Gam_mul_hom m e e' hdisj A (hIep p A hA).1 Y q hY hYpar, hsign p A hA]
  have hYG : ∀ (p : Fin 2) (A : Lab m), A ∈ Iep e p.val →
      Y * Gam m A = ((-1 : ℂ) ^ (p.val * q)) • (Gam m A * Y) := by
    intro p A hA
    rw [hom_mul_Gam m e e' hdisj A (hIep p A hA).1 Y q hY hYpar, hsign p A hA]
  have hsq : ∀ p : Fin 2, ((-1 : ℂ) ^ (p.val * q)) * ((-1 : ℂ) ^ (p.val * q)) = 1 := by
    intro p; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  -- even products commute with `Y`
  have hBAY : ∀ (p : Fin 2) (A B : Lab m), A ∈ Iep e p.val → B ∈ Iep e p.val →
      Y * (Gam m B * Gam m A) = Gam m B * (Gam m A * Y) := by
    intro p A B hA hB
    rw [← Matrix.mul_assoc, hYG p B hB, Matrix.smul_mul, Matrix.mul_assoc, hYG p A hA,
      Matrix.mul_smul, smul_smul, hsq, one_smul]
  -- the Hamiltonian commutes with `Y`
  have hHY : termHam e τ * Y = Y * termHam e τ := by
    unfold termHam
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hGY 0 A hA]
    simp
  have hts : termSuper e τ = termTwist e τ 0 := rfl
  constructor
  · rw [hts, app_termTwist, app_termTwist, Matrix.add_mul]
    congr 1
    · rw [Matrix.smul_mul, Matrix.sub_mul]
      congr 1
      rw [Matrix.mul_assoc X Y (termHam e τ), ← hHY]
      simp only [Matrix.mul_assoc]
    · simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun A hA =>
        Finset.sum_congr rfl fun B hB => ?_
      simp only [mul_zero, pow_zero, one_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul,
        Matrix.mul_assoc]
      rw [hYG p B hB, hBAY p A B hA hB, Matrix.mul_smul, Matrix.mul_smul]
  · rw [hts, app_termTwist, app_termTwist, Matrix.mul_add]
    congr 1
    · rw [Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc Y X, ← Matrix.mul_assoc _ Y X,
        hHY]
      simp only [Matrix.mul_assoc]
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun A hA =>
        Finset.sum_congr rfl fun B hB => ?_
      simp only [mul_zero, pow_zero, one_smul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Gam m A) Y, hGY p A hA, ← Matrix.mul_assoc (Gam m B),
        ← Matrix.mul_assoc (Gam m B * Gam m A) Y, Matrix.mul_assoc (Gam m B) (Gam m A) Y,
        ← hBAY p A B hA hB]
      simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-! ### The superoperator expansion -/

lemma card_fock_c (m : ℕ) : (Fintype.card (Fock m) : ℂ) = (2 : ℂ) ^ m := by
  rw [card_fock]; push_cast; ring

lemma chi_formula (m : ℕ) (L : SOp m) (A B : Lab m) :
    chi L A B = (∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m,
      star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y) / ((2 : ℂ) ^ m) ^ 2 := by
  unfold chi frobeniusInner
  rw [card_fock_c]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [lr, leftRight, star_mul]
  ring

lemma super_expand (m : ℕ) (L : SOp m) :
    L = ∑ A : Lab m, ∑ B : Lab m, chi L A B • lr (Gam m A) (Gam m B) := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  ext ⟨i, j⟩ ⟨r, s⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, lr, leftRight, chi_formula]
  have e1 : ∑ A : Lab m, ∑ B : Lab m, (∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m,
      star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y) / ((2 : ℂ) ^ m) ^ 2 *
        (Gam m A (i, j).1 (r, s).1 * Gam m B (r, s).2 (i, j).2) =
      ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, L x y / ((2 : ℂ) ^ m) ^ 2 *
        ((∑ A : Lab m, star (Gam m A x.1 y.1) * Gam m A i r) *
          (∑ B : Lab m, star (Gam m B y.2 x.2) * Gam m B s j)) := by
    simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    rw [rearr (fun _ : Fock m × Fock m => (Finset.univ : Finset (Fock m × Fock m)))]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    ring
  rw [e1]
  simp only [Gam_complete]
  rw [Finset.sum_eq_single (i, j)]
  · rw [Finset.sum_eq_single (r, s)]
    · simp only [and_self, if_true]
      field_simp
    · intro y _ hy
      have : ¬ (y.1 = r ∧ y.2 = s) := fun h => hy (Prod.ext h.1 h.2)
      by_cases h1 : y.1 = r
      · have h2 : ¬ y.2 = s := fun h2 => this ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    have : ¬ (x.1 = i ∧ x.2 = j) := fun h => hx (Prod.ext h.1 h.2)
    by_cases h1 : x.1 = i
    · have h2 : ¬ x.2 = j := fun h2 => this ⟨h1, h2⟩
      simp [h2]
    · simp [h1]
  · simp

lemma chi_expand (m : ℕ) (L : SOp m) (X : MOp m) :
    app L X = ∑ A : Lab m, ∑ B : Lab m, chi L A B • (Gam m A * X * Gam m B) := by
  conv_lhs => rw [super_expand m L]
  simp only [app_sum, app_smul, app_lr]


/-! ### Linearity of the coefficients -/

lemma chi_add (m : ℕ) (L1 L2 : SOp m) (A B : Lab m) :
    chi (L1 + L2) A B = chi L1 A B + chi L2 A B := by
  simp only [chi_formula, Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_div]

lemma chi_smul (m : ℕ) (c : ℂ) (L : SOp m) (A B : Lab m) : chi (c • L) A B = c * chi L A B := by
  rw [chi_formula, chi_formula, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

lemma chi_zero (m : ℕ) (A B : Lab m) : chi (0 : SOp m) A B = 0 := by
  rw [chi_formula]
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_div]

lemma chi_sum (m : ℕ) {ι : Type*} (s : Finset ι) (L : ι → SOp m) (A B : Lab m) :
    chi (∑ i ∈ s, L i) A B = ∑ i ∈ s, chi (L i) A B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, chi_add, ih]

lemma star_Gam (m : ℕ) (A : Lab m) (p q : Fock m) : star (Gam m A p q) = Gam m A q p := by
  have := congrFun (congrFun (Gam_herm m A) q) p
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma chi_lr (m : ℕ) (M N : MOp m) (A B : Lab m) :
    chi (lr M N) A B = (Gam m A * M).trace * (Gam m B * N).trace / ((2 : ℂ) ^ m) ^ 2 := by
  rw [chi_formula]
  congr 1
  simp only [lr, leftRight, star_Gam]
  have h1 : (Gam m A * M).trace = ∑ x1 : Fock m, ∑ y1 : Fock m, Gam m A y1 x1 * M x1 y1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
  have h2 : (Gam m B * N).trace = ∑ x2 : Fock m, ∑ y2 : Fock m, Gam m B x2 y2 * N y2 x2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [h1, h2, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
    Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
  ring

/-! ### Support of the coefficients of a local term -/

/-- Operators spanned by Majorana words on the modes of `e`. -/
def InW (m : ℕ) (e : Finset (Fin m)) (M : MOp m) : Prop :=
  M ∈ Submodule.span ℂ {M : MOp m | ∃ W : List (Fin (2 * m)), (∀ c ∈ W, modeOf c ∈ e) ∧ M = pg m W}

lemma tr_pg_odd_count (n : ℕ) (W : List (Fin (2 * n))) (c : Fin (2 * n)) (h : Odd (W.count c)) :
    (pg n W).trace = 0 := by
  rcases Nat.even_or_odd W.length with he | ho
  · exact trace_pg_zero n W c (Or.inl (he.add_odd h))
  · exact trace_pg_zero n W c (Or.inr ho)

lemma tr_Gam_InW (m : ℕ) (e : Finset (Fin m)) (A : Lab m) (c : Fin (2 * m)) (hc : c ∈ A)
    (hce : modeOf c ∉ e) (M : MOp m) (hM : InW m e M) : (Gam m A * M).trace = 0 := by
  unfold InW at hM
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, hW, rfl⟩ := hx
    rw [Gam_eq, Matrix.smul_mul, Matrix.trace_smul, ← pg_append]
    rw [tr_pg_odd_count m _ c, smul_zero]
    rw [List.count_append, List.count_eq_one_of_mem (LA_nodup m A) ((mem_LA m A c).mpr hc),
      List.count_eq_zero_of_not_mem (fun h => hce (hW c h))]
    exact odd_one
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

lemma InW_one (m : ℕ) (e : Finset (Fin m)) : InW m e 1 :=
  Submodule.subset_span ⟨[], by simp, by simp [pg]⟩

lemma letters_LA (m : ℕ) (e : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset e) :
    ∀ c ∈ LA m X, modeOf c ∈ e := by
  intro c hc
  rw [mem_LA] at hc
  have := hX hc
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

lemma InW_Gam (m : ℕ) (e : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset e) : InW m e (Gam m X) := by
  rw [Gam_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨LA m X, letters_LA m e X hX, rfl⟩)

lemma InW_GG (m : ℕ) (e : Finset (Fin m)) (X Y : Lab m) (hX : X ⊆ Mset e) (hY : Y ⊆ Mset e) :
    InW m e (Gam m Y * Gam m X) := by
  rw [Gam_eq m Y, Gam_eq m X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pg_append]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨LA m Y ++ LA m X, ?_, rfl⟩)
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact letters_LA m e Y hY c h
  · exact letters_LA m e X hX c h

lemma InW_termHam (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) : InW m e (termHam e τ) := by
  unfold termHam
  refine Submodule.sum_mem _ fun A hA => Submodule.smul_mem _ _ ?_
  exact InW_Gam m e A (Iep_sub m e 0 A hA).1

/-- Superoperators spanned by `M (·) N` with `M, N` words on `e`. -/
def LrSpan (m : ℕ) (e : Finset (Fin m)) (L : SOp m) : Prop :=
  L ∈ Submodule.span ℂ {L : SOp m | ∃ M N : MOp m, InW m e M ∧ InW m e N ∧ L = lr M N}

lemma chi_supp (m : ℕ) (e : Finset (Fin m)) (L : SOp m) (hL : LrSpan m e L) (A B : Lab m)
    (h : ¬ A ⊆ Mset e ∨ ¬ B ⊆ Mset e) : chi L A B = 0 := by
  unfold LrSpan at hL
  induction hL using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, N, hM, hN, rfl⟩ := hx
    rw [chi_lr]
    rcases h with h | h
    · obtain ⟨c, hc, hce⟩ := Finset.not_subset.mp h
      have hce' : modeOf c ∉ e := by simpa [Mset] using hce
      rw [tr_Gam_InW m e A c hc hce' M hM]; simp
    · obtain ⟨c, hc, hce⟩ := Finset.not_subset.mp h
      have hce' : modeOf c ∉ e := by simpa [Mset] using hce
      rw [tr_Gam_InW m e B c hc hce' N hN]; simp
  | zero => exact chi_zero m A B
  | add x y _ _ hx hy => rw [chi_add, hx, hy, add_zero]
  | smul a x _ hx => rw [chi_smul, hx, mul_zero]

lemma termTwist_LrSpan (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (q : ℕ) :
    LrSpan m e (termTwist e τ q) := by
  unfold LrSpan termTwist hamSuper
  have gen : ∀ M N : MOp m, InW m e M → InW m e N →
      lr M N ∈ Submodule.span ℂ {L : SOp m | ∃ M N : MOp m, InW m e M ∧ InW m e N ∧ L = lr M N} :=
    fun M N hM hN => Submodule.subset_span ⟨M, N, hM, hN, rfl⟩
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sub_mem _
    (gen _ _ (InW_termHam m e τ) (InW_one m e)) (gen _ _ (InW_one m e) (InW_termHam m e τ)))) ?_
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun A hA =>
    Submodule.sum_mem _ fun B hB => Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (gen _ _ ?_ ?_)) (Submodule.smul_mem _ _ (Submodule.add_mem _
        (gen _ _ ?_ (InW_one m e)) (gen _ _ (InW_one m e) ?_))))
  · exact InW_Gam m e A (Iep_sub m e _ A hA).1
  · exact InW_Gam m e B (Iep_sub m e _ B hB).1
  · exact InW_GG m e A B (Iep_sub m e _ A hA).1 (Iep_sub m e _ B hB).1
  · exact InW_GG m e A B (Iep_sub m e _ A hA).1 (Iep_sub m e _ B hB).1

lemma chi_term_supp (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (A B : Lab m)
    (h : chi (termSuper e τ) A B ≠ 0) : A ⊆ Mset e ∧ B ⊆ Mset e := by
  by_contra hc
  rw [not_and_or] at hc
  exact h (chi_supp m e _ (termTwist_LrSpan m e τ 0) A B hc)


/-! ### Parity covariance of local terms -/

lemma parOp_sq (m : ℕ) : parityOp m * parityOp m = 1 := par_sq m

lemma par_mul_Gam (m : ℕ) (A : Lab m) :
    parityOp m * Gam m A = ((-1 : ℂ) ^ A.card) • (Gam m A * parityOp m) := by
  calc parityOp m * Gam m A = parityOp m * Gam m A * parityOp m * parityOp m := by
        rw [Matrix.mul_assoc (parityOp m * Gam m A), parOp_sq, Matrix.mul_one]
    _ = ((-1 : ℂ) ^ A.card) • (Gam m A * parityOp m) := by
        rw [par_conj_Gam, Matrix.smul_mul]

lemma Gam_mul_par (m : ℕ) (A : Lab m) :
    Gam m A * parityOp m = ((-1 : ℂ) ^ A.card) • (parityOp m * Gam m A) := by
  rw [par_mul_Gam, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

lemma conj_sand (m : ℕ) (A B : Lab m) (Z : MOp m) :
    parityOp m * (Gam m A * Z * Gam m B) * parityOp m =
      ((-1 : ℂ) ^ A.card * (-1 : ℂ) ^ B.card) • (Gam m A * (parityOp m * Z * parityOp m) * Gam m B) := by
  rw [show parityOp m * (Gam m A * Z * Gam m B) * parityOp m =
    (parityOp m * Gam m A) * Z * (Gam m B * parityOp m) by simp only [Matrix.mul_assoc],
    par_mul_Gam m A, Gam_mul_par m B, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [Matrix.mul_assoc]

lemma conj_comm_left (m : ℕ) (M Z : MOp m) (hM : parityOp m * M = M * parityOp m) :
    parityOp m * (M * Z) * parityOp m = M * (parityOp m * Z * parityOp m) := by
  rw [← Matrix.mul_assoc, hM]; simp only [Matrix.mul_assoc]

lemma conj_comm_right (m : ℕ) (M Z : MOp m) (hM : parityOp m * M = M * parityOp m) :
    parityOp m * (Z * M) * parityOp m = (parityOp m * Z * parityOp m) * M := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hM]; simp only [Matrix.mul_assoc]

lemma sign_same (m : ℕ) (A B : Lab m) (h : par A = par B) :
    (-1 : ℂ) ^ A.card * (-1 : ℂ) ^ B.card = 1 := by
  rw [neg_one_pow_card_par, neg_one_pow_card_par, h, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow]

lemma par_comm_GG (m : ℕ) (A B : Lab m) (h : par A = par B) :
    parityOp m * (Gam m B * Gam m A) = (Gam m B * Gam m A) * parityOp m := by
  rw [← Matrix.mul_assoc, par_mul_Gam, Matrix.smul_mul, Matrix.mul_assoc, par_mul_Gam,
    Matrix.mul_smul, smul_smul, mul_comm, sign_same m A B h, one_smul, Matrix.mul_assoc]

lemma par_comm_H (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) :
    parityOp m * termHam e τ = termHam e τ * parityOp m := by
  unfold termHam
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hp := (Iep_sub m e 0 A hA).2
  rw [Matrix.mul_smul, Matrix.smul_mul, par_mul_Gam, neg_one_pow_card_par, hp, pow_zero,
    one_smul]

lemma cov_add (m : ℕ) (L1 L2 : SOp m) (h1 : IsParityCov L1) (h2 : IsParityCov L2) :
    IsParityCov (L1 + L2) := by
  intro X; rw [app_add, app_add, h1, h2, Matrix.mul_add, Matrix.add_mul]

lemma cov_sub (m : ℕ) (L1 L2 : SOp m) (h1 : IsParityCov L1) (h2 : IsParityCov L2) :
    IsParityCov (L1 - L2) := by
  intro X; rw [app_sub, app_sub, h1, h2, Matrix.mul_sub, Matrix.sub_mul]

lemma cov_smul (m : ℕ) (c : ℂ) (L : SOp m) (h : IsParityCov L) : IsParityCov (c • L) := by
  intro X; rw [app_smul, app_smul, h, Matrix.mul_smul, Matrix.smul_mul]

lemma cov_sum (m : ℕ) {ι : Type*} (s : Finset ι) (L : ι → SOp m) (h : ∀ i ∈ s, IsParityCov (L i)) :
    IsParityCov (∑ i ∈ s, L i) := by
  intro X
  rw [app_sum, app_sum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i hi => h i hi X

lemma cov_lr (m : ℕ) (M N : MOp m) (s t : ℂ) (hM : parityOp m * M = s • (M * parityOp m))
    (hN : N * parityOp m = t • (parityOp m * N)) (hst : s * t = 1) : IsParityCov (lr M N) := by
  intro X
  rw [app_lr, app_lr, show parityOp m * (M * X * N) * parityOp m =
    (parityOp m * M) * X * (N * parityOp m) by simp only [Matrix.mul_assoc], hM, hN,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hst, one_smul]
  simp only [Matrix.mul_assoc]

lemma termTwist_cov (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (q : ℕ) :
    IsParityCov (termTwist e τ q) := by
  have h1l : parityOp m * (1 : MOp m) = (1 : ℂ) • ((1 : MOp m) * parityOp m) := by simp
  have h1r : (1 : MOp m) * parityOp m = (1 : ℂ) • (parityOp m * (1 : MOp m)) := by simp
  have hHl : parityOp m * termHam e τ = (1 : ℂ) • (termHam e τ * parityOp m) := by
    rw [one_smul]; exact par_comm_H m e τ
  have hHr : termHam e τ * parityOp m = (1 : ℂ) • (parityOp m * termHam e τ) := by
    rw [one_smul]; exact (par_comm_H m e τ).symm
  unfold termTwist hamSuper
  refine cov_add m _ _ (cov_smul m _ _ (cov_sub m _ _ (cov_lr m _ _ 1 1 hHl h1r (by ring))
    (cov_lr m _ _ 1 1 h1l hHr (by ring)))) ?_
  refine cov_sum m _ _ fun p _ => cov_sum m _ _ fun A hA => cov_sum m _ _ fun B hB => ?_
  have hAB : par A = par B := (Iep_sub m e _ A hA).2.trans (Iep_sub m e _ B hB).2.symm
  have hGl : parityOp m * (Gam m B * Gam m A) = (1 : ℂ) • ((Gam m B * Gam m A) * parityOp m) := by
    rw [one_smul]; exact par_comm_GG m A B hAB
  have hGr : (Gam m B * Gam m A) * parityOp m = (1 : ℂ) • (parityOp m * (Gam m B * Gam m A)) := by
    rw [one_smul]; exact (par_comm_GG m A B hAB).symm
  refine cov_smul m _ _ (cov_sub m _ _ (cov_smul m _ _ ?_) (cov_smul m _ _ (cov_add m _ _
    (cov_lr m _ _ 1 1 hGl h1r (by ring)) (cov_lr m _ _ 1 1 h1l hGr (by ring)))))
  exact cov_lr m _ _ _ _ (par_mul_Gam m A) (Gam_mul_par m B) (sign_same m A B hAB)

lemma gen_cov (m : ℕ) (D : Decomp m) : IsParityCov (gen D) := by
  intro X
  unfold gen
  rw [app_sum, app_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact termTwist_cov m e (D e) 0 X

/-! ### The twist through the coefficients, and trace annihilation -/

lemma twist_chi (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (X : MOp m) (c : Fin (2 * m))
    (hc : modeOf c ∉ e) :
    app (termTwist e τ 1) X = ∑ A : Lab m, ∑ B : Lab m,
      chi (termSuper e τ) A B • (((-1 : ℂ) ^ B.card) • (Gam m A * X * Gam m B)) := by
  have hdisj : Disjoint e {modeOf c} := Finset.disjoint_singleton_right.mpr hc
  have g := (graded_fact e {modeOf c} τ hdisj X (majorana m c) 1
    (maj_InAlg m c _ (Finset.mem_singleton_self _)) (maj_par m c)).1
  have e2 : app (termSuper e τ) (X * majorana m c) =
      (∑ A : Lab m, ∑ B : Lab m, chi (termSuper e τ) A B •
        (((-1 : ℂ) ^ B.card) • (Gam m A * X * Gam m B))) * majorana m c := by
    rw [chi_expand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hχ : chi (termSuper e τ) A B = 0
    · rw [hχ, zero_smul, zero_smul, Matrix.zero_mul]
    · have hB := (chi_term_supp m e τ A B hχ).2
      have hcB := not_mem_of_mode m e B hB c hc
      rw [Matrix.smul_mul, Matrix.smul_mul]
      congr 1
      rw [show Gam m A * (X * majorana m c) * Gam m B =
        Gam m A * X * (majorana m c * Gam m B) by simp only [Matrix.mul_assoc],
        maj_mul_Gam m c B hcB, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
  rw [g] at e2
  calc app (termTwist e τ 1) X = app (termTwist e τ 1) X * majorana m c * majorana m c := by
        rw [Matrix.mul_assoc, maj_sq, Matrix.mul_one]
    _ = _ := by rw [e2, Matrix.mul_assoc, maj_sq, Matrix.mul_one]

lemma tr_term (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (X : MOp m) :
    (app (termSuper e τ) X).trace = 0 := by
  rw [termSuper, app_termTwist, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm (termHam e τ) X, sub_self, smul_zero, zero_add, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun A _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add,
    mul_zero, pow_zero, one_smul, Matrix.trace_mul_comm (Gam m A * X) (Gam m B),
    Matrix.trace_mul_comm X (Gam m B * Gam m A), ← Matrix.mul_assoc]
  simp only [smul_eq_mul]
  ring

lemma sum_chi_diag (m : ℕ) (L : SOp m) :
    ∑ A : Lab m, chi L A A = (app L 1).trace / (2 : ℂ) ^ m := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [chi_expand, Matrix.trace_sum, eq_div_iff hd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Matrix.trace_sum, Finset.sum_eq_single A]
  · rw [Matrix.trace_smul, Matrix.mul_one, tr_GG, if_pos rfl, smul_eq_mul]
  · intro B _ hB
    rw [Matrix.trace_smul, Matrix.mul_one, tr_GG, if_neg (Ne.symm hB), smul_zero]
  · simp


/-! ### Word bookkeeping -/

lemma count_LA (m : ℕ) (X : Lab m) (x : Fin (2 * m)) :
    (LA m X).count x = if x ∈ X then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem (LA_nodup m X) ((mem_LA m X x).mpr h)
  · exact List.count_eq_zero_of_not_mem (fun h' => h ((mem_LA m X x).mp h'))

lemma pg_single (m : ℕ) (a : Fin (2 * m)) : majorana m a = (1 : ℂ) • pg m [a] := by
  simp [pg]

lemma tr4_zero (m : ℕ) (W1 W2 W3 W4 : List (Fin (2 * m))) (c1 c2 c3 c4 : ℂ) (x : Fin (2 * m))
    (h : Odd (W1.count x + W2.count x + W3.count x + W4.count x)) :
    ((c1 • pg m W1) * (c2 • pg m W2) * (c3 • pg m W3) * (c4 • pg m W4)).trace = 0 := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, ← pg_append]
  rw [tr_pg_odd_count m _ x, smul_zero]
  simpa [List.count_append, add_assoc] using h

lemma tr5_zero (m : ℕ) (W1 W2 W3 W4 W5 : List (Fin (2 * m))) (c1 c2 c3 c4 c5 : ℂ)
    (x : Fin (2 * m))
    (h : Odd (W1.count x + W2.count x + W3.count x + W4.count x + W5.count x)) :
    ((c1 • pg m W1) * (c2 • pg m W2) * (c3 • pg m W3) * (c4 • pg m W4) * (c5 • pg m W5)).trace
      = 0 := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, ← pg_append]
  rw [tr_pg_odd_count m _ x, smul_zero]
  simpa [List.count_append, add_assoc] using h

lemma tr6_zero (m : ℕ) (W1 W2 W3 W4 W5 W6 : List (Fin (2 * m))) (c1 c2 c3 c4 c5 c6 : ℂ)
    (x : Fin (2 * m))
    (h : Odd (W1.count x + W2.count x + W3.count x + W4.count x + W5.count x + W6.count x)) :
    ((c1 • pg m W1) * (c2 • pg m W2) * (c3 • pg m W3) * (c4 • pg m W4) * (c5 • pg m W5) *
      (c6 • pg m W6)).trace = 0 := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, ← pg_append]
  rw [tr_pg_odd_count m _ x, smul_zero]
  simpa [List.count_append, add_assoc] using h


/-! ### Termwise trace identities -/

lemma hJint (m : ℕ) (a : Fin (2 * m)) (X : Lab m) :
    Jint a X = if par X = 0 then Gam m X else Complex.I • (Gam m X * majorana m a) := rfl

lemma maj_sq' (m : ℕ) (a : Fin (2 * m)) (M : MOp m) : majorana m a * (majorana m a * M) = M := by
  rw [← Matrix.mul_assoc, maj_sq, Matrix.one_mul]

/-- Shape lemmas for the products appearing in `tr[J_C Γ_A J_D Γ_B]`. -/
lemma shape01 (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) :
    Gam m C * (Gam m A * (Complex.I • (Gam m D * majorana m a)) * Gam m B) =
      Complex.I • (Gam m C * Gam m A * Gam m D * majorana m a * Gam m B) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

lemma shape10 (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) :
    (Complex.I • (Gam m C * majorana m a)) * (Gam m A * Gam m D * Gam m B) =
      Complex.I • (Gam m C * majorana m a * Gam m A * Gam m D * Gam m B) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

lemma shape11 (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) :
    (Complex.I • (Gam m C * majorana m a)) * (Gam m A * (Complex.I • (Gam m D * majorana m a)) *
      Gam m B) = (Complex.I * Complex.I) •
        (Gam m C * majorana m a * Gam m A * Gam m D * majorana m a * Gam m B) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_smul]

lemma T_II (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) (haA : a ∉ A) (haB : a ∉ B) (haC : a ∉ C)
    (haD : a ∉ D) (hAB : par A = par B) :
    (Jint a C * (Gam m A * Jint a D * Gam m B)).trace =
      (-1 : ℂ) ^ (par D * par B) * (Gam m C * Gam m A * Gam m D * Gam m B).trace := by
  rw [hJint, hJint]
  rcases par_lt m C with hC | hC <;> rcases par_lt m D with hD | hD
  · rw [if_pos hC, if_pos hD, hD, zero_mul, pow_zero, one_mul]
    simp only [Matrix.mul_assoc]
  · rw [if_pos hC, if_neg (by omega), shape01, Matrix.trace_smul,
      quad_trace_odd m C A D B (by omega) hAB, mul_zero]
    rw [Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, pg_single,
      tr5_zero m _ _ _ _ _ _ _ _ _ _ a, smul_zero]
    simp [count_LA, haA, haB, haC, haD]
  · rw [if_neg (by omega), if_pos hD, shape10, Matrix.trace_smul,
      quad_trace_odd m C A D B (by omega) hAB, mul_zero]
    rw [Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, pg_single,
      tr5_zero m _ _ _ _ _ _ _ _ _ _ a, smul_zero]
    simp [count_LA, haA, haB, haC, haD]
  · rw [if_neg (by omega), if_neg (by omega), shape11, hD, one_mul, Complex.I_mul_I]
    have e2 : Gam m C * majorana m a * Gam m A * Gam m D * majorana m a * Gam m B =
        ((-1 : ℂ) ^ A.card * (-1 : ℂ) ^ D.card) • (Gam m C * Gam m A * Gam m D * Gam m B) := by
      rw [show Gam m C * majorana m a * Gam m A * Gam m D * majorana m a * Gam m B =
        Gam m C * ((majorana m a * Gam m A) * (Gam m D * (majorana m a * Gam m B))) by
          simp only [Matrix.mul_assoc], maj_mul_Gam m a A haA, Matrix.smul_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (majorana m a) (Gam m D), maj_mul_Gam m a D haD, Matrix.smul_mul,
        Matrix.mul_assoc, maj_sq']
      simp only [Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [e2]
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_neg, neg_smul, one_smul]
    rw [neg_one_pow_card_par m D, hD, ← hAB, neg_one_pow_card_par m A]
    ring


lemma mode_mem_of_sub (m : ℕ) (S : Finset (Fin m)) (X : Lab m) (hX : X ⊆ Mset S) (x : Fin (2 * m))
    (hx : x ∈ X) : modeOf x ∈ S := by
  have := hX hx
  simpa [Mset] using this

lemma not_mem_of_disj (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (X : Lab m)
    (hX : X ⊆ Mset e) (x : Fin (2 * m)) (hx : modeOf x ∈ R) : x ∉ X := by
  intro h
  exact Finset.disjoint_left.mp hdisj (mode_mem_of_sub m e X hX x h) hx

lemma symm_witness (m : ℕ) (C D : Lab m) (h : C ≠ D) :
    ∃ x, (x ∈ C ∧ x ∉ D) ∨ (x ∉ C ∧ x ∈ D) := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ symmDiff C D := by
    by_contra hc; push Not at hc
    exact h (Finset.symmDiff_eq_empty.mp (Finset.eq_empty_of_forall_notMem hc))
  rw [Finset.mem_symmDiff] at hx
  rcases hx with h | h
  · exact ⟨x, Or.inl h⟩
  · exact ⟨x, Or.inr ⟨h.2, h.1⟩⟩

lemma count_single_ne (m : ℕ) (a x : Fin (2 * m)) (h : x ≠ a) : [a].count x = 0 :=
  List.count_eq_zero_of_not_mem (by simp [h])

lemma T_III_b (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (a : Fin (2 * m))
    (ha : modeOf a ∈ e) (C A D B : Lab m) (hA : A ⊆ Mset e) (hB : B ⊆ Mset e)
    (hC : C ⊆ Mset R) (hD : D ⊆ Mset R) (hCD : par C ≠ par D) :
    (Jint a C * (Gam m A * Jint a D * Gam m B)).trace = 0 := by
  have hne : C ≠ D := fun h => hCD (h ▸ rfl)
  obtain ⟨x, hx⟩ := symm_witness m C D hne
  have hxR : modeOf x ∈ R := by
    rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact mode_mem_of_sub m R C hC x h1
    · exact mode_mem_of_sub m R D hD x h2
  have hxA := not_mem_of_disj m e R hdisj A hA x hxR
  have hxB := not_mem_of_disj m e R hdisj B hB x hxR
  have hxa : x ≠ a := fun h => Finset.disjoint_left.mp hdisj (h ▸ ha) hxR
  have hodd : (if x ∈ C then 1 else 0) + (if x ∈ D then 1 else 0) = 1 := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rw [hJint, hJint]
  rcases par_lt m C with hC0 | hC0 <;> rcases par_lt m D with hD0 | hD0
  · exact absurd (hC0.trans hD0.symm) hCD
  · rw [if_pos hC0, if_neg (by omega), shape01, Matrix.trace_smul, Gam_eq m C, Gam_eq m A,
      Gam_eq m D, Gam_eq m B, pg_single, tr5_zero m _ _ _ _ _ _ _ _ _ _ x, smul_zero]
    simp only [count_LA, if_neg hxA, if_neg hxB, count_single_ne m a x hxa, add_zero]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, odd_one]
  · rw [if_neg (by omega), if_pos hD0, shape10, Matrix.trace_smul, Gam_eq m C, Gam_eq m A,
      Gam_eq m D, Gam_eq m B, pg_single, tr5_zero m _ _ _ _ _ _ _ _ _ _ x, smul_zero]
    simp only [count_LA, if_neg hxA, if_neg hxB, count_single_ne m a x hxa, add_zero]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, odd_one]
  · exact absurd (hC0.trans hD0.symm) hCD


lemma T_III_c (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (a : Fin (2 * m))
    (ha : modeOf a ∈ e) (C A D B : Lab m) (hA : A ⊆ Mset e) (hB : B ⊆ Mset e)
    (hC : C ⊆ Mset R) (hD : D ⊆ Mset R) (hC1 : par C = 1) (hD1 : par D = 1) (hne : C ≠ D) :
    (Jint a C * (Gam m A * Jint a D * Gam m B)).trace = 0 ∧
      (Gam m C * Gam m A * Gam m D * Gam m B).trace = 0 := by
  obtain ⟨x, hx⟩ := symm_witness m C D hne
  have hxR : modeOf x ∈ R := by
    rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact mode_mem_of_sub m R C hC x h1
    · exact mode_mem_of_sub m R D hD x h2
  have hxA := not_mem_of_disj m e R hdisj A hA x hxR
  have hxB := not_mem_of_disj m e R hdisj B hB x hxR
  have hxa : x ≠ a := fun h => Finset.disjoint_left.mp hdisj (h ▸ ha) hxR
  constructor
  · rw [hJint, hJint, if_neg (by omega), if_neg (by omega), shape11, Matrix.trace_smul,
      Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, pg_single,
      tr6_zero m _ _ _ _ _ _ _ _ _ _ _ _ x, smul_zero]
    simp only [count_LA, if_neg hxA, if_neg hxB, count_single_ne m a x hxa, add_zero]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, odd_one]
  · rw [Gam_eq m C, Gam_eq m A, Gam_eq m D, Gam_eq m B, tr4_zero m _ _ _ _ _ _ _ _ x]
    simp only [count_LA, if_neg hxA, if_neg hxB, add_zero]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, odd_one]

lemma disj_lab (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (A C : Lab m)
    (hA : A ⊆ Mset e) (hC : C ⊆ Mset R) : Disjoint A C := by
  rw [Finset.disjoint_left]
  intro x hxA hxC
  exact Finset.disjoint_left.mp hdisj (mode_mem_of_sub m e A hA x hxA)
    (mode_mem_of_sub m R C hC x hxC)

lemma T_III_d (m : ℕ) (e R : Finset (Fin m)) (hdisj : Disjoint e R) (a : Fin (2 * m))
    (ha : modeOf a ∈ e) (C A B : Lab m) (hA : A ⊆ Mset e) (hC : C ⊆ Mset R) (hC1 : par C = 1) :
    (Jint a C * (Gam m A * Jint a C * Gam m B)).trace =
        (-1 : ℂ) ^ A.card * (majorana m a * Gam m A * majorana m a * Gam m B).trace ∧
      (Gam m C * Gam m A * Gam m C * Gam m B).trace = (-1 : ℂ) ^ A.card * (Gam m A * Gam m B).trace := by
  have hAC := disj_lab m e R hdisj A C hA hC
  have haC : a ∉ C := fun h => Finset.disjoint_left.mp hdisj ha (mode_mem_of_sub m R C hC a h)
  have hsC : (-1 : ℂ) ^ C.card = -1 := by rw [neg_one_pow_card_par, hC1, pow_one]
  have hsAC : (-1 : ℂ) ^ (A.card * C.card) = (-1 : ℂ) ^ A.card := by
    rw [mul_comm, pow_mul, hsC]
  constructor
  · rw [hJint, if_neg (by omega), shape11]
    have e1 : Gam m C * majorana m a * Gam m A * Gam m C * majorana m a * Gam m B =
        ((-1 : ℂ) ^ (A.card * C.card) * (-1 : ℂ) ^ C.card) •
          (majorana m a * Gam m A * majorana m a * Gam m B) := by
      calc Gam m C * majorana m a * Gam m A * Gam m C * majorana m a * Gam m B
          = Gam m C * (majorana m a * ((Gam m A * Gam m C) * (majorana m a * Gam m B))) := by
            simp only [Matrix.mul_assoc]
        _ = Gam m C * (majorana m a * ((((-1 : ℂ) ^ (A.card * C.card)) • (Gam m C * Gam m A)) *
              (majorana m a * Gam m B))) := by rw [Gam_comm_disjoint m A C hAC]
        _ = ((-1 : ℂ) ^ (A.card * C.card)) • (Gam m C * ((majorana m a * Gam m C) *
              (Gam m A * (majorana m a * Gam m B)))) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ (A.card * C.card)) • (Gam m C * ((((-1 : ℂ) ^ C.card) •
              (Gam m C * majorana m a)) * (Gam m A * (majorana m a * Gam m B)))) := by
            rw [maj_mul_Gam m a C haC]
        _ = ((-1 : ℂ) ^ (A.card * C.card) * (-1 : ℂ) ^ C.card) •
              ((Gam m C * Gam m C) * (majorana m a * (Gam m A * (majorana m a * Gam m B)))) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = _ := by rw [Gam_sq, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    rw [e1, smul_smul, Matrix.trace_smul, smul_eq_mul, hsAC, hsC, Complex.I_mul_I]
    try ring
  · have e2 : Gam m C * Gam m A * Gam m C * Gam m B =
        ((-1 : ℂ) ^ (A.card * C.card)) • (Gam m A * Gam m B) := by
      rw [show Gam m C * Gam m A * Gam m C * Gam m B = Gam m C * ((Gam m A * Gam m C) * Gam m B) by
        simp only [Matrix.mul_assoc], Gam_comm_disjoint m A C hAC, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Gam_sq, Matrix.one_mul]
    rw [e2, Matrix.trace_smul, smul_eq_mul, hsAC]


/-! ### Per-term comparison -/

lemma termSuper_cov (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) : IsParityCov (termSuper e τ) :=
  termTwist_cov m e τ 0

/-- The right side of (28), linear in `L`. -/
noncomputable def LamChi (m : ℕ) (L : SOp m) (C D : Lab m) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * ∑ A : Lab m, ∑ B ∈ Finset.univ.filter (fun B : Lab m => par A = par B),
    (-1 : ℂ) ^ (par D * par B) * chi L A B * (Gam m C * Gam m A * Gam m D * Gam m B).trace

lemma LamInt_expand (m : ℕ) (L : SOp m) (a : Fin (2 * m)) (C D : Lab m) :
    LamInt L a C D = ((2 : ℂ) ^ m)⁻¹ * ∑ A : Lab m, ∑ B : Lab m,
      chi L A B * (Jint a C * (Gam m A * Jint a D * Gam m B)).trace := by
  unfold LamInt
  rw [chi_expand, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

lemma LamChi_full (m : ℕ) (L : SOp m) (hL : IsParityCov L) (C D : Lab m) :
    LamChi m L C D = ((2 : ℂ) ^ m)⁻¹ * ∑ A : Lab m, ∑ B : Lab m,
      (-1 : ℂ) ^ (par D * par B) * chi L A B * (Gam m C * Gam m A * Gam m D * Gam m B).trace := by
  unfold LamChi
  congr 1
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rfl
  · rw [chi_par_zero m L hL A B h]; ring

lemma T00 (m : ℕ) (a : Fin (2 * m)) (C A D B : Lab m) (hC : par C = 0) (hD : par D = 0) :
    (Jint a C * (Gam m A * Jint a D * Gam m B)).trace =
      (-1 : ℂ) ^ (par D * par B) * (Gam m C * Gam m A * Gam m D * Gam m B).trace := by
  rw [hJint, hJint, if_pos hC, if_pos hD, hD, zero_mul, pow_zero, one_mul]
  simp only [Matrix.mul_assoc]

lemma chi_par_eq (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (A B : Lab m)
    (h : chi (termSuper e τ) A B ≠ 0) : par A = par B := by
  by_contra hc
  exact h (chi_par_zero m _ (termTwist_cov m e τ 0) A B hc)

lemma term_II (m : ℕ) (e R : Finset (Fin m)) (τ : TermData m) (a : Fin (2 * m))
    (hx : modeOf a ∉ e) (haR : modeOf a ∉ R) (C D : Lab m) (hC : C ⊆ Mset R) (hD : D ⊆ Mset R) :
    LamInt (termSuper e τ) a C D = LamChi m (termSuper e τ) C D := by
  rw [LamInt_expand, LamChi_full m _ (termSuper_cov m e τ)]
  congr 1
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  by_cases hχ : chi (termSuper e τ) A B = 0
  · rw [hχ]; ring
  · obtain ⟨hA, hB⟩ := chi_term_supp m e τ A B hχ
    have hAB := chi_par_eq m e τ A B hχ
    have haC : a ∉ C := fun h => haR (mode_mem_of_sub m R C hC a h)
    have haD : a ∉ D := fun h => haR (mode_mem_of_sub m R D hD a h)
    rw [T_II m a C A D B (not_mem_of_mode m e A hA a hx) (not_mem_of_mode m e B hB a hx) haC haD hAB]
    ring

lemma odd_nonempty (m : ℕ) (C : Lab m) (h : par C = 1) : ∃ c, c ∈ C := by
  by_contra hc
  push Not at hc
  have : C = ∅ := Finset.eq_empty_of_forall_notMem hc
  rw [this] at h
  simp [par] at h

lemma term_III (m : ℕ) (e R : Finset (Fin m)) (τ : TermData m) (a : Fin (2 * m))
    (hx : modeOf a ∈ e) (hdisj : Disjoint e R) (C D : Lab m) (hC : C ⊆ Mset R) (hD : D ⊆ Mset R) :
    LamInt (termSuper e τ) a C D = LamChi m (termSuper e τ) C D +
      oddDiag C D * (((2 : ℂ) ^ m)⁻¹ *
        (majorana m a * app (termTwist e τ 1) (majorana m a)).trace) := by
  rw [LamInt_expand, LamChi_full m _ (termSuper_cov m e τ)]
  by_cases hCD : par C = par D
  · rcases par_lt m C with hC0 | hC1
    · -- even case
      have hD0 : par D = 0 := hCD ▸ hC0
      have hod : oddDiag C D = 0 := by simp [oddDiag, hC0]
      rw [hod, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      rw [T00 m a C A D B hC0 hD0]; ring
    · have hD1 : par D = 1 := hCD ▸ hC1
      by_cases hne : C = D
      · subst hne
        have hod : oddDiag C C = 1 := by simp [oddDiag, hC1]
        rw [hod, one_mul]
        obtain ⟨c, hc⟩ := odd_nonempty m C hC1
        have hce : modeOf c ∉ e := fun h =>
          Finset.disjoint_left.mp hdisj h (mode_mem_of_sub m R C hC c hc)
        -- the χ-side vanishes
        have hchi0 : ∑ A : Lab m, ∑ B : Lab m, (-1 : ℂ) ^ (par C * par B) * chi (termSuper e τ) A B *
            (Gam m C * Gam m A * Gam m C * Gam m B).trace = 0 := by
          have step : ∀ A : Lab m, ∑ B : Lab m, (-1 : ℂ) ^ (par C * par B) * chi (termSuper e τ) A B *
              (Gam m C * Gam m A * Gam m C * Gam m B).trace =
              chi (termSuper e τ) A A * (2 : ℂ) ^ m := by
            intro A
            rw [Finset.sum_eq_single A]
            · by_cases hχ : chi (termSuper e τ) A A = 0
              · rw [hχ]; ring
              · have hA := (chi_term_supp m e τ A A hχ).1
                rw [(T_III_d m e R hdisj a hx C A A hA hC hC1).2, tr_GG, if_pos rfl, hC1, one_mul,
                  neg_one_pow_card_par m A]
                have : ((-1 : ℂ) ^ par A) * ((-1 : ℂ) ^ par A) = 1 := by
                  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
                linear_combination (chi (termSuper e τ) A A * (2 : ℂ) ^ m) * this
            · intro B _ hB
              by_cases hχ : chi (termSuper e τ) A B = 0
              · rw [hχ]; ring
              · have hA := (chi_term_supp m e τ A B hχ).1
                rw [(T_III_d m e R hdisj a hx C A B hA hC hC1).2, tr_GG, if_neg (Ne.symm hB)]
                ring
            · simp
          simp only [step]
          rw [← Finset.sum_mul, sum_chi_diag, tr_term, zero_div, zero_mul]
        rw [hchi0, mul_zero, zero_add, twist_chi m e τ (majorana m a) c hce, Matrix.mul_sum,
          Matrix.trace_sum]
        congr 1
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        by_cases hχ : chi (termSuper e τ) A B = 0
        · rw [hχ]; simp
        · have hA := (chi_term_supp m e τ A B hχ).1
          have hAB := chi_par_eq m e τ A B hχ
          rw [(T_III_d m e R hdisj a hx C A B hA hC hC1).1, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
            neg_one_pow_card_par m A, neg_one_pow_card_par m B, hAB]
          simp only [Matrix.mul_assoc]
          try ring
      · have hod : oddDiag C D = 0 := by simp [oddDiag, hne]
        rw [hod, zero_mul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
        by_cases hχ : chi (termSuper e τ) A B = 0
        · rw [hχ]; ring
        · obtain ⟨hA, hB⟩ := chi_term_supp m e τ A B hχ
          obtain ⟨h1, h2⟩ := T_III_c m e R hdisj a hx C A D B hA hB hC hD hC1 hD1 hne
          rw [h1, h2]; ring
  · have hod : oddDiag C D = 0 := by
      simp only [oddDiag]
      rw [if_neg]
      rintro ⟨h1, h2, _⟩
      exact hCD (h1.trans h2.symm)
    rw [hod, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    by_cases hχ : chi (termSuper e τ) A B = 0
    · rw [hχ]; ring
    · obtain ⟨hA, hB⟩ := chi_term_supp m e τ A B hχ
      have hAB := chi_par_eq m e τ A B hχ
      rw [T_III_b m e R hdisj a hx C A D B hA hB hC hD hCD,
        quad_trace_odd m C A D B hCD hAB]
      ring


lemma rearr3 {α β γ : Type*} [Fintype α] [Fintype γ] (s : α → Finset β) (F : α → β → γ → ℂ) :
    ∑ x : α, ∑ y ∈ s x, ∑ z : γ, F x y z = ∑ z : γ, ∑ x : α, ∑ y ∈ s x, F x y z := by
  calc ∑ x : α, ∑ y ∈ s x, ∑ z : γ, F x y z = ∑ x : α, ∑ z : γ, ∑ y ∈ s x, F x y z :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z : γ, ∑ x : α, ∑ y ∈ s x, F x y z := Finset.sum_comm

lemma LamInt_zero (m : ℕ) (a : Fin (2 * m)) (C D : Lab m) : LamInt (0 : SOp m) a C D = 0 := by
  unfold LamInt
  rw [app_zero_left, Matrix.mul_zero, Matrix.trace_zero, mul_zero]

lemma LamChi_zero (m : ℕ) (C D : Lab m) : LamChi m (0 : SOp m) C D = 0 := by
  unfold LamChi
  simp only [chi_zero, mul_zero, zero_mul, Finset.sum_const_zero]


/-! ### Coefficients of a local term -/

lemma tr_Gam_one (m : ℕ) (X : Lab m) (hX : X ≠ ∅) : (Gam m X * 1).trace = 0 := by
  rw [← Gam_empty m, tr_GG, if_neg hX]

lemma tr_Gam (m : ℕ) (X : Lab m) (hX : X ≠ ∅) : (Gam m X).trace = 0 := by
  have := tr_Gam_one m X hX; rwa [Matrix.mul_one] at this

lemma tr_Gam_GG (m : ℕ) (X A : Lab m) : (Gam m X * Gam m A).trace = if X = A then (2 : ℂ) ^ m else 0 :=
  tr_GG m X A

lemma tr_H (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (X : Lab m) :
    (Gam m X * termHam e τ).trace = if X ∈ Iep e 0 then (2 : ℂ) ^ m * (τ.h X : ℂ) else 0 := by
  unfold termHam
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, tr_GG, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs <;> ring

lemma one_trace (m : ℕ) : (1 : MOp m).trace = (2 : ℂ) ^ m := by
  rw [Matrix.trace_one, card_fock]; push_cast; ring

lemma chi_sub' (m : ℕ) (L1 L2 : SOp m) (A B : Lab m) :
    chi (L1 - L2) A B = chi L1 A B - chi L2 A B := by
  rw [sub_eq_add_neg, chi_add, ← neg_one_smul ℂ L2, chi_smul]; ring

/-- The off-identity coefficients of a local term are the Kossakowski entries. -/
lemma chi_term_K (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (A B : Lab m) (hA : A ≠ ∅)
    (hB : B ≠ ∅) :
    chi (termSuper e τ) A B = ∑ p : Fin 2,
      (if A ∈ Iep e p.val ∧ B ∈ Iep e p.val then τ.K p A B else 0) := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  unfold termSuper termTwist hamSuper
  simp only [chi_add, chi_smul, chi_sub', chi_sum, chi_lr, tr_Gam_one m B hB, tr_Gam_one m A hA,
    mul_zero, zero_mul, zero_div, sub_zero, zero_add, add_zero, sub_self, mul_pow, pow_zero,
    one_mul, mul_one, zero_sub, neg_zero, Matrix.one_mul, tr_Gam m A hA, tr_Gam m B hB]
  refine Finset.sum_congr rfl fun p _ => ?_
  have he : ∀ x1 x2 : Lab m, τ.K p x1 x2 *
      ((Gam m A * Gam m x1).trace * (Gam m B * Gam m x2).trace / ((2 : ℂ) ^ m) ^ 2) =
        if A = x1 then (if B = x2 then τ.K p x1 x2 else 0) else 0 := by
    intro x1 x2
    rw [tr_GG, tr_GG]
    split_ifs <;> field_simp <;> ring
  simp only [he]
  have inner : ∀ x : Lab m, (∑ x1 ∈ Iep e p.val, if A = x then (if B = x1 then τ.K p x x1 else 0) else 0) =
      if A = x then (if B ∈ Iep e p.val then τ.K p x B else 0) else 0 := by
    intro x
    by_cases h1 : A = x
    · simp only [if_pos h1]; rw [Finset.sum_ite_eq]
    · simp only [if_neg h1, Finset.sum_const_zero]
  simp only [inner]
  rw [Finset.sum_ite_eq]
  by_cases h1 : A ∈ Iep e p.val <;> by_cases h2 : B ∈ Iep e p.val <;> simp [h1, h2]


lemma phi_lr (m : ℕ) (M N : MOp m) (A : Lab m) :
    chi (lr M N) A ∅ - chi (lr M N) ∅ A =
      ((Gam m A * M).trace * N.trace - M.trace * (Gam m A * N).trace) / ((2 : ℂ) ^ m) ^ 2 := by
  rw [chi_lr, chi_lr, Gam_empty, Matrix.one_mul, Matrix.one_mul]
  ring

lemma Iep_ne (m : ℕ) (e : Finset (Fin m)) (p : ℕ) (X : Lab m) (hX : X ∈ Iep e p) : X ≠ ∅ := by
  simp only [Iep, Finset.mem_filter] at hX; exact hX.2.1

/-- The Hamiltonian coefficients are recovered from the antisymmetric identity coefficients. -/
lemma chi_term_h (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (A : Lab m) (hA : A ≠ ∅) :
    chi (termSuper e τ) A ∅ - chi (termSuper e τ) ∅ A =
      -2 * Complex.I * (if A ∈ Iep e 0 then (τ.h A : ℂ) else 0) := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have lin_add : ∀ L1 L2 : SOp m, chi (L1 + L2) A ∅ - chi (L1 + L2) ∅ A =
      (chi L1 A ∅ - chi L1 ∅ A) + (chi L2 A ∅ - chi L2 ∅ A) := by
    intro L1 L2; rw [chi_add, chi_add]; ring
  have lin_sub : ∀ L1 L2 : SOp m, chi (L1 - L2) A ∅ - chi (L1 - L2) ∅ A =
      (chi L1 A ∅ - chi L1 ∅ A) - (chi L2 A ∅ - chi L2 ∅ A) := by
    intro L1 L2; rw [chi_sub', chi_sub']; ring
  have lin_smul : ∀ (c : ℂ) (L : SOp m), chi (c • L) A ∅ - chi (c • L) ∅ A =
      c * (chi L A ∅ - chi L ∅ A) := by
    intro c L; rw [chi_smul, chi_smul]; ring
  have lin_sum : ∀ {ι : Type} (s : Finset ι) (L : ι → SOp m),
      chi (∑ i ∈ s, L i) A ∅ - chi (∑ i ∈ s, L i) ∅ A = ∑ i ∈ s, (chi (L i) A ∅ - chi (L i) ∅ A) := by
    intro ι s L; rw [chi_sum, chi_sum, Finset.sum_sub_distrib]
  unfold termSuper termTwist hamSuper
  rw [lin_add, lin_smul, lin_sub, phi_lr, phi_lr, lin_sum]
  have hdiss : ∀ p : Fin 2, ∑ x ∈ Iep e p.val, ∑ y ∈ Iep e p.val,
      (chi (τ.K p x y • (((-1 : ℂ) ^ (p.val * 0)) • lr (Gam m x) (Gam m y) -
        (1 / 2 : ℂ) • (lr (Gam m y * Gam m x) 1 + lr 1 (Gam m y * Gam m x)))) A ∅ -
       chi (τ.K p x y • (((-1 : ℂ) ^ (p.val * 0)) • lr (Gam m x) (Gam m y) -
        (1 / 2 : ℂ) • (lr (Gam m y * Gam m x) 1 + lr 1 (Gam m y * Gam m x)))) ∅ A) = 0 := by
    intro p
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    rw [lin_smul, lin_sub, lin_smul, lin_smul, lin_add, phi_lr, phi_lr, phi_lr,
      tr_Gam m x (Iep_ne m e _ x hx), tr_Gam m y (Iep_ne m e _ y hy)]
    ring
  have hsum : ∑ p : Fin 2, ∑ x ∈ Iep e p.val, ∑ y ∈ Iep e p.val,
      (chi (τ.K p x y • (((-1 : ℂ) ^ (p.val * 0)) • lr (Gam m x) (Gam m y) -
        (1 / 2 : ℂ) • (lr (Gam m y * Gam m x) 1 + lr 1 (Gam m y * Gam m x)))) A ∅ -
       chi (τ.K p x y • (((-1 : ℂ) ^ (p.val * 0)) • lr (Gam m x) (Gam m y) -
        (1 / 2 : ℂ) • (lr (Gam m y * Gam m x) 1 + lr 1 (Gam m y * Gam m x)))) ∅ A) = 0 :=
    Finset.sum_eq_zero fun p _ => hdiss p
  simp only [lin_sum]
  rw [hsum, add_zero, tr_Gam_one m A hA, one_trace, tr_H]
  split_ifs
  · field_simp; ring
  · simp


/-! ### Hilbert–Schmidt and Frobenius estimates -/

/-- The squared (unnormalized) Frobenius norm of a superoperator matrix. -/
noncomputable def frob (m : ℕ) (M : SOp m) : ℝ :=
  ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, ‖M x y‖ ^ 2

lemma frob_nonneg (m : ℕ) (M : SOp m) : 0 ≤ frob m M := by
  unfold frob; positivity

lemma hs_sq (m : ℕ) (X : MOp m) : hsNorm X ^ 2 = ∑ i : Fock m, ∑ j : Fock m, ‖X i j‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fock m, ∑ j : Fock m, Complex.normSq (X i j) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h1 : hsNorm X ^ 2 = ∑ i : Fock m, ∑ j : Fock m, Complex.normSq (X i j) := Real.sq_sqrt hnn
  rw [h1]
  simp only [Complex.normSq_eq_norm_sq]

lemma hs_nonneg (m : ℕ) (X : MOp m) : 0 ≤ hsNorm X := Real.sqrt_nonneg _

lemma cs_pairs (m : ℕ) (a b : Fock m × Fock m → ℂ) :
    ‖∑ y : Fock m × Fock m, a y * b y‖ ^ 2 ≤
      (∑ y : Fock m × Fock m, ‖a y‖ ^ 2) * ∑ y : Fock m × Fock m, ‖b y‖ ^ 2 := by
  have h1 : ‖∑ y : Fock m × Fock m, a y * b y‖ ≤ ∑ y : Fock m × Fock m, ‖a y‖ * ‖b y‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, le_refl]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fock m × Fock m))
    (fun y => ‖a y‖) (fun y => ‖b y‖)
  calc ‖∑ y : Fock m × Fock m, a y * b y‖ ^ 2 ≤ (∑ y : Fock m × Fock m, ‖a y‖ * ‖b y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma app_hs_le (m : ℕ) (M : SOp m) (X : MOp m) :
    hsNorm (app M X) ≤ Real.sqrt (frob m M) * hsNorm X := by
  have key : hsNorm (app M X) ^ 2 ≤ frob m M * hsNorm X ^ 2 := by
    rw [hs_sq, hs_sq]
    have hX : ∑ i : Fock m, ∑ j : Fock m, ‖X i j‖ ^ 2 =
        ∑ y : Fock m × Fock m, ‖X y.1 y.2‖ ^ 2 :=
      (Fintype.sum_prod_type (fun y : Fock m × Fock m => ‖X y.1 y.2‖ ^ 2)).symm
    rw [hX]
    have happ : ∀ i j : Fock m, app M X i j = ∑ y : Fock m × Fock m, M (i, j) y * X y.1 y.2 := by
      intro i j
      show (∑ r, ∑ s, M (i, j) (r, s) * X r s) = _
      rw [Fintype.sum_prod_type]
    simp only [happ]
    unfold frob
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => cs_pairs m (fun y => M (i, j) y) (fun y => X y.1 y.2)
  have h0 : 0 ≤ Real.sqrt (frob m M) * hsNorm X := mul_nonneg (Real.sqrt_nonneg _) (hs_nonneg m X)
  rw [← Real.sqrt_sq (hs_nonneg m (app M X)), ← Real.sqrt_sq h0]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt (frob_nonneg m M)]
  exact key

lemma hs_pos (m : ℕ) (X : MOp m) (hX : X ≠ 0) : 0 < hsNorm X := by
  unfold hsNorm
  apply Real.sqrt_pos.mpr
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hc; push Not at hc; exact hX (Matrix.ext hc)
  have h1 : 0 < Complex.normSq (X i j) := Complex.normSq_pos.mpr hij
  calc (0 : ℝ) < Complex.normSq (X i j) := h1
    _ ≤ ∑ j' : Fock m, Complex.normSq (X i j') :=
        Finset.single_le_sum (f := fun j' => Complex.normSq (X i j'))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i' : Fock m, ∑ j' : Fock m, Complex.normSq (X i' j') :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fock m, Complex.normSq (X i' j'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

lemma norm22_bound (m : ℕ) (M : SOp m) (X : MOp m) : hsNorm (app M X) ≤ norm22 M * hsNorm X := by
  by_cases hX : X = 0
  · subst hX
    have : app M (0 : MOp m) = 0 := by ext i j; simp [app, applySuper]
    rw [this]
    simp [hsNorm]
  · have hpos := hs_pos m X hX
    have hbdd : BddAbove {r : ℝ | ∃ X : MOp m, X ≠ 0 ∧ r = hsNorm (app M X) / hsNorm X} := by
      refine ⟨Real.sqrt (frob m M), ?_⟩
      rintro r ⟨Y, hY, rfl⟩
      rw [div_le_iff₀ (hs_pos m Y hY)]
      exact app_hs_le m M Y
    have hmem : hsNorm (app M X) / hsNorm X ∈
        {r : ℝ | ∃ X : MOp m, X ≠ 0 ∧ r = hsNorm (app M X) / hsNorm X} := ⟨X, hX, rfl⟩
    have := le_csSup hbdd hmem
    rw [div_le_iff₀ hpos] at this
    exact this

lemma norm22_nonneg (m : ℕ) (M : SOp m) : 0 ≤ norm22 M := by
  unfold norm22
  apply Real.sSup_nonneg
  rintro r ⟨X, _, rfl⟩
  exact div_nonneg (hs_nonneg m _) (hs_nonneg m X)

lemma frob_le (m : ℕ) (M : SOp m) : frob m M ≤ ((2 : ℝ) ^ m) ^ 2 * norm22 M ^ 2 := by
  have hcol : ∀ y : Fock m × Fock m, ∑ x : Fock m × Fock m, ‖M x y‖ ^ 2 =
      hsNorm (app M (Matrix.single y.1 y.2 1)) ^ 2 := by
    intro y
    rw [hs_sq, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    show M x y = ∑ r, ∑ s, M (x.1, x.2) (r, s) * Matrix.single y.1 y.2 (1 : ℂ) r s
    rw [Finset.sum_eq_single y.1]
    · rw [Finset.sum_eq_single y.2]
      · simp [Matrix.single_apply]
      · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro c _; simp [Matrix.single_apply, Ne.symm hb]
    · simp
  have hsingle : ∀ y : Fock m × Fock m, hsNorm (Matrix.single y.1 y.2 (1 : ℂ)) = 1 := by
    intro y
    unfold hsNorm
    rw [Real.sqrt_eq_one]
    rw [Finset.sum_eq_single y.1]
    · rw [Finset.sum_eq_single y.2]
      · simp [Matrix.single_apply]
      · intro b _ hb; simp [Matrix.single_apply, Ne.symm hb]
      · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro c _; simp [Matrix.single_apply, Ne.symm hb]
    · simp
  unfold frob
  rw [Finset.sum_comm]
  calc ∑ y : Fock m × Fock m, ∑ x : Fock m × Fock m, ‖M x y‖ ^ 2
      = ∑ y : Fock m × Fock m, hsNorm (app M (Matrix.single y.1 y.2 1)) ^ 2 :=
        Finset.sum_congr rfl fun y _ => hcol y
    _ ≤ ∑ _y : Fock m × Fock m, norm22 M ^ 2 := by
        refine Finset.sum_le_sum fun y _ => ?_
        have := norm22_bound m M (Matrix.single y.1 y.2 1)
        rw [hsingle, mul_one] at this
        exact pow_le_pow_left₀ (hs_nonneg m _) this 2
    _ = ((2 : ℝ) ^ m) ^ 2 * norm22 M ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_fock, nsmul_eq_mul]
        push_cast; ring

lemma frob_conjT (m : ℕ) (M : SOp m) : frob m Mᴴ = frob m M := by
  unfold frob
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_apply, norm_star]


lemma parseval (m : ℕ) (L : SOp m) :
    ∑ A : Lab m, ∑ B : Lab m, ‖chi L A B‖ ^ 2 = frob m L / ((2 : ℝ) ^ m) ^ 2 := by
  have hd : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hdR : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hent : ∀ x y : Fock m × Fock m, L x y =
      ∑ A : Lab m, ∑ B : Lab m, chi L A B * (Gam m A x.1 y.1 * Gam m B y.2 x.2) := by
    intro x y
    have := congrFun (congrFun (super_expand m L) x) y
    rw [this]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, lr, leftRight]
  have key : ((2 : ℂ) ^ m) ^ 2 * ∑ A : Lab m, ∑ B : Lab m, star (chi L A B) * chi L A B =
      ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, L x y * star (L x y) := by
    have hchi : ∀ A B : Lab m, ((2 : ℂ) ^ m) ^ 2 * chi L A B = ∑ x : Fock m × Fock m,
        ∑ y : Fock m × Fock m, star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y := by
      intro A B
      rw [chi_formula]
      field_simp
    calc ((2 : ℂ) ^ m) ^ 2 * ∑ A : Lab m, ∑ B : Lab m, star (chi L A B) * chi L A B
        = ∑ A : Lab m, ∑ B : Lab m, star (chi L A B) * (((2 : ℂ) ^ m) ^ 2 * chi L A B) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          ring
      _ = ∑ A : Lab m, ∑ B : Lab m, ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m,
            star (chi L A B) * (star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y) := by
          simp only [hchi, Finset.mul_sum]
      _ = ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, ∑ A : Lab m, ∑ B : Lab m,
            star (chi L A B) * (star (Gam m A x.1 y.1) * star (Gam m B y.2 x.2) * L x y) :=
          rearr (fun _ => Finset.univ) _
      _ = ∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, L x y * star (L x y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hent x y, star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [star_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← hent x y]
          simp only [star_mul]
          ring
  have hl : (∑ A : Lab m, ∑ B : Lab m, star (chi L A B) * chi L A B) =
      ((∑ A : Lab m, ∑ B : Lab m, ‖chi L A B‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hr : (∑ x : Fock m × Fock m, ∑ y : Fock m × Fock m, L x y * star (L x y)) =
      ((frob m L : ℝ) : ℂ) := by
    unfold frob
    push_cast
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hl, hr] at key
  have key' : (((2 : ℝ) ^ m) ^ 2 * ∑ A : Lab m, ∑ B : Lab m, ‖chi L A B‖ ^ 2 : ℝ) = frob m L := by
    exact_mod_cast key
  field_simp
  linarith

lemma card_lab2 (m : ℕ) : (Fintype.card (Lab m × Lab m) : ℝ) = ((4 : ℝ) ^ m) ^ 2 := by
  rw [Fintype.card_prod]
  simp only [Lab, Fintype.card_finset, Fintype.card_fin]
  push_cast
  rw [pow_mul]
  norm_num
  ring

lemma sum_norm_chi_le (m : ℕ) (L : SOp m) :
    ∑ A : Lab m, ∑ B : Lab m, ‖chi L A B‖ ≤ (4 : ℝ) ^ m * norm22 (adjHS L) := by
  have hdR : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Lab m × Lab m))
    (fun _ => (1 : ℝ)) (fun p => ‖chi L p.1 p.2‖)
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [card_lab2] at hcs
  have hS : ∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖ ^ 2 = frob m L / ((2 : ℝ) ^ m) ^ 2 := by
    rw [Fintype.sum_prod_type]; exact parseval m L
  rw [hS] at hcs
  have hfrob : frob m L ≤ ((2 : ℝ) ^ m) ^ 2 * norm22 (adjHS L) ^ 2 := by
    have := frob_le m (adjHS L)
    rwa [adjHS, frob_conjT] at this
  have hN := norm22_nonneg m (adjHS L)
  have h1 : (∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖) ^ 2 ≤ ((4 : ℝ) ^ m * norm22 (adjHS L)) ^ 2 := by
    calc (∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 * (frob m L / ((2 : ℝ) ^ m) ^ 2) := hcs
      _ ≤ ((4 : ℝ) ^ m) ^ 2 * norm22 (adjHS L) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ = ((4 : ℝ) ^ m * norm22 (adjHS L)) ^ 2 := by ring
  have hsum_nn : 0 ≤ ∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h3 : ∑ p : Lab m × Lab m, ‖chi L p.1 p.2‖ ≤ (4 : ℝ) ^ m * norm22 (adjHS L) :=
    (pow_le_pow_iff_left₀ hsum_nn (by positivity) two_ne_zero).mp h1
  rw [← Fintype.sum_prod_type']
  exact h3


lemma mem_Iep (m : ℕ) (e : Finset (Fin m)) (p : ℕ) (A : Lab m) :
    A ∈ Iep e p ↔ A ⊆ Mset e ∧ A ≠ ∅ ∧ par A = p := by
  simp [Iep]

lemma chi_eq_K (m : ℕ) (e : Finset (Fin m)) (τ : TermData m) (p : Fin 2) (A B : Lab m)
    (hA : A ∈ Iep e p.val) (hB : B ∈ Iep e p.val) : chi (termSuper e τ) A B = τ.K p A B := by
  rw [chi_term_K m e τ A B (Iep_ne m e _ A hA) (Iep_ne m e _ B hB), Fin.sum_univ_two]
  have hpA := ((mem_Iep m e _ A).mp hA).2.2
  fin_cases p
  · have : ¬ (A ∈ Iep e (1 : Fin 2).val ∧ B ∈ Iep e (1 : Fin 2).val) := by
      rintro ⟨h1, _⟩
      have := ((mem_Iep m e _ A).mp h1).2.2
      simp at hpA this; omega
    rw [if_pos ⟨hA, hB⟩, if_neg this, add_zero]; rfl
  · have : ¬ (A ∈ Iep e (0 : Fin 2).val ∧ B ∈ Iep e (0 : Fin 2).val) := by
      rintro ⟨h1, _⟩
      have := ((mem_Iep m e _ A).mp h1).2.2
      simp at hpA this; omega
    rw [if_neg this, if_pos ⟨hA, hB⟩, zero_add]; rfl

end Maj

namespace F2

open Maj

variable {m : ℕ}

def embN (m n : ℕ) (p : Fin (2 * m)) : Fin (2 * (m + n)) := ⟨p.val, by omega⟩

lemma sig_embN (n : ℕ) (p : Fin (2 * m)) (k : Fin (m + n)) :
    sig (m + n) (embN m n p) k = if h : k.val < m then sig m p ⟨k.val, h⟩ else 1 := by
  have hp := p.isLt
  by_cases hk : k.val < m
  · rw [dif_pos hk]
    simp only [sig, embN]
    rfl
  · rw [dif_neg hk]
    have h1 : ¬ (k.val < (embN m n p).val / 2) := by simp only [embN]; omega
    have h2 : ¬ (k.val = (embN m n p).val / 2) := by simp only [embN]; omega
    simp only [sig, if_neg h1, if_neg h2]

lemma trace_pg_embN (n : ℕ) (W : List (Fin (2 * m))) :
    (pg (m + n) (W.map (embN m n))).trace = 2 ^ n * (pg m W).trace := by
  rw [pg_ps, pg_ps, trace_ps, trace_ps, Fin.prod_univ_add]
  have h1 : ∀ k : Fin m, (((W.map (embN m n)).map (fun p => sig (m + n) p (Fin.castAdd n k))).prod).trace
      = ((W.map (fun p => sig m p k)).prod).trace := by
    intro k
    rw [List.map_map]
    congr 2
  have h2 : ∀ k : Fin n, (((W.map (embN m n)).map (fun p => sig (m + n) p (Fin.natAdd m k))).prod).trace
      = 2 := by
    intro k
    rw [List.map_map]
    have : ∀ p ∈ W, ((fun q => sig (m + n) q (Fin.natAdd m k)) ∘ embN m n) p = 1 := by
      intro p _
      simp only [Function.comp_apply, sig_embN, Fin.val_natAdd]
      rw [dif_neg (by omega)]
    rw [List.map_congr_left this]
    simp
  simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

lemma LA_embN (n : ℕ) (A : Lab m) : LA (m + n) (embedLab m n A) = (LA m A).map (embN m n) := by
  have hs1 : (LA (m + n) (embedLab m n A)).Pairwise (· < ·) :=
    ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))).filter _
  have hs2 : ((LA m A).map (embN m n)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    have h0 : (LA m A).Pairwise (· < ·) :=
      ((List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange _))).filter _
    refine h0.imp ?_
    intro a b hab
    simp only [embN, Fin.mk_lt_mk]
    exact hab
  refine hs1.eq_of_mem_iff hs2 ?_
  intro x
  rw [mem_LA, List.mem_map]
  simp only [embedLab, Finset.mem_map, Function.Embedding.coeFn_mk, mem_LA]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

lemma card_embedLabN (n : ℕ) (A : Lab m) : (embedLab m n A).card = A.card := by
  simp [embedLab]

lemma Gam_embN (n : ℕ) (A : Lab m) :
    Gam (m + n) (embedLab m n A) =
      (Complex.I ^ (A.card * (A.card - 1) / 2)) • pg (m + n) ((LA m A).map (embN m n)) := by
  rw [Gam_eq, LA_embN, card_embedLabN]


lemma pgN_entry (n : ℕ) (W : List (Fin (2 * m))) (x y : Fock (m + n)) :
    pg (m + n) (W.map (embN m n)) x y =
      pg m W (fun i => x (Fin.castAdd n i)) (fun i => y (Fin.castAdd n i)) *
        (if (fun j => x (Fin.natAdd m j)) = (fun j => y (Fin.natAdd m j)) then 1 else 0) := by
  rw [pg_ps, pg_ps]
  simp only [pauliString]
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    rw [List.map_map]
    congr 3
  · have : ∀ k : Fin n, ((W.map (embN m n)).map (fun p => sig (m + n) p (Fin.natAdd m k))).prod = 1 := by
      intro k
      rw [List.map_map]
      have : ∀ p ∈ W, ((fun q => sig (m + n) q (Fin.natAdd m k)) ∘ embN m n) p = 1 := by
        intro p _
        simp only [Function.comp_apply, sig_embN, Fin.val_natAdd]
        rw [dif_neg (by omega)]
      rw [List.map_congr_left this]
      simp
    simp only [this, Matrix.one_apply]
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h; funext j; exact h j (Finset.mem_univ j)
    · intro h j _; exact congrFun h j

lemma GeN_entry (n : ℕ) (A : Lab m) (x y : Fock (m + n)) :
    Gam (m + n) (embedLab m n A) x y =
      Gam m A (fun i => x (Fin.castAdd n i)) (fun i => y (Fin.castAdd n i)) *
        (if (fun j => x (Fin.natAdd m j)) = (fun j => y (Fin.natAdd m j)) then 1 else 0) := by
  rw [Gam_embN, Gam_eq m A]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [pgN_entry, mul_assoc]

lemma GGN_entry (n : ℕ) (A B : Lab m) (x y : Fock (m + n)) :
    (Gam (m + n) (embedLab m n B) * Gam (m + n) (embedLab m n A)) x y =
      (Gam m B * Gam m A) (fun i => x (Fin.castAdd n i)) (fun i => y (Fin.castAdd n i)) *
        (if (fun j => x (Fin.natAdd m j)) = (fun j => y (Fin.natAdd m j)) then 1 else 0) := by
  rw [Gam_embN, Gam_embN, Gam_eq m A, Gam_eq m B, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, ← pg_append, ← pg_append, ← List.map_append]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [pgN_entry]
  ring


lemma tp_sum (L : SOp m) (hL : ∀ X, (app L X).trace = 0) :
    ∑ A : Lab m, ∑ B : Lab m, chi L A B • (Gam m B * Gam m A) = 0 := by
  set M := ∑ A : Lab m, ∑ B : Lab m, chi L A B • (Gam m B * Gam m A) with hM
  have key : ∀ X : MOp m, (M * X).trace = 0 := by
    intro X
    have h := hL X
    rw [chi_expand] at h
    rw [hM, Finset.sum_mul, Matrix.trace_sum]
    rw [Matrix.trace_sum] at h
    rw [← h]
    apply Finset.sum_congr rfl; intro A _
    rw [Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro B _
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_assoc,
      Matrix.trace_mul_comm (Gam m B) (Gam m A * X), Matrix.mul_assoc]
  ext i j
  have := key (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
    Finset.sum_ite_eq'] using this

lemma tpN (n : ℕ) (L : SOp m) (hL : ∀ X, (app L X).trace = 0) :
    ∑ A : Lab m, ∑ B : Lab m, star (chi L A B) •
      (Gam (m + n) (embedLab m n A) * Gam (m + n) (embedLab m n B)) = 0 := by
  have hM : ∑ A : Lab m, ∑ B : Lab m, chi L A B •
      (Gam (m + n) (embedLab m n B) * Gam (m + n) (embedLab m n A)) = 0 := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, GGN_entry, Matrix.zero_apply]
    have h0 := congrFun (congrFun (tp_sum L hL) (fun i => x (Fin.castAdd n i)))
      (fun i => y (Fin.castAdd n i))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0
    calc _ = (∑ A : Lab m, ∑ B : Lab m, chi L A B *
          (Gam m B * Gam m A) (fun i => x (Fin.castAdd n i)) (fun i => y (Fin.castAdd n i))) *
          (if (fun j => x (Fin.natAdd m j)) = (fun j => y (Fin.natAdd m j)) then 1 else 0) := by
            simp only [Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  have := congrArg Matrix.conjTranspose hM
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Gam_herm, Matrix.conjTranspose_zero] at this
  exact this

lemma lr_conjT {N : ℕ} (a b : MOp N) : (lr a b)ᴴ = lr aᴴ bᴴ := by
  ext ⟨i, j⟩ ⟨r, s⟩
  simp only [lr, leftRight, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']

lemma adj_ext_app (n : ℕ) (L : SOp m) (X : MOp (m + n)) :
    app (adjHS (ext n L)) X = ∑ A : Lab m, ∑ B : Lab m, star (chi L A B) •
      (Gam (m + n) (embedLab m n A) * X * Gam (m + n) (embedLab m n B)) := by
  unfold adjHS ext
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, lr_conjT, Gam_herm]
  rw [app_sum]
  apply Finset.sum_congr rfl; intro A _
  rw [app_sum]
  apply Finset.sum_congr rfl; intro B _
  rw [app_smul, app_lr]

lemma adj_app (L : SOp m) (Y : MOp m) :
    app (adjHS L) Y = ∑ A : Lab m, ∑ B : Lab m, star (chi L A B) • (Gam m A * Y * Gam m B) := by
  conv_lhs => rw [super_expand m L]
  unfold adjHS
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, lr_conjT, Gam_herm]
  rw [app_sum]
  apply Finset.sum_congr rfl; intro A _
  rw [app_sum]
  apply Finset.sum_congr rfl; intro B _
  rw [app_smul, app_lr]

lemma embed_sub (n : ℕ) (e : Finset (Fin m)) (A : Lab m) (hA : A ⊆ Mset e) :
    embedLab m n A ⊆ Mset (e.map (Fin.castAddEmb n)) := by
  intro c hc
  simp only [embedLab, Finset.mem_map, Function.Embedding.coeFn_mk] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  have h1 := hA ha
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
  refine Finset.mem_map.mpr ⟨modeOf a, h1, ?_⟩
  apply Fin.ext
  simp only [modeOf, Fin.coe_castAddEmb, Fin.coe_castAdd]
  rfl

lemma even_par0 {N : ℕ} (X : MOp N) (h : IsEven X) : HasParity 0 X := by
  unfold HasParity; rw [h, pow_zero, one_smul]

lemma partA (n : ℕ) (e : Finset (Fin m)) (τ : TermData m) (U : Finset (Fin (m + n)))
    (X : MOp (m + n)) (hXe : IsEven X) (hXU : InAlg U X)
    (hdisj : Disjoint (e.map (Fin.castAddEmb n)) U) :
    app (adjHS (ext n (termSuper e τ))) X = 0 := by
  rw [adj_ext_app]
  have hcomm : ∀ A B : Lab m, star (chi (termSuper e τ) A B) •
      (Gam (m + n) (embedLab m n A) * X * Gam (m + n) (embedLab m n B)) =
      X * (star (chi (termSuper e τ) A B) •
        (Gam (m + n) (embedLab m n A) * Gam (m + n) (embedLab m n B))) := by
    intro A B
    by_cases h : chi (termSuper e τ) A B = 0
    · rw [h, star_zero, zero_smul, zero_smul, Matrix.mul_zero]
    · have hA := (chi_term_supp m e τ A B h).1
      have hc := Gam_mul_hom (m + n) _ U hdisj (embedLab m n A) (embed_sub n e A hA) X 0 hXU
        (even_par0 X hXe)
      rw [mul_zero, pow_zero, one_smul] at hc
      rw [hc, Matrix.mul_smul, Matrix.mul_assoc]
  simp only [hcomm, ← Matrix.mul_sum]
  rw [tpN n _ (tr_term m e τ), Matrix.mul_zero]


lemma partB_even (n : ℕ) (e : Finset (Fin m)) (τ : TermData m)
    (X : MOp (m + n)) (hXe : IsEven X) :
    IsEven (app (adjHS (ext n (termSuper e τ))) X) := by
  rw [adj_ext_app]
  unfold IsEven
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro A _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro B _
  by_cases h : chi (termSuper e τ) A B = 0
  · rw [h, star_zero, zero_smul, Matrix.mul_zero, Matrix.zero_mul]
  · have hp := chi_par_eq m e τ A B h
    set P := parityOp (m + n)
    set GA := Gam (m + n) (embedLab m n A)
    set GB := Gam (m + n) (embedLab m n B)
    have hpp : ∀ Y : MOp (m + n), P * (P * Y) = Y := by
      intro Y; rw [← Matrix.mul_assoc, parOp_sq, Matrix.one_mul]
    have e1 : P * (GA * X * GB) * P = (P * GA * P) * (P * X * P) * (P * GB * P) := by
      simp only [Matrix.mul_assoc, hpp]
    have hA : P * GA * P = ((-1 : ℂ) ^ A.card) • GA := by
      rw [par_conj_Gam, card_embedLabN]
    have hB : P * GB * P = ((-1 : ℂ) ^ B.card) • GB := by
      rw [par_conj_Gam, card_embedLabN]
    have hsign : ((-1 : ℂ) ^ A.card) * ((-1 : ℂ) ^ B.card) = 1 := by
      rw [← pow_add]
      apply Even.neg_one_pow
      rw [Nat.even_iff]
      have : A.card % 2 = B.card % 2 := hp
      omega
    rw [Matrix.mul_smul, Matrix.smul_mul, e1, hA, hB, hXe, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, mul_assoc, hsign, mul_one]


lemma op_expand {N : ℕ} (X : MOp N) :
    X = ∑ D : Lab N, (((2 : ℂ) ^ N)⁻¹ * (Gam N D * X).trace) • Gam N D := by
  have hd : ((2 : ℂ) ^ N) ≠ 0 := pow_ne_zero _ two_ne_zero
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  have e1 : ∀ D : Lab N, ((2 : ℂ) ^ N)⁻¹ * (∑ u, ∑ v, Gam N D u v * X v u) * Gam N D p q =
      ((2 : ℂ) ^ N)⁻¹ * ∑ u, ∑ v, X v u * (Gam N D p q * Gam N D u v) := by
    intro D
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v _
    ring
  simp only [e1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have e2 : ∀ u : Fock N, ∑ D : Lab N, ∑ v, X v u * (Gam N D p q * Gam N D u v) =
      ∑ v, X v u * ∑ D : Lab N, Gam N D p q * Gam N D u v := by
    intro u
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
  simp only [e2, eq26, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  field_simp
  have e3 : ∀ x : Fock N, (∑ x_1 : Fock N, if q = x then if p = x_1 then (2 : ℂ) ^ N * X x_1 x else 0
      else 0) = if q = x then (2 : ℂ) ^ N * X p x else 0 := by
    intro x
    by_cases hx : q = x
    · simp only [hx, if_true, Finset.sum_ite_eq, Finset.mem_univ]
    · simp only [hx, if_false, Finset.sum_const_zero]
  simp only [e3, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma inAlg_of_tr {N : ℕ} (S : Finset (Fin N)) (Y : MOp N)
    (h : ∀ D : Lab N, ¬ D ⊆ Mset S → (Gam N D * Y).trace = 0) : InAlg S Y := by
  rw [op_expand Y]
  apply Submodule.sum_mem
  intro D _
  by_cases hD : D ⊆ Mset S
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hD, rfl⟩)
  · rw [h D hD, mul_zero, zero_smul]
    exact Submodule.zero_mem _

lemma InW_mul (N : ℕ) (e : Finset (Fin N)) (M M' : MOp N) (h : InW N e M) (h' : InW N e M') :
    InW N e (M * M') := by
  unfold InW at h h' ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, hW, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨W', hW', rfl⟩ := hy
      rw [← pg_append]
      refine Submodule.subset_span ⟨W ++ W', ?_, rfl⟩
      intro c hc
      rcases List.mem_append.mp hc with h1 | h1
      · exact hW c h1
      · exact hW' c h1
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ ha
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [Matrix.add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ ha

lemma InW_mono (N : ℕ) (e e' : Finset (Fin N)) (hee : e ⊆ e') (M : MOp N) (h : InW N e M) :
    InW N e' M := by
  unfold InW at h ⊢
  refine Submodule.span_mono ?_ h
  rintro M ⟨W, hW, rfl⟩
  exact ⟨W, fun c hc => hee (hW c hc), rfl⟩

lemma InAlg_InW (N : ℕ) (e : Finset (Fin N)) (X : MOp N) (h : InAlg e X) : InW N e X := by
  unfold InAlg at h
  refine (Submodule.span_le.mpr ?_) h
  rintro M ⟨C, hC, rfl⟩
  exact InW_Gam N e C hC

lemma partB_supp (n : ℕ) (e : Finset (Fin m)) (τ : TermData m) (U : Finset (Fin (m + n)))
    (X : MOp (m + n)) (hXU : InAlg U X) :
    InAlg (U ∪ e.map (Fin.castAddEmb n)) (app (adjHS (ext n (termSuper e τ))) X) := by
  apply inAlg_of_tr
  intro D hD
  obtain ⟨d, hdD, hdM⟩ := Finset.not_subset.mp hD
  have hmode : modeOf d ∉ U ∪ e.map (Fin.castAddEmb n) := by
    intro h; apply hdM
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
  rw [adj_ext_app, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_eq_zero; intro A _
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_eq_zero; intro B _
  by_cases h : chi (termSuper e τ) A B = 0
  · rw [h, star_zero, zero_smul, Matrix.mul_zero, Matrix.trace_zero]
  · have hAB := chi_term_supp m e τ A B h
    have hsub1 : e.map (Fin.castAddEmb n) ⊆ U ∪ e.map (Fin.castAddEmb n) :=
      Finset.subset_union_right
    have hsub2 : U ⊆ U ∪ e.map (Fin.castAddEmb n) := Finset.subset_union_left
    have hW : InW (m + n) (U ∪ e.map (Fin.castAddEmb n))
        (Gam (m + n) (embedLab m n A) * X * Gam (m + n) (embedLab m n B)) :=
      InW_mul _ _ _ _ (InW_mul _ _ _ _
        (InW_mono _ _ _ hsub1 _ (InW_Gam _ _ _ (embed_sub n e A hAB.1)))
        (InW_mono _ _ _ hsub2 _ (InAlg_InW _ _ _ hXU)))
        (InW_mono _ _ _ hsub1 _ (InW_Gam _ _ _ (embed_sub n e B hAB.2)))
    rw [Matrix.mul_smul, Matrix.trace_smul, tr_Gam_InW (m + n) _ D d hdD hmode _ hW, smul_zero]


lemma sum_append {n : ℕ} {β : Type*} [AddCommMonoid β] (F : Fock (m + n) → β) :
    ∑ u, F u = ∑ i : Fock m, ∑ c : Fock n, F (Fin.append i c) := by
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  rfl

/-- the `(a,b)` block of an operator on `m+n` modes -/
def blk {n : ℕ} (X : MOp (m + n)) (a b : Fock n) : MOp m :=
  fun i j => X (Fin.append i a) (Fin.append j b)

lemma GeN_app (n : ℕ) (A : Lab m) (i i' : Fock m) (a a' : Fock n) :
    Gam (m + n) (embedLab m n A) (Fin.append i a) (Fin.append i' a') =
      Gam m A i i' * (if a = a' then 1 else 0) := by
  rw [GeN_entry]
  have h1 : (fun k => (Fin.append i a : Fock (m + n)) (Fin.castAdd n k)) = i :=
    funext (Fin.append_left i a)
  have h2 : (fun k => (Fin.append i' a' : Fock (m + n)) (Fin.castAdd n k)) = i' :=
    funext (Fin.append_left i' a')
  have h3 : (fun k => (Fin.append i a : Fock (m + n)) (Fin.natAdd m k)) = a :=
    funext (Fin.append_right i a)
  have h4 : (fun k => (Fin.append i' a' : Fock (m + n)) (Fin.natAdd m k)) = a' :=
    funext (Fin.append_right i' a')
  rw [h1, h2, h3, h4]

lemma triple_app (n : ℕ) (A B : Lab m) (X : MOp (m + n)) (i j : Fock m) (a b : Fock n) :
    (Gam (m + n) (embedLab m n A) * X * Gam (m + n) (embedLab m n B)) (Fin.append i a)
      (Fin.append j b) = (Gam m A * blk X a b * Gam m B) i j := by
  simp only [Matrix.mul_apply]
  simp only [sum_append, GeN_app]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, blk]


lemma adjext_blk (n : ℕ) (K : SOp m) (X : MOp (m + n)) (i j : Fock m) (a b : Fock n) :
    app (adjHS (ext n K)) X (Fin.append i a) (Fin.append j b) = app (adjHS K) (blk X a b) i j := by
  rw [adj_ext_app, adj_app]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, triple_app]

lemma sum4 {n : ℕ} (F : Fock m → Fock n → Fock m → Fock n → ℝ) :
    ∑ i, ∑ a, ∑ j, ∑ b, F i a j b = ∑ a, ∑ b, ∑ i, ∑ j, F i a j b := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  have : ∀ i, ∑ j, ∑ b, F i a j b = ∑ b, ∑ j, F i a j b := fun i => Finset.sum_comm
  simp only [this]
  exact Finset.sum_comm

lemma hs_ext_sq (n : ℕ) (K : SOp m) (X : MOp (m + n)) :
    hsNorm (app (adjHS (ext n K)) X) ^ 2 =
      ∑ a : Fock n, ∑ b : Fock n, hsNorm (app (adjHS K) (blk X a b)) ^ 2 := by
  rw [hs_sq]
  simp only [sum_append, adjext_blk]
  rw [sum4]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [hs_sq]

lemma hs_blk_sq (n : ℕ) (X : MOp (m + n)) :
    hsNorm X ^ 2 = ∑ a : Fock n, ∑ b : Fock n, hsNorm (blk X a b) ^ 2 := by
  rw [hs_sq]
  simp only [sum_append]
  rw [sum4]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [hs_sq]
  rfl

lemma partB_norm (n : ℕ) (K : SOp m) (X : MOp (m + n)) :
    hsNorm (app (adjHS (ext n K)) X) ≤ norm22 (adjHS K) * hsNorm X := by
  have h2 : hsNorm (app (adjHS (ext n K)) X) ^ 2 ≤ (norm22 (adjHS K) * hsNorm X) ^ 2 := by
    rw [hs_ext_sq, mul_pow, hs_blk_sq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro b _
    have := norm22_bound m (adjHS K) (blk X a b)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hs_nonneg _ _) this 2
  have hnn : 0 ≤ norm22 (adjHS K) * hsNorm X := mul_nonneg (norm22_nonneg _ _) (hs_nonneg _ _)
  exact le_of_pow_le_pow_left₀ two_ne_zero hnn h2

end F2

namespace C2

open Maj F2

variable {m : ℕ}

lemma app_hamSuper' (H X : MOp m) : app (hamSuper H) X = (-Complex.I) • (H * X - X * H) := by
  unfold hamSuper
  rw [app_smul, app_sub, app_lr, app_lr, Matrix.mul_one, Matrix.one_mul]

lemma twist1 (e : Finset (Fin m)) (τ : TermData m) (X : MOp m) :
    app (termTwist e τ 1) X = app (termSuper e τ) (X * parityOp m) * parityOp m := by
  have hpp : ∀ Y : MOp m, Y * parityOp m * parityOp m = Y := by
    intro Y; rw [Matrix.mul_assoc, parOp_sq, Matrix.mul_one]
  unfold termSuper termTwist
  rw [app_add, app_add, Matrix.add_mul, app_hamSuper', app_hamSuper', app_sum, app_sum,
    Finset.sum_mul]
  congr 1
  · rw [Matrix.smul_mul, Matrix.sub_mul]
    congr 2
    · rw [← Matrix.mul_assoc, hpp]
    · rw [Matrix.mul_assoc X (parityOp m), par_comm_H, ← Matrix.mul_assoc, hpp]
  · apply Finset.sum_congr rfl; intro p _
    rw [app_sum, app_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro A hA
    rw [app_sum, app_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro B hB
    have hAp := (Iep_sub m e p.val A hA).2
    have hBp := (Iep_sub m e p.val B hB).2
    rw [app_smul, app_smul, Matrix.smul_mul, app_sub, app_sub, app_smul, app_smul, app_smul,
      app_smul, app_add, app_add, app_lr, app_lr, app_lr, app_lr, app_lr, app_lr]
    have h1 : Gam m A * (X * parityOp m) * Gam m B * parityOp m =
        ((-1 : ℂ) ^ (p.val * 1)) • (Gam m A * X * Gam m B) := by
      have := par_conj_Gam m B
      calc Gam m A * (X * parityOp m) * Gam m B * parityOp m =
          Gam m A * X * (parityOp m * Gam m B * parityOp m) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [this, Matrix.mul_smul, mul_one]
          congr 1
          rw [neg_one_pow_eq_pow_mod_two (R := ℂ), neg_one_pow_eq_pow_mod_two (R := ℂ) (n := p.val)]
          congr 1
          rw [← hBp, par, Nat.mod_mod]
    have h2 : X * parityOp m * (Gam m B * Gam m A) * parityOp m = X * (Gam m B * Gam m A) := by
      rw [Matrix.mul_assoc X, par_comm_GG m A B (by rw [hAp, hBp]), ← Matrix.mul_assoc, hpp]
    have h3 : Gam m B * Gam m A * (X * parityOp m) * 1 * parityOp m = Gam m B * Gam m A * X * 1 := by
      rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, hpp]
    have h4 : 1 * (X * parityOp m) * (Gam m B * Gam m A) * parityOp m =
        1 * X * (Gam m B * Gam m A) := by
      rw [Matrix.one_mul, Matrix.one_mul, h2]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, h3, h4, h1]
    simp only [mul_zero, pow_zero, one_smul]


lemma sum4_rev {α : Type*} [Fintype α] (f : α → α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))

lemma adj_trace {N : ℕ} (L : SOp N) (Y Z : MOp N) :
    (Yᴴ * app L Z).trace = ((app (adjHS L) Y)ᴴ * Z).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, app,
    applySuper, adjHS, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [sum4_rev]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  ring

lemma hs_cs {N : ℕ} (Y Z : MOp N) : ‖(Yᴴ * Z).trace‖ ≤ hsNorm Y * hsNorm Z := by
  have h1 : ‖(Yᴴ * Z).trace‖ ≤ ∑ p : Fock N × Fock N, ‖Y p.1 p.2‖ * ‖Z p.1 p.2‖ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine le_trans (norm_sum_le _ _) ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_le_sum; intro i _
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro j _
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fock N × Fock N))
    (fun p => ‖Y p.1 p.2‖) (fun p => ‖Z p.1 p.2‖)
  have hY : ∑ p : Fock N × Fock N, ‖Y p.1 p.2‖ ^ 2 = hsNorm Y ^ 2 := by
    rw [hs_sq, Fintype.sum_prod_type]
  have hZ : ∑ p : Fock N × Fock N, ‖Z p.1 p.2‖ ^ 2 = hsNorm Z ^ 2 := by
    rw [hs_sq, Fintype.sum_prod_type]
  rw [hY, hZ, ← mul_pow] at h2
  have h3 : ∑ p : Fock N × Fock N, ‖Y p.1 p.2‖ * ‖Z p.1 p.2‖ ≤ hsNorm Y * hsNorm Z :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (hs_nonneg _ _) (hs_nonneg _ _)) h2
  linarith

lemma hs_unitary {N : ℕ} (U : MOp N) (hU : Uᴴ * U = 1) : hsNorm U ^ 2 = 2 ^ N := by
  rw [hs_sq]
  have h : ∀ j : Fock N, ∑ i : Fock N, ‖U i j‖ ^ 2 = 1 := by
    intro j
    have := congrFun (congrFun hU j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
    have e : ∑ i, (star (U i j) * U i j) = ∑ i, ((‖U i j‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl; intro i _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
    rw [e] at this
    exact_mod_cast this
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ => h j)]
  simp [card_fock]

lemma bilin_bound {N : ℕ} (L : SOp N) (c : ℝ) (hc : 0 ≤ c)
    (hL : ∀ Y : MOp N, hsNorm (app (adjHS L) Y) ≤ c * hsNorm Y) (A B : MOp N)
    (hA : A * Aᴴ = 1) (hB : Bᴴ * B = 1) : ‖(A * app L B).trace‖ ≤ c * 2 ^ N := by
  have e : A * app L B = (Aᴴ)ᴴ * app L B := by rw [Matrix.conjTranspose_conjTranspose]
  rw [e, adj_trace]
  refine le_trans (hs_cs _ _) ?_
  have hA' : (Aᴴ)ᴴ * Aᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, hA]
  have h1 := hs_unitary Aᴴ hA'
  have h2 := hs_unitary B hB
  have hnA := hs_nonneg N Aᴴ
  have hnB := hs_nonneg N B
  calc hsNorm (app (adjHS L) Aᴴ) * hsNorm B ≤ (c * hsNorm Aᴴ) * hsNorm B :=
        mul_le_mul_of_nonneg_right (hL _) hnB
    _ = c * (hsNorm Aᴴ * hsNorm B) := by ring
    _ = c * 2 ^ N := by
        congr 1
        have : (hsNorm Aᴴ * hsNorm B) ^ 2 = (2 ^ N) ^ 2 := by
          rw [mul_pow, h1, h2, ← pow_two]
        have hp : (0 : ℝ) ≤ 2 ^ N := by positivity
        nlinarith [sq_nonneg (hsNorm Aᴴ * hsNorm B - 2 ^ N), mul_nonneg hnA hnB,
          sq_nonneg (hsNorm Aᴴ * hsNorm B + 2 ^ N)]


lemma par_herm' : (parityOp m)ᴴ = parityOp m := by
  unfold parityOp FermiCap.Gaussian.parity
  rw [ps_conjTranspose]
  simp only [Z_herm]

lemma gam_herm' (a : Fin (2 * m)) : (gam m a)ᴴ = gam m a := maj_herm m a

lemma gam_sq' (a : Fin (2 * m)) : gam m a * gam m a = 1 := maj_sq m a

lemma Omark_herm (a b : Fin (2 * m)) (hab : a ≠ b) : (Omark a b)ᴴ = Omark a b := by
  unfold Omark
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, gam_herm', gam_herm', Complex.star_def,
    Complex.conj_I]
  have := maj_anti m b a (Ne.symm hab)
  rw [gam_eq_maj, gam_eq_maj, this, smul_neg, ← neg_smul, neg_neg]

lemma Omark_sq (a b : Fin (2 * m)) (hab : a ≠ b) : Omark a b * Omark a b = 1 := by
  unfold Omark
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have e : gam m a * gam m b * (gam m a * gam m b) = -1 := by
    have h1 := maj_anti m b a (Ne.symm hab)
    calc gam m a * gam m b * (gam m a * gam m b) = gam m a * (gam m b * gam m a) * gam m b := by
          simp only [Matrix.mul_assoc]
      _ = -1 := by
          rw [gam_eq_maj, gam_eq_maj, h1, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
            maj_sq, Matrix.one_mul, maj_sq]
  rw [e, smul_neg, neg_smul, one_smul, neg_neg]

lemma term_s (L : SOp m) (a b : Fin (2 * m)) (hab : a ≠ b) :
    ‖sPair L a b‖ ≤ norm22 (adjHS L) := by
  unfold sPair
  have hO1 : Omark a b * (Omark a b)ᴴ = 1 := by rw [Omark_herm a b hab, Omark_sq a b hab]
  have hO2 : (Omark a b)ᴴ * Omark a b = 1 := by rw [Omark_herm a b hab, Omark_sq a b hab]
  have h := bilin_bound L (norm22 (adjHS L)) (norm22_nonneg m _) (fun Y => norm22_bound m _ Y)
    (Omark a b) (Omark a b) hO1 hO2
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_two]
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [inv_mul_le_iff₀ h2]
  linarith

/-- the contribution of one twisted term to a marker scalar -/
noncomputable def cb (e : Finset (Fin m)) (τ : TermData m) (a : Fin (2 * m)) : ℂ :=
  ((2 : ℂ) ^ m)⁻¹ * (gam m a * app (termTwist e τ 1) (gam m a)).trace

lemma term_b (e : Finset (Fin m)) (τ : TermData m) (a : Fin (2 * m)) :
    ‖cb e τ a‖ ≤ norm22 (adjHS (termSuper e τ)) := by
  unfold cb
  rw [twist1]
  have e1 : (gam m a * (app (termSuper e τ) (gam m a * parityOp m) * parityOp m)).trace =
      (parityOp m * gam m a * app (termSuper e τ) (gam m a * parityOp m)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [e1]
  have hA : parityOp m * gam m a * (parityOp m * gam m a)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, gam_herm', par_herm']
    calc parityOp m * gam m a * (gam m a * parityOp m) =
        parityOp m * (gam m a * gam m a) * parityOp m := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [gam_sq', Matrix.mul_one, parOp_sq]
  have hB : (gam m a * parityOp m)ᴴ * (gam m a * parityOp m) = 1 := by
    rw [Matrix.conjTranspose_mul, gam_herm', par_herm']
    calc parityOp m * gam m a * (gam m a * parityOp m) =
        parityOp m * (gam m a * gam m a) * parityOp m := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [gam_sq', Matrix.mul_one, parOp_sq]
  have h := bilin_bound (termSuper e τ) (norm22 (adjHS (termSuper e τ))) (norm22_nonneg m _)
    (fun Y => norm22_bound m _ Y) _ _ hA hB
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_two]
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [inv_mul_le_iff₀ h2]
  linarith

lemma Jint_unitary (a : Fin (2 * m)) (C : Lab m) :
    Jint a C * (Jint a C)ᴴ = 1 ∧ (Jint a C)ᴴ * Jint a C = 1 := by
  unfold Jint
  split_ifs
  · rw [Gam_herm, Gam_sq]; exact ⟨rfl, rfl⟩
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Gam_herm, gam_herm', Complex.star_def,
      Complex.conj_I]
    constructor
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have : Gam m C * gam m a * (gam m a * Gam m C) = 1 := by
        calc Gam m C * gam m a * (gam m a * Gam m C) = Gam m C * (gam m a * gam m a) * Gam m C := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [gam_sq', Matrix.mul_one, Gam_sq]
      rw [this]; simp
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have : gam m a * Gam m C * (Gam m C * gam m a) = 1 := by
        calc gam m a * Gam m C * (Gam m C * gam m a) = gam m a * (Gam m C * Gam m C) * gam m a := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Gam_sq, Matrix.mul_one, gam_sq']
      rw [this]; simp

lemma term_LI (L : SOp m) (a : Fin (2 * m)) (C D : Lab m) :
    ‖LamInt L a C D‖ ≤ norm22 (adjHS L) := by
  unfold LamInt
  have h := bilin_bound L (norm22 (adjHS L)) (norm22_nonneg m _) (fun Y => norm22_bound m _ Y)
    (Jint a C) (Jint a D) (Jint_unitary a C).1 (Jint_unitary a D).2
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_two]
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [inv_mul_le_iff₀ h2]
  linarith

lemma Jeta_unitary (C : Lab m) :
    Jeta C * (Jeta C)ᴴ = 1 ∧ (Jeta C)ᴴ * Jeta C = 1 := by
  unfold Jeta
  split_ifs
  · rw [Gam_herm, Gam_sq]; exact ⟨rfl, rfl⟩
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Gam_herm, gam_herm', Complex.star_def,
      Complex.conj_I]
    constructor
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have : Gam (m + 1) (embedLab m 1 C) * gam (m + 1) (etaLab m) *
          (gam (m + 1) (etaLab m) * Gam (m + 1) (embedLab m 1 C)) = 1 := by
        calc _ = Gam (m + 1) (embedLab m 1 C) * (gam (m + 1) (etaLab m) * gam (m + 1) (etaLab m)) *
              Gam (m + 1) (embedLab m 1 C) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [gam_sq', Matrix.mul_one, Gam_sq]
      rw [this]; simp
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have : gam (m + 1) (etaLab m) * Gam (m + 1) (embedLab m 1 C) *
          (Gam (m + 1) (embedLab m 1 C) * gam (m + 1) (etaLab m)) = 1 := by
        calc _ = gam (m + 1) (etaLab m) * (Gam (m + 1) (embedLab m 1 C) * Gam (m + 1) (embedLab m 1 C)) *
              gam (m + 1) (etaLab m) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Gam_sq, Matrix.mul_one, gam_sq']
      rw [this]; simp

lemma term_LE (L : SOp m) (C D : Lab m) : ‖Lam L C D‖ ≤ norm22 (adjHS L) := by
  unfold Lam
  have h := bilin_bound (ext 1 L) (norm22 (adjHS L)) (norm22_nonneg m _)
    (fun Y => partB_norm 1 L Y) (Jeta C) (Jeta D) (Jeta_unitary C).1 (Jeta_unitary D).2
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_two]
  have h2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  rw [inv_mul_le_iff₀ h2]
  linarith


/-- the zero local term data -/
def zeroTD : TermData m := ⟨fun _ => 0, fun _ _ _ => 0⟩

lemma termSuper_zeroTD (e : Finset (Fin m)) : termSuper e (zeroTD : TermData m) = 0 := by
  unfold termSuper termTwist termHam hamSuper zeroTD
  simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero, add_zero]
  ext ⟨i, j⟩ ⟨r, s⟩
  simp [lr, leftRight]

/-- remove all terms meeting both `U` and `V` -/
def cut (D : Decomp m) (U V : Finset (Fin m)) : Decomp m :=
  fun e => if ¬ Disjoint e U ∧ ¬ Disjoint e V then zeroTD else D e

lemma cut_apply (D : Decomp m) (U V : Finset (Fin m)) (e : Finset (Fin m)) :
    cut D U V e = if ¬ Disjoint e U ∧ ¬ Disjoint e V then zeroTD else D e := rfl

lemma cut_term (D : Decomp m) (U V : Finset (Fin m)) (e : Finset (Fin m)) :
    (cut D U V).term e = if ¬ Disjoint e U ∧ ¬ Disjoint e V then 0 else D.term e := by
  show termSuper e (cut D U V e) = _
  by_cases h : ¬ Disjoint e U ∧ ¬ Disjoint e V
  · rw [if_pos h, cut_apply, if_pos h]; exact termSuper_zeroTD e
  · rw [if_neg h, cut_apply, if_neg h]; rfl

lemma cut_witness (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (U V : Finset (Fin m)) :
    IsWitness k (cut D U V) := by
  refine ⟨fun e he => ?_, fun e => ?_⟩
  · rw [cut_term]; split_ifs
    · rfl
    · exact hD.1 e he
  · rw [cut_apply]
    split_ifs
    · intro p
      have h0 : (Matrix.of fun (A B : Iep e p.val) => (zeroTD : TermData m).K p A.1 B.1) = 0 := by
        ext A B; simp [zeroTD]
      rw [h0]
      exact Matrix.PosSemidef.zero
    · exact hD.2 e

lemma cut_sep (D : Decomp m) (U V : Finset (Fin m)) : TermwiseSep (cut D U V) U V := by
  intro e he
  rw [cut_term] at he
  by_contra h
  push_neg at h
  rw [if_pos ⟨h.1, h.2⟩] at he
  exact he rfl

/-- the set of terms meeting both regions -/
def both (U V : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun e : Finset (Fin m) => ¬ Disjoint e U ∧ ¬ Disjoint e V)

lemma gen_cut (D : Decomp m) (U V : Finset (Fin m)) :
    gen D = gen (cut D U V) + ∑ e ∈ both U V, D.term e := by
  unfold gen both
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e : Finset (Fin m) => ¬ Disjoint e U ∧ ¬ Disjoint e V) (fun e => D.term e)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e : Finset (Fin m) => ¬ Disjoint e U ∧ ¬ Disjoint e V) (fun e => (cut D U V).term e)]
  have h1 : ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin m) => ¬ Disjoint e U ∧ ¬ Disjoint e V),
      (cut D U V).term e = 0 := by
    apply Finset.sum_eq_zero; intro e he
    rw [cut_term, if_pos (Finset.mem_filter.1 he).2]
  have h2 : ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin m) => ¬ (¬ Disjoint e U ∧ ¬ Disjoint e V)),
      (cut D U V).term e = ∑ e ∈ Finset.univ.filter
        (fun e : Finset (Fin m) => ¬ (¬ Disjoint e U ∧ ¬ Disjoint e V)), D.term e := by
    apply Finset.sum_congr rfl; intro e he
    rw [cut_term, if_neg (Finset.mem_filter.1 he).2]
  rw [h1, h2, zero_add, add_comm]

lemma Ktwist_cut (D : Decomp m) (U V X : Finset (Fin m))
    (hX : ∀ e, ¬ Disjoint e U ∧ ¬ Disjoint e V → ¬ Disjoint e X) :
    Ktwist D X 1 = Ktwist (cut D U V) X 1 +
      ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), termTwist e (D e) 1 := by
  unfold Ktwist
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun e : Finset (Fin m) => D.term e ≠ 0 ∧ ¬ Disjoint e X))
    (fun e : Finset (Fin m) => ¬ Disjoint e U ∧ ¬ Disjoint e V)]
  have hS1 : (Finset.univ.filter (fun e : Finset (Fin m) => D.term e ≠ 0 ∧ ¬ Disjoint e X)).filter
      (fun e : Finset (Fin m) => ¬ (¬ Disjoint e U ∧ ¬ Disjoint e V)) =
      Finset.univ.filter (fun e : Finset (Fin m) => (cut D U V).term e ≠ 0 ∧ ¬ Disjoint e X) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cut_term]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [if_neg h3]; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : ¬ Disjoint e U ∧ ¬ Disjoint e V
      · rw [if_pos h3] at h1; exact absurd rfl h1
      · rw [if_neg h3] at h1; exact ⟨⟨h1, h2⟩, h3⟩
  have hS2 : (Finset.univ.filter (fun e : Finset (Fin m) => D.term e ≠ 0 ∧ ¬ Disjoint e X)).filter
      (fun e : Finset (Fin m) => ¬ Disjoint e U ∧ ¬ Disjoint e V) =
      (both U V).filter (fun e => D.term e ≠ 0) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, both]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
    · rintro ⟨h3, h1⟩; exact ⟨⟨h1, hX e h3⟩, h3⟩
  have hA : ∑ e ∈ (Finset.univ.filter (fun e : Finset (Fin m) => D.term e ≠ 0 ∧ ¬ Disjoint e X)).filter
      (fun e : Finset (Fin m) => ¬ (¬ Disjoint e U ∧ ¬ Disjoint e V)), termTwist e (D e) 1 =
      ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin m) => (cut D U V).term e ≠ 0 ∧ ¬ Disjoint e X),
        termTwist e (cut D U V e) 1 := by
    rw [hS1]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_filter, cut_term] at he
    have h3 : ¬ (¬ Disjoint e U ∧ ¬ Disjoint e V) := by
      intro h; rw [if_pos h] at he; exact he.2.1 rfl
    rw [cut_apply, if_neg h3]
  rw [hA, hS2, add_comm]

lemma bMarker_cut (D : Decomp m) (U V : Finset (Fin m)) (a : Fin (2 * m))
    (hX : ∀ e, ¬ Disjoint e U ∧ ¬ Disjoint e V → ¬ Disjoint e {modeOf a}) :
    bMarker D a = bMarker (cut D U V) a +
      ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a := by
  unfold bMarker cb
  rw [Ktwist_cut D U V {modeOf a} hX, app_add, app_sum, Matrix.mul_add, Matrix.trace_add, mul_add,
    Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]

lemma sPair_add (L1 L2 : SOp m) (a b : Fin (2 * m)) :
    sPair (L1 + L2) a b = sPair L1 a b + sPair L2 a b := by
  unfold sPair; rw [app_add, Matrix.mul_add, Matrix.trace_add, mul_add]

lemma sPair_sum {ι : Type*} (s : Finset ι) (L : ι → SOp m) (a b : Fin (2 * m)) :
    sPair (∑ i ∈ s, L i) a b = ∑ i ∈ s, sPair (L i) a b := by
  unfold sPair; rw [app_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]

lemma LamInt_add (L1 L2 : SOp m) (a : Fin (2 * m)) (C D : Lab m) :
    LamInt (L1 + L2) a C D = LamInt L1 a C D + LamInt L2 a C D := by
  unfold LamInt; rw [app_add, Matrix.mul_add, Matrix.trace_add, mul_add]

lemma LamInt_sum {ι : Type*} (s : Finset ι) (L : ι → SOp m) (a : Fin (2 * m)) (C D : Lab m) :
    LamInt (∑ i ∈ s, L i) a C D = ∑ i ∈ s, LamInt (L i) a C D := by
  unfold LamInt; rw [app_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]

lemma ext1_add' (L1 L2 : SOp m) : ext 1 (L1 + L2) = ext 1 L1 + ext 1 L2 := by
  unfold ext
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro A _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro B _
  rw [chi_add, add_smul]

lemma ext1_sum' {ι : Type*} (s : Finset ι) (L : ι → SOp m) :
    ext 1 (∑ i ∈ s, L i) = ∑ i ∈ s, ext 1 (L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold ext
    simp [chi_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ext1_add', ih]

lemma Lam_add (L1 L2 : SOp m) (C D : Lab m) : Lam (L1 + L2) C D = Lam L1 C D + Lam L2 C D := by
  unfold Lam; rw [ext1_add', app_add, Matrix.mul_add, Matrix.trace_add, mul_add]

lemma Lam_sum {ι : Type*} (s : Finset ι) (L : ι → SOp m) (C D : Lab m) :
    Lam (∑ i ∈ s, L i) C D = ∑ i ∈ s, Lam (L i) C D := by
  unfold Lam; rw [ext1_sum', app_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]


lemma tau_eq (D : Decomp m) (U V : Finset (Fin m)) :
    tauStr D U V = ∑ e ∈ both U V, ellTerm D e := rfl

lemma ell_nonneg (D : Decomp m) (e : Finset (Fin m)) : 0 ≤ ellTerm D e := norm22_nonneg m _

lemma sum_bf_le (D : Decomp m) (U V : Finset (Fin m)) :
    ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), ellTerm D e ≤ ∑ e ∈ both U V, ellTerm D e :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => ell_nonneg D e)

lemma part_i (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (a b : Fin (2 * m))
    (hab : modeOf a ≠ modeOf b) :
    ‖sPair (gen D) a b - bMarker D a - bMarker D b‖ ≤
      3 * tauStr D {modeOf a} {modeOf b} := by
  have hab' : a ≠ b := fun h => hab (by rw [h])
  set U : Finset (Fin m) := {modeOf a}
  set V : Finset (Fin m) := {modeOf b}
  have h58 := (FermiLindbladLearn.proposition_5_8 (cut D U V) (cut_witness k D hD U V)).1 a b hab
    (cut_sep D U V)
  rw [gen_cut D U V, sPair_add, sPair_sum, bMarker_cut D U V a (fun e h => h.1),
    bMarker_cut D U V b (fun e h => h.2), h58]
  have e1 : bMarker (cut D U V) a + bMarker (cut D U V) b + ∑ e ∈ both U V, sPair (D.term e) a b -
      (bMarker (cut D U V) a + ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a) -
      (bMarker (cut D U V) b + ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) b) =
      ∑ e ∈ both U V, sPair (D.term e) a b -
        ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a -
        ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) b := by ring
  rw [e1, tau_eq]
  have b1 : ‖∑ e ∈ both U V, sPair (D.term e) a b‖ ≤ ∑ e ∈ both U V, ellTerm D e :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun e _ => term_s _ a b hab'))
  have b2 : ‖∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a‖ ≤
      ∑ e ∈ both U V, ellTerm D e :=
    le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum (fun e _ => term_b e (D e) a))
      (sum_bf_le D U V))
  have b3 : ‖∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) b‖ ≤
      ∑ e ∈ both U V, ellTerm D e :=
    le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum (fun e _ => term_b e (D e) b))
      (sum_bf_le D U V))
  calc _ ≤ ‖∑ e ∈ both U V, sPair (D.term e) a b -
        ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a‖ +
        ‖∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) b‖ := norm_sub_le _ _
    _ ≤ (‖∑ e ∈ both U V, sPair (D.term e) a b‖ +
        ‖∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a‖) +
        ‖∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) b‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ _ := by linarith

lemma oddDiag_norm (C D : Lab m) : ‖oddDiag C D‖ ≤ 1 := by
  unfold oddDiag; split_ifs <;> simp

lemma part_ii (k : ℕ) (D : Decomp m) (hD : IsWitness k D) (S : Finset (Fin m)) (a : Fin (2 * m))
    (ha : modeOf a ∉ S) (C : Lab m) (hC : C ⊆ Mset S) (D' : Lab m) (hD' : D' ⊆ Mset S) :
    ‖LamInt (gen D) a C D' - Lam (gen D) C D' - oddDiag C D' * bMarker D a‖ ≤
      3 * tauStr D S {modeOf a} := by
  set U := S
  set V : Finset (Fin m) := {modeOf a}
  have h59 := (FermiLindbladLearn.theorem_5_9 (cut D U V) (cut_witness k D hD U V) S a ha
    (cut_sep D U V) C hC D' hD').1
  rw [gen_cut D U V, LamInt_add, LamInt_sum, Lam_add, Lam_sum, bMarker_cut D U V a (fun e h => h.2),
    h59]
  have e1 : Lam (gen (cut D U V)) C D' + oddDiag C D' * bMarker (cut D U V) a +
      ∑ e ∈ both U V, LamInt (D.term e) a C D' -
      (Lam (gen (cut D U V)) C D' + ∑ e ∈ both U V, Lam (D.term e) C D') -
      oddDiag C D' * (bMarker (cut D U V) a +
        ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a) =
      ∑ e ∈ both U V, LamInt (D.term e) a C D' - ∑ e ∈ both U V, Lam (D.term e) C D' -
        oddDiag C D' * ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a := by ring
  rw [e1, tau_eq]
  have b1 : ‖∑ e ∈ both U V, LamInt (D.term e) a C D'‖ ≤ ∑ e ∈ both U V, ellTerm D e :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun e _ => term_LI _ a C D'))
  have b2 : ‖∑ e ∈ both U V, Lam (D.term e) C D'‖ ≤ ∑ e ∈ both U V, ellTerm D e :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun e _ => term_LE _ C D'))
  have b3 : ‖oddDiag C D' * ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a‖ ≤
      ∑ e ∈ both U V, ellTerm D e := by
    rw [norm_mul]
    have := le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum (fun e _ => term_b e (D e) a))
      (sum_bf_le D U V))
    have h0 := oddDiag_norm C D'
    have hs : 0 ≤ ‖∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a‖ := norm_nonneg _
    nlinarith
  calc _ ≤ ‖∑ e ∈ both U V, LamInt (D.term e) a C D' - ∑ e ∈ both U V, Lam (D.term e) C D'‖ +
        ‖oddDiag C D' * ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a‖ :=
        norm_sub_le _ _
    _ ≤ (‖∑ e ∈ both U V, LamInt (D.term e) a C D'‖ + ‖∑ e ∈ both U V, Lam (D.term e) C D'‖) +
        ‖oddDiag C D' * ∑ e ∈ (both U V).filter (fun e => D.term e ≠ 0), cb e (D e) a‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ _ := by linarith


lemma tau_le (G : SimpleGraph (Fin m)) (D : Decomp m) (abar μ : ℝ) (hE : ExpTail G D abar μ)
    (L : ℕ) (U : Finset (Fin m)) (v : Fin m) (hL : ∀ u ∈ U, (L : ℕ∞) ≤ G.edist u v) :
    tauStr D U {v} ≤ abar * Real.exp (-μ * L) := by
  rw [tau_eq]
  refine le_trans ?_ (hE L v)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    simp only [both, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨u, hue, huU⟩ := Finset.not_disjoint_iff.1 he.1
    obtain ⟨v', hve, hv'⟩ := Finset.not_disjoint_iff.1 he.2
    rw [Finset.mem_singleton] at hv'
    subst hv'
    exact ⟨hve, u, hue, v', hve, hL u huU⟩
  · intro e _ _; exact ell_nonneg D e

lemma setE_le (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) (x : Fin m) (L : ℕ)
    (h : (L : ℕ∞) ≤ setEDist G S {x}) : ∀ u ∈ S, (L : ℕ∞) ≤ G.edist u x := by
  intro u hu
  unfold setEDist at h
  refine le_trans h (le_trans (iInf₂_le u hu) ?_)
  exact iInf₂_le x (Finset.mem_singleton_self x)

lemma tB0 (sh : Fin 3 → Fin 3 → ℂ) : tripletB sh 0 = (sh 0 1 + sh 0 2 - sh 1 2) / 2 := by
  unfold tripletB; rw [if_pos rfl]

lemma tB1 (sh : Fin 3 → Fin 3 → ℂ) : tripletB sh 1 = (sh 0 1 + sh 1 2 - sh 0 2) / 2 := by
  unfold tripletB; rw [if_neg (by decide), if_pos rfl]

lemma tB2 (sh : Fin 3 → Fin 3 → ℂ) : tripletB sh 2 = (sh 0 2 + sh 1 2 - sh 0 1) / 2 := by
  unfold tripletB; rw [if_neg (by decide), if_neg (by decide)]

lemma tripletB_err (sh s : Fin 3 → Fin 3 → ℂ) (b : Fin 3 → ℂ) (εL T : ℝ)
    (hsh : ∀ i j : Fin 3, i < j → ‖sh i j - s i j‖ ≤ εL)
    (hs : ∀ i j : Fin 3, i < j → ‖s i j - b i - b j‖ ≤ 3 * T) (i : Fin 3) :
    ‖tripletB sh i - b i‖ ≤ (3 / 2) * εL + (9 / 2) * T := by
  have h01 := hsh 0 1 (by decide)
  have h02 := hsh 0 2 (by decide)
  have h12 := hsh 1 2 (by decide)
  have d01 := hs 0 1 (by decide)
  have d02 := hs 0 2 (by decide)
  have d12 := hs 1 2 (by decide)
  have key : ∀ (x y z : ℂ) (cx cy cz : ℂ), ‖x‖ ≤ εL → ‖y‖ ≤ εL → ‖z‖ ≤ εL →
      ‖cx‖ ≤ 3 * T → ‖cy‖ ≤ 3 * T → ‖cz‖ ≤ 3 * T →
      ‖(x + y - z + (cx + cy - cz)) / 2‖ ≤ (3 / 2) * εL + (9 / 2) * T := by
    intro x y z cx cy cz hx hy hz hcx hcy hcz
    rw [norm_div, Complex.norm_two]
    have := norm_add_le (x + y - z) (cx + cy - cz)
    have h1 : ‖x + y - z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
      refine le_trans (norm_sub_le _ _) ?_
      linarith [norm_add_le x y]
    have h2 : ‖cx + cy - cz‖ ≤ ‖cx‖ + ‖cy‖ + ‖cz‖ := by
      refine le_trans (norm_sub_le _ _) ?_
      linarith [norm_add_le cx cy]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  fin_cases i
  · have e : tripletB sh 0 - b 0 = ((sh 0 1 - s 0 1) + (sh 0 2 - s 0 2) - (sh 1 2 - s 1 2) +
        ((s 0 1 - b 0 - b 1) + (s 0 2 - b 0 - b 2) - (s 1 2 - b 1 - b 2))) / 2 := by
      rw [tB0]; ring
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e]; exact key _ _ _ _ _ _ h01 h02 h12 d01 d02 d12
  · have e : tripletB sh 1 - b 1 = ((sh 0 1 - s 0 1) + (sh 1 2 - s 1 2) - (sh 0 2 - s 0 2) +
        ((s 0 1 - b 0 - b 1) + (s 1 2 - b 1 - b 2) - (s 0 2 - b 0 - b 2))) / 2 := by
      rw [tB1]; ring
    simp only [Fin.mk_one, Fin.isValue]
    rw [e]; exact key _ _ _ _ _ _ h01 h12 h02 d01 d12 d02
  · have e : tripletB sh 2 - b 2 = ((sh 0 2 - s 0 2) + (sh 1 2 - s 1 2) - (sh 0 1 - s 0 1) +
        ((s 0 2 - b 0 - b 2) + (s 1 2 - b 1 - b 2) - (s 0 1 - b 0 - b 1))) / 2 := by
      rw [tB2]; ring
    simp only [Fin.reduceFinMk, Fin.isValue]
    rw [e]; exact key _ _ _ _ _ _ h02 h12 h01 d02 d12 d01

end C2

open Maj F2 in
theorem solC2 (k : ℕ) (hk : 1 ≤ k) :
    (∀ {m : ℕ} (D : Decomp m), IsWitness k D → ∀ (S : Finset (Fin m)) (a : Fin 3 → Fin (2 * m)),
      S.Nonempty → S.card ≤ k → Function.Injective (fun i => modeOf (a i)) →
      (∀ i, modeOf (a i) ∉ S) →
      (∀ i j : Fin 3, i ≠ j →
        ‖sPair (gen D) (a i) (a j) - bMarker D (a i) - bMarker D (a j)‖ ≤
          3 * tauStr D {modeOf (a i)} {modeOf (a j)}) ∧
      ∀ i : Fin 3, ∀ C ⊆ Mset S, ∀ D' ⊆ Mset S,
        ‖LamInt (gen D) (a i) C D' - Lam (gen D) C D' - oddDiag C D' * bMarker D (a i)‖ ≤
          3 * tauStr D S {modeOf (a i)}) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (G : SimpleGraph (Fin m)) (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (X : Finset (Fin m) → Fin 3 → Fin m) (K : ℕ) (col : Finset (Fin m) → Fin K),
      AssumptionC1 G k R L X K col →
      ∀ (S : Finset (Fin m)), IsRegion G k R S → ∀ a : Fin 3 → Fin (2 * m),
      (∀ i, modeOf (a i) = X S i) →
      ∀ (D : Decomp m), IsWitness k D → ∀ abar μ : ℝ, 0 < abar → 0 < μ → ExpTail G D abar μ →
      ∀ (εL : ℝ) (sh : Fin 3 → Fin 3 → ℂ) (Λh : Fin 3 → Lab m → Lab m → ℂ),
        (∀ i j : Fin 3, i < j → ‖sh i j - sPair (gen D) (a i) (a j)‖ ≤ εL) →
        ∀ i : Fin 3, ∀ C' ⊆ Mset S, ∀ D' ⊆ Mset S,
          ‖Λh i C' D' - LamInt (gen D) (a i) C' D'‖ ≤ εL →
          ‖Λh i C' D' - oddDiag C' D' * tripletB sh i - Lam (gen D) C' D'‖ ≤
            C * (εL + abar * Real.exp (-μ * L)) := by
  refine ⟨?_, 8, by norm_num, ?_⟩
  · intro m D hD S a _ _ hinj hS
    refine ⟨fun i j hij => C2.part_i k D hD (a i) (a j) (fun h => hij (hinj h)), ?_⟩
    intro i C hC D' hD'
    exact C2.part_ii k D hD S (a i) (hS i) C hC D' hD'
  · intro m G R L hR hL X K col hC1 S hS a ha D hD abar μ habar hμ hE εL sh Λh hsh i C' hC' D' hD'
      hΛ
    set T := abar * Real.exp (-μ * L) with hTdef
    have hεL : 0 ≤ εL := le_trans (norm_nonneg _) hΛ
    have hT : 0 ≤ T := by positivity
    have hx := fun i => hC1.1 S hS i
    have hnot : ∀ i, modeOf (a i) ∉ S := by
      intro i h
      rw [ha i] at h
      have := C2.setE_le G S (X S i) L (hx i).1 (X S i) h
      rw [SimpleGraph.edist_self] at this
      have : L = 0 := by exact_mod_cast le_antisymm this zero_le
      omega
    have hdist : ∀ i j : Fin 3, i ≠ j → modeOf (a i) ≠ modeOf (a j) := by
      intro i j hij h
      rw [ha i, ha j] at h
      have := (hx i).2 j (Ne.symm hij)
      rw [h, SimpleGraph.edist_self] at this
      have : L = 0 := by exact_mod_cast le_antisymm this zero_le
      omega
    have hτS : tauStr D S {modeOf (a i)} ≤ T := by
      rw [ha i]
      exact C2.tau_le G D abar μ hE L S (X S i) (C2.setE_le G S (X S i) L (hx i).1)
    have hτ : ∀ i j : Fin 3, i < j → tauStr D {modeOf (a i)} {modeOf (a j)} ≤ T := by
      intro i j hij
      rw [ha i, ha j]
      apply C2.tau_le G D abar μ hE L {X S i} (X S j)
      intro u hu
      rw [Finset.mem_singleton] at hu
      subst hu
      exact (hx i).2 j (Ne.symm (ne_of_lt hij))
    have hs : ∀ i j : Fin 3, i < j → ‖sPair (gen D) (a i) (a j) - bMarker D (a i) - bMarker D (a j)‖ ≤
        3 * T := by
      intro i j hij
      exact le_trans (C2.part_i k D hD (a i) (a j) (hdist i j (ne_of_lt hij)))
        (by linarith [hτ i j hij])
    have htb := C2.tripletB_err sh (fun i j => sPair (gen D) (a i) (a j)) (fun i => bMarker D (a i))
      εL T hsh hs i
    have hii := C2.part_ii k D hD S (a i) (hnot i) C' hC' D' hD'
    have hod := C2.oddDiag_norm C' D'
    have e : Λh i C' D' - oddDiag C' D' * tripletB sh i - Lam (gen D) C' D' =
        (Λh i C' D' - LamInt (gen D) (a i) C' D') +
        (LamInt (gen D) (a i) C' D' - Lam (gen D) C' D' - oddDiag C' D' * bMarker D (a i)) +
        oddDiag C' D' * (bMarker D (a i) - tripletB sh i) := by ring
    rw [e]
    have h3 : ‖oddDiag C' D' * (bMarker D (a i) - tripletB sh i)‖ ≤ (3 / 2) * εL + (9 / 2) * T := by
      rw [norm_mul, norm_sub_rev]
      have h0 : 0 ≤ ‖tripletB sh i - bMarker D (a i)‖ := norm_nonneg _
      nlinarith
    calc _ ≤ ‖Λh i C' D' - LamInt (gen D) (a i) C' D'‖ +
          ‖LamInt (gen D) (a i) C' D' - Lam (gen D) C' D' - oddDiag C' D' * bMarker D (a i)‖ +
          ‖oddDiag C' D' * (bMarker D (a i) - tripletB sh i)‖ := norm_add₃_le
      _ ≤ εL + 3 * T + ((3 / 2) * εL + (9 / 2) * T) := by
          gcongr
          exact le_trans hii (by linarith)
      _ ≤ 8 * (εL + T) := by linarith

/-- Lemma C.2 (Approximate internal-marker correction), arXiv:2610.00448v1, p. 38. Let `S` be a
nonempty region with `|S| ≤ k`, `X₁, X₂, X₃ ⊆ Sᶜ` distinct singleton marker modes carrying the
marker Majoranas `η_i = γ_{a_i}`, and `C, D ⊆ ℳ(S)`; `τ(U,V) = Σ_{e meets U and V} ℓ_e`. Then
(i) `|s_ij − b_i − b_j| ≤ 3τ(X_i, X_j)` for `i ≠ j`; (ii)
`|Λ^{S|i}_{C,D} − Λ_{C,D} − 1{π(C)=π(D)=1} δ_{C,D} b_i| ≤ 3τ(S, X_i)` for each `i`; (iii) under
Definition 6.8 and Assumption C.1 (marker scale `L`), if every internal and calibration derivative
is estimated to error at most `ε_L`, the calibrated derivative (62), with `b̂_i` from the triplet
formulas (57)–(59), obeys `|Λ̂^{corr}_{C,D} − Λ_{C,D}| ≤ C_k(ε_L + ᾱ e^{−μL})` (105). -/
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    (∀ {m : ℕ} (D : Decomp m), IsWitness k D → ∀ (S : Finset (Fin m)) (a : Fin 3 → Fin (2 * m)),
      S.Nonempty → S.card ≤ k → Function.Injective (fun i => modeOf (a i)) →
      (∀ i, modeOf (a i) ∉ S) →
      (∀ i j : Fin 3, i ≠ j →
        ‖sPair (gen D) (a i) (a j) - bMarker D (a i) - bMarker D (a j)‖ ≤
          3 * tauStr D {modeOf (a i)} {modeOf (a j)}) ∧
      ∀ i : Fin 3, ∀ C ⊆ Mset S, ∀ D' ⊆ Mset S,
        ‖LamInt (gen D) (a i) C D' - Lam (gen D) C D' - oddDiag C D' * bMarker D (a i)‖ ≤
          3 * tauStr D S {modeOf (a i)}) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (G : SimpleGraph (Fin m)) (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (X : Finset (Fin m) → Fin 3 → Fin m) (K : ℕ) (col : Finset (Fin m) → Fin K),
      AssumptionC1 G k R L X K col →
      ∀ (S : Finset (Fin m)), IsRegion G k R S → ∀ a : Fin 3 → Fin (2 * m),
      (∀ i, modeOf (a i) = X S i) →
      ∀ (D : Decomp m), IsWitness k D → ∀ abar μ : ℝ, 0 < abar → 0 < μ → ExpTail G D abar μ →
      ∀ (εL : ℝ) (sh : Fin 3 → Fin 3 → ℂ) (Λh : Fin 3 → Lab m → Lab m → ℂ),
        (∀ i j : Fin 3, i < j → ‖sh i j - sPair (gen D) (a i) (a j)‖ ≤ εL) →
        ∀ i : Fin 3, ∀ C' ⊆ Mset S, ∀ D' ⊆ Mset S,
          ‖Λh i C' D' - LamInt (gen D) (a i) C' D'‖ ≤ εL →
          ‖Λh i C' D' - oddDiag C' D' * tripletB sh i - Lam (gen D) C' D'‖ ≤
            C * (εL + abar * Real.exp (-μ * L)) :=
  solC2 k hk
