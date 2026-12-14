-- Prove2me | solution 1 for MarginMaxima.Critical.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:52:15.045227+00:00
-- url     : https://prove2.me/submissions/90686359-c684-4867-8d2f-93c3705f695d

import Mathlib
import Definitions.hex_5c.hex_f9.Def_MarginMaxima_Critical_ReedSolomon

open Polynomial

open MarginMaxima.Critical

namespace P2M_13b42831

open MarginMaxima.Critical

/-! ## Arithmetic helpers -/

lemma three_mul_pow_le (q n : ℕ) (hq : 3 ≤ q) : 3 * q ^ n ≤ q ^ (n + 1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ hq

/-- `2 ∑_{m < p ≤ n} q^(p-c) + q^(m+1-c) ≤ q^(n+1-c)`. -/
lemma geom_Ioc (q c m : ℕ) (hq : 3 ≤ q) (hcm : c ≤ m) :
    ∀ n, m ≤ n → 2 * ∑ p ∈ Finset.Ioc m n, q ^ (p - c) + q ^ (m + 1 - c) ≤ q ^ (n + 1 - c) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn]
    have h3 := three_mul_pow_le q (n + 1 - c) hq
    rw [show n + 1 - c + 1 = n + 1 + 1 - c by omega] at h3
    omega

/-! ## Part (c): `|R| ≤ 2a` -/

lemma card_R_le (q k u : ℕ) (hq : 3 ≤ q) (hk : 4 ≤ k) (hu : 2 * k + 5 ≤ u) :
    (Rset q k u).card ≤ 2 * aRS q k u := by
  have hq1 : 1 ≤ q := by omega
  have hR0 : (R0set q k u).card = q ^ (u - k) + 2 * q ^ (u - k - k - 1) + 1 := by
    simp [R0set, aRS, wRS]
  have hW : ∀ p, (Wset q k p).card = 2 * q ^ (p - (k + 1)) + 1 := by
    intro p; simp only [Wset, wRS, Nat.card_Icc]; rw [Nat.sub_sub]; omega
  have hcardP : (Pidx k u).card = k - 1 := by simp [Pidx]; omega
  have hsum : ∑ p ∈ Pidx k u, (Wset q k p).card
      = 2 * ∑ p ∈ Pidx k u, q ^ (p - (k + 1)) + (k - 1) := by
    rw [← hcardP, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => hW p)
  have hgeo : 2 * ∑ p ∈ Pidx k u, q ^ (p - (k + 1)) + q ^ (u - k - k) ≤ q ^ (u - k - 1) := by
    have := geom_Ioc q (k + 1) (u - k) hq (by omega) (u - 1) (by omega)
    rw [show u - k + 1 - (k + 1) = u - k - k by omega,
      show u - 1 + 1 - (k + 1) = u - k - 1 by omega] at this
    exact this
  have f1 := three_mul_pow_le q (u - k - 1) hq
  rw [show u - k - 1 + 1 = u - k by omega] at f1
  have f2 := three_mul_pow_le q (u - k - k - 1) hq
  rw [show u - k - k - 1 + 1 = u - k - k by omega] at f2
  have f3 : k ≤ q ^ (u - k - 1) :=
    (Nat.lt_pow_self (by omega : 1 < q)).le.trans (Nat.pow_le_pow_right hq1 (by omega))
  calc (Rset q k u).card
      ≤ (R0set q k u).card + ((Pidx k u).biUnion (Wset q k)).card := Finset.card_union_le _ _
    _ ≤ (R0set q k u).card + ∑ p ∈ Pidx k u, (Wset q k p).card := by
        gcongr; exact Finset.card_biUnion_le
    _ ≤ 2 * aRS q k u := by
        rw [hR0, hsum]; unfold aRS; omega

/-! ## Elements of `R` are `< q^u`, and the vanishing lemma -/

lemma R_lt (q k u : ℕ) (hq : 3 ≤ q) (hk : 1 ≤ k) (hu : 2 * k + 5 ≤ u) :
    ∀ j ∈ Rset q k u, j < q ^ u := by
  have hq1 : 1 ≤ q := by omega
  intro j hj
  unfold Rset R0set Pidx Wset aRS wRS at hj
  rw [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion] at hj
  rcases hj with hj | ⟨p, hp, hj⟩
  · have a1 : q ^ (u - k - k - 1) < q ^ (u - k) := Nat.pow_lt_pow_right (by omega) (by omega)
    have a2 := three_mul_pow_le q (u - k) hq
    have a3 : q ^ (u - k + 1) ≤ q ^ u := Nat.pow_le_pow_right hq1 (by omega)
    have a4 : 1 ≤ q ^ (u - k) := Nat.one_le_pow _ _ (by omega)
    omega
  · rw [Finset.mem_Ioc] at hp
    rw [Finset.mem_Icc] at hj
    have a1 : q ^ (p - k - 1) ≤ q ^ p := Nat.pow_le_pow_right hq1 (by omega)
    have a2 := three_mul_pow_le q p hq
    have a3 : q ^ (p + 1) ≤ q ^ u := Nat.pow_le_pow_right hq1 (by omega)
    have a4 : q ^ (p - k - 1) < q ^ p := Nat.pow_lt_pow_right (by omega) (by omega)
    omega

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

lemma monoSpan_le_degreeLT (A : Finset ℕ) (N : ℕ) (h : ∀ j ∈ A, j < N) :
    monoSpan K A ≤ Polynomial.degreeLT K N := by
  unfold monoSpan
  rw [Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rw [SetLike.mem_coe, Polynomial.mem_degreeLT]
  calc degree (X ^ j : K[X]) ≤ j := degree_X_pow_le j
    _ < N := by exact_mod_cast h j hj

lemma eq_zero_of_eval (q u : ℕ) (hK : Fintype.card K = q ^ u) (A : Finset ℕ)
    (hA : ∀ j ∈ A, j < q ^ u) (g : K[X]) (hg : g ∈ monoSpan K A)
    (hev : ∀ x : K, g.eval x = 0) : g = 0 := by
  have h1 := monoSpan_le_degreeLT A (q ^ u) hA hg
  rw [Polynomial.mem_degreeLT] at h1
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g (f := id)
    Function.injective_id hev
  rw [hK]
  by_cases hg0 : g = 0
  · subst hg0
    simp only [natDegree_zero]
    have : 0 < q ^ u := by
      have := Fintype.card_pos (α := K)
      omega
    exact this
  · rwa [Polynomial.natDegree_lt_iff_degree_lt hg0]

lemma mem_Gsp {q k u : ℕ} {g : K[X]} :
    g ∈ Gsp F K q k u ↔
      g ∈ monoSpan K (Rset q k u) ∧ ∀ x : K, ∃ a : F, algebraMap F K a = g.eval x := by
  simp only [Gsp, Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_iInf,
    Submodule.mem_comap, LinearMap.mem_range, LinearMap.restrictScalars_apply,
    Polynomial.leval_apply, Algebra.linearMap_apply]

lemma finite_G (q k u : ℕ) (hq : 3 ≤ q) (hK : Fintype.card K = q ^ u) (hk : 1 ≤ k)
    (hu : 2 * k + 5 ≤ u) :
    Finite (Gsp F K q k u) := by
  refine Finite.of_injective (fun g : Gsp F K q k u => fun x : K => (g : K[X]).eval x) ?_
  intro g₁ g₂ h
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply eq_zero_of_eval q u hK (Rset q k u) (R_lt q k u hq hk hu)
  · exact Submodule.sub_mem _ (mem_Gsp.mp g₁.2).1 (mem_Gsp.mp g₂.2).1
  · intro x
    have := congrFun h x
    simp only at this
    rw [Polynomial.eval_sub, this, sub_self]

/-! ## Part (b): `τ ≤ |R|` -/

lemma tau_le_card (q k u : ℕ) (hq : 3 ≤ q) (hK : Fintype.card K = q ^ u) (hk : 1 ≤ k)
    (hu : 2 * k + 5 ≤ u) :
    tauRS F K q k u ≤ (Rset q k u).card := by
  classical
  haveI : Finite (Gsp F K q k u) := finite_G q k u hq hK hk hu
  unfold tauRS
  set G := Gsp F K q k u with hGdef
  set R := Rset q k u with hRdef
  let b := Module.finBasis F G
  let g : Fin (Module.finrank F G) → K[X] := fun i => (b i : K[X])
  have hgmem : ∀ i, g i ∈ monoSpan K R ∧ ∀ x : K, ∃ a : F, algebraMap F K a = (g i).eval x :=
    fun i => mem_Gsp.mp (b i).2
  have hli : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let β := Module.finBasis F K
    choose f hf using fun i x => (hgmem i).2 x
    have key : ∀ t, ∑ i, (β.repr (c i) t) • b i = 0 := by
      intro t
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Submodule.coe_zero]
      apply eq_zero_of_eval q u hK R (R_lt q k u hq hk hu)
      · apply Submodule.sum_mem; intro i _
        rw [← algebraMap_smul K]
        exact Submodule.smul_mem _ _ (hgmem i).1
      · intro x
        rw [Polynomial.eval_finsetSum]
        simp only [Polynomial.eval_smul]
        have hx : ∑ i, c i * (g i).eval x = 0 := by
          have := congrArg (Polynomial.eval x) hc
          simpa [Polynomial.eval_finsetSum] using this
        have hx2 : ∑ i, (f i x) • c i = 0 := by
          rw [← hx]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Algebra.smul_def, hf, mul_comm]
        have hx3 := congrArg (fun z => β.repr z t) hx2
        simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hx3
        calc ∑ i, β.repr (c i) t • eval x (b i : K[X])
            = ∑ i, algebraMap F K (f i x * β.repr (c i) t) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Algebra.smul_def, map_mul, mul_comm, hf]
          _ = 0 := by rw [← map_sum, hx3, map_zero]
    have hrepr : ∀ t, β.repr (c i) t = 0 := by
      intro t
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) _ (key t) i
    have : β.repr (c i) = 0 := Finsupp.ext hrepr
    simpa using this
  let N := monoSpan K R
  haveI hfinN : FiniteDimensional K N := by
    unfold N monoSpan
    exact FiniteDimensional.span_of_finite K ((R : Set ℕ).toFinite.image _)
  let g' : Fin (Module.finrank F G) → N := fun i => ⟨g i, (hgmem i).1⟩
  have hli' : LinearIndependent K g' := by
    apply LinearIndependent.of_comp N.subtype
    exact hli
  have h1 := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  have h2 : Module.finrank K N ≤ R.card := by
    unfold N monoSpan
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  exact h1.trans h2

/-! ## Part (a): the trace construction -/

/-- exponent `q^i + q^((i+s) mod u)` -/
def ex (q u s i : ℕ) : ℕ := q ^ i + q ^ ((i + s) % u)

/-- the reduced trace polynomial of `c x^(1+q^s)` -/
noncomputable def gp (q u s : ℕ) (c : K) : K[X] :=
  ∑ i ∈ Finset.range u, C (c ^ (q ^ i)) * X ^ ex q u s i

lemma pair_mem (q k u lo hi : ℕ) (hq : 3 ≤ q) (hu : 2 * k + 5 ≤ u)
    (h1 : lo + k + 1 ≤ hi) (h2 : hi ≤ u - 1) : q ^ lo + q ^ hi ∈ Rset q k u := by
  have hq1 : 1 ≤ q := by omega
  unfold Rset R0set Pidx Wset aRS wRS
  rw [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion]
  rcases Nat.lt_or_ge hi (u - k) with hlt | hge
  · left
    have a1 : q ^ lo ≤ q ^ (u - k - 1) := Nat.pow_le_pow_right hq1 (by omega)
    have a2 : q ^ hi ≤ q ^ (u - k - 1) := Nat.pow_le_pow_right hq1 (by omega)
    have a3 := three_mul_pow_le q (u - k - 1) hq
    rw [show u - k - 1 + 1 = u - k by omega] at a3
    omega
  · rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · left
      have a1 : q ^ lo ≤ q ^ (u - k - k - 1) := Nat.pow_le_pow_right hq1 (by omega)
      rw [← heq]
      omega
    · right
      refine ⟨hi, Finset.mem_Ioc.mpr ⟨hgt, h2⟩, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
      have a1 : q ^ lo ≤ q ^ (hi - k - 1) := Nat.pow_le_pow_right hq1 (by omega)
      omega

lemma ex_mem (q k u s i : ℕ) (hq : 3 ≤ q) (hu : 2 * k + 5 ≤ u) (hs1 : k + 1 ≤ s)
    (hs2 : s + k + 1 ≤ u) (hi : i < u) : ex q u s i ∈ Rset q k u := by
  unfold ex
  rcases Nat.lt_or_ge (i + s) u with h | h
  · rw [Nat.mod_eq_of_lt h]
    exact pair_mem q k u i (i + s) hq hu (by omega) (by omega)
  · have : (i + s) % u = i + s - u := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [this, add_comm]
    exact pair_mem q k u (i + s - u) i hq hu (by omega) (by omega)

lemma gp_mem (q k u s : ℕ) (hq : 3 ≤ q) (hu : 2 * k + 5 ≤ u) (hs1 : k + 1 ≤ s)
    (hs2 : s + k + 1 ≤ u) (c : K) : gp q u s c ∈ monoSpan K (Rset q k u) := by
  unfold gp
  apply Submodule.sum_mem
  intro i hi
  rw [Finset.mem_range] at hi
  rw [← Polynomial.smul_eq_C_mul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨ex q u s i, ex_mem q k u s i hq hu hs1 hs2 hi, rfl⟩

lemma pow_q_pow_mod (q u : ℕ) (hK : Fintype.card K = q ^ u) (x : K) (n : ℕ) :
    x ^ (q ^ n) = x ^ (q ^ (n % u)) := by
  conv_lhs => rw [← Nat.div_add_mod n u]
  rw [pow_add, pow_mul q u (n / u), pow_mul x, ← hK, FiniteField.pow_card_pow]

lemma term_eq (q u s i : ℕ) (hK : Fintype.card K = q ^ u) (c x : K) :
    (c * x ^ (1 + q ^ s)) ^ (q ^ i) = c ^ (q ^ i) * x ^ ex q u s i := by
  unfold ex
  have e : (1 + q ^ s) * q ^ i = q ^ i + q ^ (i + s) := by
    rw [add_mul, one_mul, ← pow_add, add_comm s i]
  rw [mul_pow, ← pow_mul, e, pow_add x (q ^ i) (q ^ (i + s)),
    pow_add x (q ^ i) (q ^ ((i + s) % u)), pow_q_pow_mod q u hK x (i + s)]

lemma eval_gp_mem (q u s : ℕ) (hF : Fintype.card F = q) (hK : Fintype.card K = q ^ u)
    (hfr : Module.finrank F K = u) (c x : K) :
    ∃ a : F, algebraMap F K a = (gp q u s c).eval x := by
  refine ⟨Algebra.trace F K (c * x ^ (1 + q ^ s)), ?_⟩
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hfr, Nat.card_eq_fintype_card, hF]
  unfold gp
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    term_eq q u s i hK c x]

lemma pow_add_pow_eq (q s i j : ℕ) (hq : 2 ≤ q) (hs : 1 ≤ s) (h : q ^ i + q ^ j = 1 + q ^ s) :
    (i = 0 ∧ j = s) ∨ (i = s ∧ j = 0) := by
  rcases Nat.eq_zero_or_pos i with hi | hi <;> rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hi hj
    have : q ≤ q ^ s := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ s := Nat.pow_le_pow_right (by omega) hs
    simp at h
    omega
  · subst hi
    left
    refine ⟨rfl, ?_⟩
    have h' : q ^ j = q ^ s := by simp at h; omega
    exact Nat.pow_right_injective hq h'
  · subst hj
    right
    refine ⟨?_, rfl⟩
    have h' : q ^ i = q ^ s := by simp at h; omega
    exact Nat.pow_right_injective hq h'
  · exfalso
    have h1 : (q ^ i + q ^ j) % q = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self q hi.ne'),
        Nat.mod_eq_zero_of_dvd (dvd_pow_self q hj.ne')]
      simp
    have h2 : (1 + q ^ s) % q = 1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self q (by omega : s ≠ 0)), add_zero,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
    rw [h] at h1
    omega

lemma coeff_gp (q u s s' : ℕ) (hq : 2 ≤ q) (hs1 : 1 ≤ s) (hsu : s < u) (hs'u : s' < u)
    (hss : s + s' < u) (c : K) :
    (gp q u s' c).coeff (1 + q ^ s) = if s' = s then c else 0 := by
  unfold gp
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  have hfwd : ∀ i ∈ Finset.range u, 1 + q ^ s = ex q u s' i → i = 0 ∧ s' = s := by
    intro i hi h
    rw [Finset.mem_range] at hi
    unfold ex at h
    rcases pow_add_pow_eq q s i ((i + s') % u) hq hs1 h.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      rw [zero_add, Nat.mod_eq_of_lt hs'u] at h2
      exact ⟨rfl, h2⟩
    · exfalso
      subst h1
      rw [Nat.mod_eq_of_lt hss] at h2
      omega
  by_cases h : s' = s
  · rw [if_pos h]
    rw [Finset.sum_eq_single 0]
    · rw [if_pos]
      · simp
      · subst h; simp [ex, Nat.mod_eq_of_lt hs'u]
    · intro i hi hi0
      rw [if_neg]
      intro heq
      exact hi0 (hfwd i hi heq).1
    · intro h0
      exfalso
      exact h0 (Finset.mem_range.mpr (by omega))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    intro heq
    exact h (hfwd i hi heq).2

lemma finrank_eq (q u : ℕ) (hq : 3 ≤ q) (hF : Fintype.card F = q) (hK : Fintype.card K = q ^ u) :
    Module.finrank F K = u := by
  have h := Module.card_eq_pow_finrank (K := F) (V := K)
  rw [hF, hK] at h
  exact (Nat.pow_right_injective (by omega : 2 ≤ q) h).symm

lemma lower_bound (q k u : ℕ) (hq : 3 ≤ q) (hF : Fintype.card F = q)
    (hK : Fintype.card K = q ^ u) (hk : 1 ≤ k) (hu : 2 * k + 5 ≤ u) :
    u * ((u - 1 - 2 * k) / 2) ≤ tauRS F K q k u := by
  classical
  haveI : Finite (Gsp F K q k u) := finite_G q k u hq hK hk hu
  have hfr : Module.finrank F K = u := finrank_eq q u hq hF hK
  set m := (u - 1 - 2 * k) / 2 with hm
  have hm2 : 2 * m ≤ u - 1 - 2 * k := by omega
  let β := Module.finBasis F K
  have hmemG : ∀ (t : Fin m) (l : Fin (Module.finrank F K)),
      gp q u (k + 1 + (t : ℕ)) (β l) ∈ Gsp F K q k u := by
    intro t l
    rw [mem_Gsp]
    refine ⟨gp_mem q k u _ hq hu (by omega) (by omega) _, fun x => ?_⟩
    exact eval_gp_mem q u _ hF hK hfr _ x
  let v : Fin m × Fin (Module.finrank F K) → Gsp F K q k u := fun p =>
    ⟨gp q u (k + 1 + (p.1 : ℕ)) (β p.2), hmemG p.1 p.2⟩
  have hcoeff : ∀ (t₀ : Fin m) (p : Fin m × Fin (Module.finrank F K)),
      ((v p : K[X])).coeff (1 + q ^ (k + 1 + (t₀ : ℕ))) = if p.1 = t₀ then β p.2 else 0 := by
    intro t₀ p
    show (gp q u (k + 1 + (p.1 : ℕ)) (β p.2)).coeff (1 + q ^ (k + 1 + (t₀ : ℕ))) = _
    rw [coeff_gp q u _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    by_cases h : p.1 = t₀
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun h' => h (Fin.ext (by omega)))]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha p
    obtain ⟨t₀, l₀⟩ := p
    have hc := congrArg (fun g : Gsp F K q k u => (g : K[X]).coeff (1 + q ^ (k + 1 + (t₀ : ℕ)))) ha
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero, hcoeff] at hc
    rw [Fintype.sum_prod_type] at hc
    simp only [smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero] at hc
    rw [Finset.sum_ite_eq' Finset.univ t₀] at hc
    simp only [Finset.mem_univ, if_true] at hc
    exact (Fintype.linearIndependent_iff.mp β.linearIndependent) _ hc l₀
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hfr] at h1
  unfold tauRS
  rw [mul_comm]
  exact h1

end P2M_13b42831

open P2M_13b42831 in
theorem solution {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    (q k u : ℕ) (hq : 3 ≤ q) (hF : Fintype.card F = q) (hK : Fintype.card K = q ^ u)
    (hk : 4 ≤ k) (hu : 2 * k + 5 ≤ u) :
    u * ((u - 1 - 2 * k) / 2) ≤ tauRS F K q k u ∧ tauRS F K q k u ≤ (Rset q k u).card ∧
      (Rset q k u).card ≤ 2 * aRS q k u :=
  ⟨lower_bound q k u hq hF hK (by omega) hu, tau_le_card q k u hq hK (by omega) hu,
    card_R_le q k u hq hk hu⟩
