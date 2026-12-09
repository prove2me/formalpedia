-- Prove2me | Definitions.hex_0b.hex_c8.Def_RNotes_P2M_PartI_lemma_1_2_4_p01_aux
-- name    : RNotes_P2M_PartI_lemma_1_2_4_p01_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:39:11.662851+00:00
-- url     : https://prove2.me/theorems/0bc89a1e-5e86-51fa-aba2-96ada5ab178b
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_1_2_4_p01_aux
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_1_2_4_p01_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_1_2_4_p01_aux of the rnote repository at a2ae6367.

import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_77.hex_97.Def_RNotes_Upstream_JacobiTripleProduct
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.FieldTheory.KummerExtension
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# General-prime q-Pochhammer orbit identities for Lemma 1.2.4

These are the general-prime versions of the five-specialized identities in
`RNotes.PartI.Chapter01.ThirdIdentityProducts`, used to prove the general
prime theta product (Lemma 1.2.4, equation (1.2.7)).
-/
namespace RNotes.P2M.PartI.Lemma124

open scoped BigOperators

/-- A complete orbit of linear factors collapses to one p-th power factor. -/
theorem primitive_linear_product (ζ x : ℂ) (p : ℕ) (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) :
    (∏ j ∈ Finset.range p, (1 - ζ^j * x)) = 1 - x^p := by
  have h := X_pow_sub_C_eq_prod (R := ℂ) hζ hp (rfl : x^p = x^p)
  have h2 := congrArg (Polynomial.eval (1:ℂ)) h
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, one_pow] at h2
  simpa using h2.symm

/-- Rotating the first q-Pochhammer parameter through a complete p-th-root
orbit raises both parameters to the p-th power. -/
theorem qpoch_p_orbit (ζ a q : ℂ) (p : ℕ) (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (hq : ‖q‖ < 1) :
    (∏ j ∈ Finset.range p, qPochhammerInfinity (ζ^j * a) q) =
      qPochhammerInfinity (a^p) (q^p) := by
  unfold qPochhammerInfinity
  rw [← Multipliable.tprod_finsetProd
    (fun j (_ : j ∈ Finset.range p) =>
      (qPochhammer_converges (ζ^j*a) q hq).multipliable)]
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor]
  calc
    _ = ∏ j ∈ Finset.range p, (1-ζ^j*(a*q^n)) := by
      apply Finset.prod_congr rfl
      intro j hj
      ring
    _ = 1-(a*q^n)^p := primitive_linear_product ζ (a*q^n) p hp hζ
    _ = _ := by simp only [mul_pow, ← pow_mul]; rw [Nat.mul_comm n p]

/-- Splitting an infinite q-Pochhammer product into its p residue classes
changes its base to `q^p`. -/
theorem qpoch_p_dissection (a q : ℂ) (p : ℕ) (hp : 0 < p) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q = ∏ j : Fin p, qPochhammerInfinity (a*q^j.val) (q^p) := by
  letI : NeZero p := ⟨hp.ne'⟩
  let e : ℕ ≃ Fin p × ℕ := (Nat.divModEquiv p).trans (Equiv.prodComm _ _)
  have hqp : ‖q^p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hp.ne'
  have hterm (j : Fin p) (n : ℕ) :
      qPochhammerFactor a q (e.symm (j,n)) =
        qPochhammerFactor (a*q^j.val) (q^p) n := by
    have he : e.symm (j,n) = n*p + j.val := by
      simp [e, Nat.divModEquiv]
    rw [he, qPochhammerFactor, qPochhammerFactor]
    simp only [pow_add, ← pow_mul]
    rw [Nat.mul_comm n p]
    ring
  have hfull : Multipliable (fun x : Fin p × ℕ => qPochhammerFactor a q (e.symm x)) :=
    (e.symm.multipliable_iff (f := qPochhammerFactor a q)).mpr
      (qPochhammer_converges a q hq).multipliable
  have hfiber (j : Fin p) : Multipliable (fun n : ℕ => qPochhammerFactor a q (e.symm (j,n))) := by
    simp_rw [hterm]
    exact (qPochhammer_converges (a*q^j.val) (q^p) hqp).multipliable
  rw [qPochhammerInfinity, ← e.symm.tprod_eq (qPochhammerFactor a q), hfull.tprod_prod' hfiber,
    tprod_fintype]
  apply Finset.prod_congr rfl
  intro j hj
  unfold qPochhammerInfinity
  exact tprod_congr (hterm j)

/-- For simultaneous root rotations of the parameter and base, split the
infinite index into p residue classes first. Each column then has a fixed
base `q^p`, and its rotating parameter is controlled by `k+l*t`. -/
theorem qpoch_mixed_rotation (ζ a q : ℂ) (p : ℕ) (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p)
    (hq : ‖q‖ < 1) (k l : ℕ) :
    (∏ j : Fin p, qPochhammerInfinity (ζ^(j.val*k)*a) (ζ^(j.val*l)*q)) =
      ∏ t : Fin p, ∏ j : Fin p,
        qPochhammerInfinity ((ζ^(k+l*t.val))^j.val*(a*q^t.val)) (q^p) := by
  have hznorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hp.ne'
  have hbase (j : Fin p) : (ζ^(j.val*l)*q)^p = q^p := by
    rw [mul_pow, ← pow_mul, show j.val*l*p = p*(j.val*l) by ring,
      pow_mul, hζ.pow_eq_one]
    simp
  have hparam (j t : Fin p) :
      ζ^(j.val*k)*a*(ζ^(j.val*l)*q)^t.val =
        (ζ^(k+l*t.val))^j.val*(a*q^t.val) := by
    simp only [mul_pow, ← pow_mul]
    rw [show (k+l*t.val)*j.val = j.val*k+(j.val*l)*t.val by ring, pow_add]
    ring
  calc
    _ = ∏ j : Fin p, ∏ t : Fin p,
        qPochhammerInfinity ((ζ^(k+l*t.val))^j.val*(a*q^t.val)) (q^p) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [qpoch_p_dissection (ζ^(j.val*k)*a) (ζ^(j.val*l)*q) p hp
        (by simpa [norm_mul, norm_pow, hznorm] using hq)]
      apply Finset.prod_congr rfl
      intro t ht
      rw [hbase, hparam]
    _ = _ := Finset.prod_comm

/-- A root-power orbit is either the constant orbit, when `p` divides its
exponent, or a full primitive orbit. -/
theorem qpoch_orbit_power (ζ a q : ℂ) (p : ℕ) (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p)
    (hq : ‖q‖ < 1) (k : ℕ) :
    (∏ j : Fin p, qPochhammerInfinity ((ζ^k)^j.val*a) q) =
      if k % p = 0 then (qPochhammerInfinity a q)^p
        else qPochhammerInfinity (a^p) (q^p) := by
  by_cases hk : k % p = 0
  · rw [if_pos hk, pow_eq_pow_mod k hζ.pow_eq_one, hk]
    simp
  · rw [if_neg hk, Fin.prod_univ_eq_prod_range
      (fun j => qPochhammerInfinity ((ζ^k)^j*a) q) p]
    apply qpoch_p_orbit (ζ^k) a q p hp.pos _ hq
    apply hζ.pow_of_coprime
    apply Nat.Coprime.symm
    exact (hp.coprime_iff_not_dvd).mpr (fun h => hk (Nat.dvd_iff_mod_eq_zero.mp h))

/-- Evaluation of every column after the p-class dissection. The exceptional
residues give ordinary p-th powers; the other columns give q-Pochhammer
products with base `q^(p^2)`. -/
theorem qpoch_mixed_evaluated (ζ a q : ℂ) (p : ℕ) (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p)
    (hq : ‖q‖ < 1) (k l : ℕ) :
    (∏ j : Fin p, qPochhammerInfinity (ζ^(j.val*k)*a) (ζ^(j.val*l)*q)) =
      ∏ t : Fin p,
        if (k+l*t.val) % p = 0 then (qPochhammerInfinity (a*q^t.val) (q^p))^p
          else qPochhammerInfinity ((a*q^t.val)^p) (q^(p*p)) := by
  rw [qpoch_mixed_rotation ζ a q p hp.pos hζ hq k l]
  have hqp : ‖q^p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hp.pos.ne'
  apply Finset.prod_congr rfl
  intro t ht
  have h := qpoch_orbit_power ζ (a*q^t.val) (q^p) p hp hζ hqp (k+l*t.val)
  rw [show (q^p)^p = q^(p*p) by rw [pow_mul]] at h
  exact h

/-- The exceptional residue of `k+l*t` modulo `p` is unique when `p` does not
divide `l`. -/
lemma exceptional_unique (p k l s t : ℕ) (hp : Nat.Prime p) (hl : ¬ p ∣ l)
    (hs : (k+l*s) % p = 0) (ht : (k+l*t) % p = 0) (hsp : s < p) (htp : t < p) :
    s = t := by
  letI : NeZero p := ⟨hp.pos.ne'⟩
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have h1 : (k : ZMod p) + (l : ZMod p) * (s : ZMod p) = 0 := by
    have h : ((k + l*s : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hs)
    simpa [Nat.cast_add, Nat.cast_mul] using h
  have h2 : (k : ZMod p) + (l : ZMod p) * (t : ZMod p) = 0 := by
    have h : ((k + l*t : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero ht)
    simpa [Nat.cast_add, Nat.cast_mul] using h
  have hsub : (l : ZMod p) * ((t : ZMod p) - (s : ZMod p)) = 0 := by
    rw [mul_sub]
    linear_combination h2 - h1
  have hlz : (l : ZMod p) ≠ 0 := by
    intro h
    exact hl ((ZMod.natCast_eq_zero_iff l p).mp h)
  have hts : (t : ZMod p) = (s : ZMod p) := by
    have h := mul_left_cancel₀ hlz
      (show (l : ZMod p) * ((t : ZMod p) - (s : ZMod p)) = (l : ZMod p) * 0 by
        rw [mul_zero]; exact hsub)
    exact sub_eq_zero.mp h
  have hmod : t ≡ s [MOD p] := (ZMod.natCast_eq_natCast_iff t s p).mp hts
  exact (hmod.eq_of_lt_of_lt htp hsp).symm

/-- The mixed orbit product with one exceptional residue, multiplied back by
the missing factor, equals the p-th power orbit times the exceptional p-th
power. This is the denominator-free clearing identity of Lemma 1.2.4. -/
theorem qpoch_mixed_clear (ζ a q : ℂ) (p : ℕ) (hp : Nat.Prime p) (hζ : IsPrimitiveRoot ζ p)
    (hq : ‖q‖ < 1) (k l s : ℕ) (hs : s < p) (hl : ¬ p ∣ l) (hsol : (k+l*s) % p = 0) :
    (∏ j : Fin p, qPochhammerInfinity (ζ^(j.val*k)*a) (ζ^(j.val*l)*q)) *
      qPochhammerInfinity ((a*q^s)^p) (q^(p*p)) =
      qPochhammerInfinity (a^p) (q^p) *
        (qPochhammerInfinity (a*q^s) (q^p))^p := by
  let F : Fin p → ℂ := fun j => qPochhammerInfinity ((a*q^j.val)^p) (q^(p*p))
  let G : Fin p → ℂ := fun j => (qPochhammerInfinity (a*q^j.val) (q^p))^p
  have hstep1 := qpoch_mixed_evaluated ζ a q p hp hζ hq k l
  have hstep2 := qpoch_p_dissection (a^p) (q^p) p hp.pos
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hp.pos.ne')
  have hqp : ((q^p)^p) = q^(p*p) := by rw [pow_mul]
  have hpow (j : ℕ) : a^p * (q^p)^j = (a*q^j)^p := by
    calc
      a^p * (q^p)^j = a^p * q^(p*j) := by rw [pow_mul]
      _ = a^p * q^(j*p) := by rw [Nat.mul_comm]
      _ = a^p * (q^j)^p := by rw [pow_mul]
      _ = (a*q^j)^p := by rw [mul_pow]
  have huniq : ∀ t : Fin p, t ≠ ⟨s, hs⟩ → (k+l*t.val) % p ≠ 0 := by
    intro t hts ht
    exact hts (Fin.ext (exceptional_unique p k l s t.val hp hl hsol ht hs t.isLt).symm)
  have hcongr : (fun t : Fin p => if (k+l*t.val)%p = 0 then G t else F t) =
      (fun t : Fin p => if t = ⟨s, hs⟩ then G t else F t) := by
    funext t
    by_cases hts : t = ⟨s, hs⟩
    · subst hts
      simp [G, F, hsol]
    · simp [G, F, hts, huniq t hts]
  have hsplit : (∏ t : Fin p, if t = ⟨s, hs⟩ then G t else F t) * F ⟨s, hs⟩ =
      (∏ t : Fin p, F t) * G ⟨s, hs⟩ := by
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ ⟨s, hs⟩)]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ ⟨s, hs⟩)]
    have hprod : (∏ t ∈ Finset.univ \ {⟨s, hs⟩}, (if t = ⟨s, hs⟩ then G t else F t)) =
        (∏ t ∈ Finset.univ \ {⟨s, hs⟩}, F t) := by
      apply Finset.prod_congr rfl
      intro t ht
      have hts : t ≠ ⟨s, hs⟩ := by simpa using (Finset.mem_sdiff.mp ht).2
      simp [hts]
    rw [hprod]
    simp only [if_true]
    ring
  have hR : (∏ j : Fin p, qPochhammerInfinity (a^p * (q^p)^j.val) ((q^p)^p)) =
      ∏ j : Fin p, F j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [F]
    rw [hpow j.val, hqp]
  rw [hstep1, hstep2]
  simp only [F, G] at hcongr hsplit hR ⊢
  rw [hcongr, hsplit, hR]

/-- The product over `range p` of `G (n+1)` equals the product over `range p`
of `G n`, when `G` is p-periodic. This is the cyclic reindexing used to move
from `Finset.Icc 1 p` to `Fin p`. -/
lemma prod_range_succ_mod (G : ℕ → ℂ) (p : ℕ) (hp : 0 < p)
    (hper : ∀ n, G (n + p) = G n) :
    (∏ n ∈ Finset.range p, G (n + 1)) = ∏ n ∈ Finset.range p, G n := by
  apply Finset.prod_nbij (fun n => (n + 1) % p)
  · intro n hn
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  · intro n₁ hn₁ n₂ hn₂ h
    change (n₁ + 1) % p = (n₂ + 1) % p at h
    have h1 : n₁ + 1 ≤ p := by have := Finset.mem_range.mp hn₁; omega
    have h2 : n₂ + 1 ≤ p := by have := Finset.mem_range.mp hn₂; omega
    rcases eq_or_lt_of_le h1 with e1 | l1 <;> rcases eq_or_lt_of_le h2 with e2 | l2
    · omega
    · rw [e1, Nat.mod_self, Nat.mod_eq_of_lt l2] at h; omega
    · rw [Nat.mod_eq_of_lt l1, e2, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt l1, Nat.mod_eq_of_lt l2] at h; omega
  · intro m hm
    have hmp : m < p := Finset.mem_range.mp hm
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
    · refine ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
      change (p - 1 + 1) % p = 0
      rw [show p - 1 + 1 = p by omega, Nat.mod_self]
    · refine ⟨m - 1, Finset.mem_range.mpr (by omega), ?_⟩
      change (m - 1 + 1) % p = m
      rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt hmp]
  · intro n hn
    have hnp : n + 1 ≤ p := by have := Finset.mem_range.mp hn; omega
    rcases eq_or_lt_of_le hnp with h | h
    · rw [h, Nat.mod_self]
      simpa using hper 0
    · rw [Nat.mod_eq_of_lt h]

/-- The product over `Fin p` of `G (m+1)` equals the product over `Fin p` of
`G m`, when `G` is p-periodic. -/
lemma prod_fin_succ_mod (G : ℕ → ℂ) (p : ℕ) (hp : 0 < p)
    (hper : ∀ n, G (n + p) = G n) :
    (∏ m : Fin p, G (m.val + 1)) = ∏ m : Fin p, G m.val := by
  rw [Fin.prod_univ_eq_prod_range (fun n => G (n + 1)) p,
    Fin.prod_univ_eq_prod_range G p]
  exact prod_range_succ_mod G p hp hper

/-- The q-Pochhammer product with base zero. -/
lemma qPochhammerInfinity_zero (x : ℂ) : qPochhammerInfinity x 0 = 1 - x := by
  unfold qPochhammerInfinity
  rw [tprod_eq_prod (s := {0})]
  · simp [qPochhammerFactor]
  · intro n hn
    simp only [Finset.mem_singleton, not_not] at hn
    simp [qPochhammerFactor, hn]

/-- Symmetry of the bilateral theta function. -/
lemma ramanujanTheta_swap' (a b : ℂ) : ramanujanTheta a b = ramanujanTheta b a := by
  rw [ramanujanTheta, ramanujanTheta]
  calc
    (∑' n : ℤ, ramanujanThetaTerm a b n) =
        ∑' n : ℤ, ramanujanThetaTerm a b (-n) := by
      exact ((Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm a b)).symm
    _ = ∑' n : ℤ, ramanujanThetaTerm b a n := by
      exact tsum_congr fun n => ramanujanThetaTerm_swap_neg a b n

/-- The theta function with zero first parameter. -/
lemma ramanujanTheta_zero_left (b : ℂ) : ramanujanTheta 0 b = 1 + b := by
  rw [ramanujanTheta_swap', ramanujanTheta_right_zero]

/-- The theta product identity, including the degenerate parameters. -/
lemma theta_eq_thetaProduct_general (a b : ℂ) (hab : ‖a*b‖ < 1) :
    ramanujanTheta a b = ramanujanThetaProduct a b := by
  by_cases ha : a = 0
  · subst a
    rw [ramanujanTheta_zero_left, ramanujanThetaProduct]
    simp [qPochhammerInfinity_zero]
  · by_cases hb : b = 0
    · subst b
      rw [ramanujanTheta_right_zero, ramanujanThetaProduct]
      simp [qPochhammerInfinity_zero]
    · exact ramanujanTheta_eq_thetaProduct a b ha hb hab

/-- The exceptional residue for the second q-product orbit. -/
lemma exceptional_residue_two (p j k s : ℕ) (hp : 0 < p) (hs : s < p)
    (hsol : ((j+k)*s + j) % p = 0) :
    (k + (j+k)*(p-s-1)) % p = 0 := by
  have hsum : k + (j+k)*(p-s-1) + ((j+k)*s + j) = (j+k)*p := by
    have h1 : (p - s - 1) + s = p - 1 := by omega
    calc
      k + (j+k)*(p-s-1) + ((j+k)*s + j)
          = k + j + (j+k)*((p-s-1) + s) := by ring
      _ = k + j + (j+k)*(p-1) := by rw [h1]
      _ = (j+k) + (j+k)*(p-1) := by ring
      _ = (j+k)*p := by
        rw [Nat.add_comm (j+k) ((j+k)*(p-1)), ← Nat.mul_succ]
        congr 1
        omega
  have hzero : ((j+k)*s + j) ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hsol)
  have h1 : ((k + (j+k)*(p-s-1)) + ((j+k)*s + j)) ≡ 0 [MOD p] := by
    rw [hsum]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left p (j+k))
  have h2 : ((k + (j+k)*(p-s-1)) + ((j+k)*s + j)) ≡
      (k + (j+k)*(p-s-1)) + 0 [MOD p] :=
    (Nat.ModEq.refl _).add hzero
  have h3 : (k + (j+k)*(p-s-1)) ≡ 0 [MOD p] := by
    have := h2.symm.trans h1
    simpa using this
  exact Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp h3)

/-- The exceptional residue for the third q-product orbit. -/
lemma exceptional_residue_three (p j k : ℕ) (hp : 0 < p) :
    ((j+k) + (j+k)*(p-1)) % p = 0 := by
  have h : (j+k) + (j+k)*(p-1) = (j+k)*p := by
    rw [Nat.add_comm (j+k) ((j+k)*(p-1)), ← Nat.mul_succ]
    congr 1
    omega
  rw [h]
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_left p (j+k))

/-- The general-prime denominator-cleared theta product, in the variables of
the book's Lemma 1.2.4. Multiplying the three cleared mixed-orbit identities
retains every zero of the theta denominator. -/
theorem thetaProduct_general (ζ a b : ℂ) (p : ℕ) (hp : Nat.Prime p)
    (ho : p % 2 = 1) (hζ : IsPrimitiveRoot ζ p)
    (j k s : ℕ) (hjp : j < p) (hkp : k < p)
    (hsum : ¬ p ∣ j + k)
    (hs : s < p) (hsol : ((j + k) * s + j) % p = 0)
    (hab : ‖a*b‖ < 1) :
    (∏ n : Fin p, ramanujanTheta (ζ^(n.val*j)*a) (ζ^(n.val*k)*b)) *
      ramanujanTheta (a^(p*(s+1))*b^(p*s)) (a^(p*(p-s-1))*b^(p*(p-s))) =
    ramanujanTheta (a^p) (b^p) *
      ramanujanTheta (a^(s+1)*b^s) (a^(p-s-1)*b^(p-s)) ^ p := by
  let A : ℂ := a^(s+1) * b^s
  let B : ℂ := a^(p-s-1) * b^(p-s)
  have hζnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hp.pos.ne'
  have hodd : Odd p := Nat.odd_iff.mpr ho
  have hqp : ‖(a*b)^p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hab hp.pos.ne'
  have hqpp : ‖(a*b)^(p*p)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hab (Nat.mul_ne_zero hp.pos.ne' hp.pos.ne')
  have hq' : ‖(a^p)*(b^p)‖ < 1 := by
    rw [← mul_pow]
    exact hqp
  have hAp : A^p = a^(p*(s+1)) * b^(p*s) := by
    dsimp [A]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (s+1) p, Nat.mul_comm s p]
  have hBp : B^p = a^(p*(p-s-1)) * b^(p*(p-s)) := by
    dsimp [B]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (p-s-1) p, Nat.mul_comm (p-s) p]
  have hAB : A*B = (a*b)^p := by
    dsimp [A, B]
    calc
      a^(s+1) * b^s * (a^(p-s-1) * b^(p-s))
          = (a^(s+1) * a^(p-s-1)) * (b^s * b^(p-s)) := mul_mul_mul_comm _ _ _ _
      _ = a^((s+1)+(p-s-1)) * b^(s+(p-s)) := by
            rw [pow_add a (s+1) (p-s-1), pow_add b s (p-s)]
      _ = a^p * b^p := by rw [show s+1+(p-s-1)=p by omega, show s+(p-s)=p by omega]
      _ = (a*b)^p := by rw [mul_pow]
  have hnegA : -A = (-a)*(a*b)^s := by
    dsimp [A]
    rw [pow_succ', mul_pow]
    ring
  have hnegB : -B = (-b)*(a*b)^(p-s-1) := by
    dsimp [B]
    generalize ht : p - s - 1 = t
    rw [show p - s = t + 1 by omega, pow_succ, mul_pow]
    ring
  have hAB3 : (a*b)*(a*b)^(p-1) = (a*b)^p := by
    calc
      (a*b)*(a*b)^(p-1) = (a*b)^1 * (a*b)^(p-1) := by rw [pow_one]
      _ = (a*b)^(1+(p-1)) := by rw [pow_add]
      _ = (a*b)^p := by congr 1; omega
  have hABnorm : ‖A*B‖ < 1 := by rw [hAB]; exact hqp
  have hABp_norm : ‖(A^p)*(B^p)‖ < 1 := by
    rw [← mul_pow, hAB, ← pow_mul]
    exact hqpp
  -- The triple-product expansion of each rotated theta.
  have hrot (n : Fin p) : ramanujanTheta (ζ^(n.val*j)*a) (ζ^(n.val*k)*b) =
      qPochhammerInfinity (-(ζ^(n.val*j)*a)) (ζ^(n.val*(j+k))*(a*b)) *
      qPochhammerInfinity (-(ζ^(n.val*k)*b)) (ζ^(n.val*(j+k))*(a*b)) *
      qPochhammerInfinity (ζ^(n.val*(j+k))*(a*b)) (ζ^(n.val*(j+k))*(a*b)) := by
    have hAB' : (ζ^(n.val*j)*a) * (ζ^(n.val*k)*b) = ζ^(n.val*(j+k))*(a*b) := by
      rw [show n.val*(j+k) = n.val*j + n.val*k by ring, pow_add]
      ring
    have hnorm : ‖(ζ^(n.val*j)*a) * (ζ^(n.val*k)*b)‖ < 1 := by
      rw [hAB', norm_mul, norm_pow, hζnorm, one_pow, one_mul]
      exact hab
    rw [theta_eq_thetaProduct_general (ζ^(n.val*j)*a) (ζ^(n.val*k)*b) hnorm]
    simp only [ramanujanThetaProduct, hAB']
  have hprod : (∏ n : Fin p, ramanujanTheta (ζ^(n.val*j)*a) (ζ^(n.val*k)*b)) =
      (∏ n : Fin p, qPochhammerInfinity (-(ζ^(n.val*j)*a)) (ζ^(n.val*(j+k))*(a*b))) *
      (∏ n : Fin p, qPochhammerInfinity (-(ζ^(n.val*k)*b)) (ζ^(n.val*(j+k))*(a*b))) *
      (∏ n : Fin p, qPochhammerInfinity (ζ^(n.val*(j+k))*(a*b)) (ζ^(n.val*(j+k))*(a*b))) := by
    simp_rw [hrot]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  -- The three cleared mixed-orbit identities.
  have hclear₁ : (∏ n : Fin p,
        qPochhammerInfinity (-(ζ^(n.val*j)*a)) (ζ^(n.val*(j+k))*(a*b))) *
      qPochhammerInfinity (((-a)*(a*b)^s)^p) ((a*b)^(p*p)) =
      qPochhammerInfinity ((-a)^p) ((a*b)^p) *
        (qPochhammerInfinity ((-a)*(a*b)^s) ((a*b)^p))^p := by
    have hsol₁ : (j + (j+k)*s) % p = 0 := by rw [Nat.add_comm]; exact hsol
    simpa [mul_neg] using
      qpoch_mixed_clear ζ (-a) (a*b) p hp hζ hab j (j+k) s hs hsum hsol₁
  have hclear₂ : (∏ n : Fin p,
        qPochhammerInfinity (-(ζ^(n.val*k)*b)) (ζ^(n.val*(j+k))*(a*b))) *
      qPochhammerInfinity (((-b)*(a*b)^(p-s-1))^p) ((a*b)^(p*p)) =
      qPochhammerInfinity ((-b)^p) ((a*b)^p) *
        (qPochhammerInfinity ((-b)*(a*b)^(p-s-1)) ((a*b)^p))^p := by
    have hs₂ : p - s - 1 < p := by omega
    have hsol₂ : (k + (j+k)*(p-s-1)) % p = 0 :=
      exceptional_residue_two p j k s hp.pos hs hsol
    simpa [mul_neg] using
      qpoch_mixed_clear ζ (-b) (a*b) p hp hζ hab k (j+k) (p-s-1) hs₂ hsum hsol₂
  have hclear₃ : (∏ n : Fin p,
        qPochhammerInfinity (ζ^(n.val*(j+k))*(a*b)) (ζ^(n.val*(j+k))*(a*b))) *
      qPochhammerInfinity (((a*b)*(a*b)^(p-1))^p) ((a*b)^(p*p)) =
      qPochhammerInfinity ((a*b)^p) ((a*b)^p) *
        (qPochhammerInfinity ((a*b)*(a*b)^(p-1)) ((a*b)^p))^p := by
    have hs₃ : p - 1 < p := by omega
    have hsol₃ : ((j+k) + (j+k)*(p-1)) % p = 0 := exceptional_residue_three p j k hp.pos
    simpa using
      qpoch_mixed_clear ζ (a*b) (a*b) p hp hζ hab (j+k) (j+k) (p-1) hs₃ hsum hsol₃
  -- The three theta identifications.
  have hE : qPochhammerInfinity ((-a)^p) ((a*b)^p) *
      qPochhammerInfinity ((-b)^p) ((a*b)^p) *
      qPochhammerInfinity ((a*b)^p) ((a*b)^p) = ramanujanTheta (a^p) (b^p) := by
    rw [theta_eq_thetaProduct_general (a^p) (b^p) hq', ramanujanThetaProduct]
    rw [Odd.neg_pow hodd a, Odd.neg_pow hodd b, mul_pow]
  have hF : qPochhammerInfinity ((-a)*(a*b)^s) ((a*b)^p) *
      qPochhammerInfinity ((-b)*(a*b)^(p-s-1)) ((a*b)^p) *
      qPochhammerInfinity ((a*b)*(a*b)^(p-1)) ((a*b)^p) = ramanujanTheta A B := by
    rw [theta_eq_thetaProduct_general A B hABnorm, ramanujanThetaProduct]
    rw [hnegA, hnegB, hAB, hAB3]
  have hDA : ((-a)*(a*b)^s)^p = -(A^p) := by
    rw [← hnegA]; exact Odd.neg_pow hodd A
  have hDB : ((-b)*(a*b)^(p-s-1))^p = -(B^p) := by
    rw [← hnegB]; exact Odd.neg_pow hodd B
  have hDAB : ((a*b)*(a*b)^(p-1))^p = A^p * B^p := by
    rw [hAB3, ← mul_pow, hAB]
  have hDbase : (a*b)^(p*p) = A^p * B^p := by
    rw [pow_mul, ← mul_pow, hAB]
  have hD : qPochhammerInfinity (((-a)*(a*b)^s)^p) ((a*b)^(p*p)) *
      qPochhammerInfinity (((-b)*(a*b)^(p-s-1))^p) ((a*b)^(p*p)) *
      qPochhammerInfinity (((a*b)*(a*b)^(p-1))^p) ((a*b)^(p*p)) =
      ramanujanTheta (A^p) (B^p) := by
    rw [theta_eq_thetaProduct_general (A^p) (B^p) hABp_norm, ramanujanThetaProduct]
    rw [hDA, hDB, hDAB, hDbase]
  -- Assemble the three cleared identities.
  rw [← hAp, ← hBp]
  have hmain : (∏ n : Fin p, ramanujanTheta (ζ^(n.val*j)*a) (ζ^(n.val*k)*b)) *
      ramanujanTheta (A^p) (B^p) =
      ramanujanTheta (a^p) (b^p) * ramanujanTheta A B ^ p := by
    rw [hprod, ← hD]
    rw [show (∏ n : Fin p, qPochhammerInfinity (-(ζ^(n.val*j)*a)) (ζ^(n.val*(j+k))*(a*b))) *
        (∏ n : Fin p, qPochhammerInfinity (-(ζ^(n.val*k)*b)) (ζ^(n.val*(j+k))*(a*b))) *
        (∏ n : Fin p, qPochhammerInfinity (ζ^(n.val*(j+k))*(a*b)) (ζ^(n.val*(j+k))*(a*b))) *
        (qPochhammerInfinity (((-a)*(a*b)^s)^p) ((a*b)^(p*p)) *
         qPochhammerInfinity (((-b)*(a*b)^(p-s-1))^p) ((a*b)^(p*p)) *
         qPochhammerInfinity (((a*b)*(a*b)^(p-1))^p) ((a*b)^(p*p))) =
        ((∏ n : Fin p, qPochhammerInfinity (-(ζ^(n.val*j)*a)) (ζ^(n.val*(j+k))*(a*b))) *
         qPochhammerInfinity (((-a)*(a*b)^s)^p) ((a*b)^(p*p))) *
        ((∏ n : Fin p, qPochhammerInfinity (-(ζ^(n.val*k)*b)) (ζ^(n.val*(j+k))*(a*b))) *
         qPochhammerInfinity (((-b)*(a*b)^(p-s-1))^p) ((a*b)^(p*p))) *
        ((∏ n : Fin p, qPochhammerInfinity (ζ^(n.val*(j+k))*(a*b)) (ζ^(n.val*(j+k))*(a*b))) *
         qPochhammerInfinity (((a*b)*(a*b)^(p-1))^p) ((a*b)^(p*p))) by ring]
    rw [hclear₁, hclear₂, hclear₃]
    rw [show (qPochhammerInfinity ((-a)^p) ((a*b)^p) *
          (qPochhammerInfinity ((-a)*(a*b)^s) ((a*b)^p))^p) *
        (qPochhammerInfinity ((-b)^p) ((a*b)^p) *
          (qPochhammerInfinity ((-b)*(a*b)^(p-s-1)) ((a*b)^p))^p) *
        (qPochhammerInfinity ((a*b)^p) ((a*b)^p) *
          (qPochhammerInfinity ((a*b)*(a*b)^(p-1)) ((a*b)^p))^p) =
        (qPochhammerInfinity ((-a)^p) ((a*b)^p) *
         qPochhammerInfinity ((-b)^p) ((a*b)^p) *
         qPochhammerInfinity ((a*b)^p) ((a*b)^p)) *
        (qPochhammerInfinity ((-a)*(a*b)^s) ((a*b)^p) *
         qPochhammerInfinity ((-b)*(a*b)^(p-s-1)) ((a*b)^p) *
         qPochhammerInfinity ((a*b)*(a*b)^(p-1)) ((a*b)^p))^p by
      rw [mul_pow, mul_pow]; ring]
    rw [hE, hF]
  exact hmain

end RNotes.P2M.PartI.Lemma124


