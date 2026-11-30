-- Prove2me | solution 1 for RSListDecodingCapacity.AllRates.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:28:49.034244+00:00
-- url     : https://prove2.me/submissions/c1ced980-76ba-4a85-9771-1b437c1eb979

import Mathlib
import Definitions.hex_64.hex_e4.Def_RSListDecodingCapacity_AllRates_LocalRank

open MvPolynomial

namespace RSListDecodingCapacity.AllRates

end RSListDecodingCapacity.AllRates

open RSListDecodingCapacity.AllRates

theorem solution (q : ℕ) (hq : q.Prime) (d m W : ℕ) (hd : 1 ≤ d)
    (F : Vspace (ZMod q) d m W) (r h : ℕ) (hrh : m ≤ r + d * h)
    (hdiv : ∃ G : MvPolynomial (UVar d) (ZMod q),
      F.1 - X UVar.T ^ r * Eelt (ZMod q) d ^ h * G ∈
        Ideal.span {(X UVar.T : MvPolynomial (UVar d) (ZMod q)) ^ m}) :
    F ∈ LinearMap.ker (Gamma (ZMod q) d m W) := by
  obtain ⟨G, hG⟩ := hdiv
  rw [Ideal.mem_span_singleton] at hG
  obtain ⟨H, hH⟩ := hG
  have hF : F.1 = X UVar.T ^ r * Eelt (ZMod q) d ^ h * G + X UVar.T ^ m * H := by
    rw [← hH]; ring
  have hE : rewriteE (ZMod q) d (Eelt (ZMod q) d) = X LVar.E := by
    simp [Eelt, rewriteE, map_sub, map_sum, map_mul, map_pow]
  rw [LinearMap.mem_ker]
  funext s
  have hs1 : s.1 LVar.T + d * s.1 LVar.E < m := s.2.1
  show coeff s.1 (rewriteE (ZMod q) d F.1) = 0
  rw [hF, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hE]
  have hT : rewriteE (ZMod q) d (X UVar.T) = X LVar.T := by simp [rewriteE]
  rw [hT, coeff_add]
  have e1 : (X LVar.T : MvPolynomial (LVar d) (ZMod q)) ^ r * X LVar.E ^ h =
      monomial (Finsupp.single LVar.T r + Finsupp.single LVar.E h) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  have e2 : (X LVar.T : MvPolynomial (LVar d) (ZMod q)) ^ m =
      monomial (Finsupp.single LVar.T m) 1 := by
    rw [X_pow_eq_monomial]
  rw [e1, e2, coeff_monomial_mul', coeff_monomial_mul', if_neg, if_neg, add_zero]
  · intro hle
    have := hle LVar.T
    simp at this
    omega
  · intro hle
    have h1 := hle LVar.T
    have h2 := hle LVar.E
    simp at h1 h2
    have : d * h ≤ d * s.1 LVar.E := Nat.mul_le_mul_left d h2
    omega

