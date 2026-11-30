-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.coeff_idealHilbertPoly_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:18:57.160867+00:00
-- url     : https://prove2.me/submissions/dafc534a-5023-409e-9d2e-0db30c93e5ac

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
import Theorems.hex_06.hex_04.Thm_GlobalTheory_ChowHt_Associativity_localLength_eq_zero
import Theorems.hex_81.hex_ae.Thm_GlobalTheory_ChowHt_Associativity_lenAt_of_isPrime
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_ChowHt_Associativity_lenAt_eq_colon_add_sup
import Theorems.hex_eb.hex_df.Thm_GlobalTheory_ChowHt_Associativity_ringKrullDim_quotient_mono
import Theorems.hex_b8.hex_cf.Thm_GlobalTheory_ChowHt_Associativity_ringKrullDim_quotient_add_one_le
import Theorems.hex_85.hex_c2.Thm_GlobalTheory_ChowHt_localLength_self
import Theorems.hex_1e.hex_89.Thm_GlobalTheory_coeff_comp_X_sub_C_rat
import Theorems.hex_b7.hex_0b.Thm_GlobalTheory_degree_idealHilbertPoly_lt
import Theorems.hex_a5.hex_d2.Thm_GlobalTheory_exists_form_lt_sup_lt_colon
import Theorems.hex_3b.hex_da.Thm_GlobalTheory_exists_ringKrullDim_quotient_mvPolynomial_eq_nat
import Theorems.hex_fa.hex_29.Thm_GlobalTheory_idealHilbertPoly_eq_sup_add_colon
import Theorems.hex_5a.hex_17.Thm_GlobalTheory_idealHilbertPoly_top
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_isHomogeneous_colon_singleton
import Theorems.hex_5c.hex_31.Thm_GlobalTheory_isHomogeneous_sup_span_singleton
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk



set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {k : Type} [Field k] {N : ℕ}
local notation "S" => MvPolynomial (Fin N) k
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution {J : Ideal S} {e : ℕ}
    (hd : ringKrullDim (S ⧸ J) ≤ (e + 1 : ℕ)) (T : Finset (Ideal S))
    (hT : ∀ Q ∈ T, Q ∈ J.minimalPrimes ∧ ringKrullDim (S ⧸ Q) = (e + 1 : ℕ))
    (hT' : ∀ Q ∈ J.minimalPrimes, ringKrullDim (S ⧸ Q) = (e + 1 : ℕ) → Q ∈ T)
    (I : Ideal S) (hI : I.IsHomogeneous (homogeneousSubmodule (Fin N) k)) (hJI : J ≤ I) :
    (idealHilbertPoly I).coeff e = ∑ Q ∈ T, (lenAt I Q : ℚ) * (idealHilbertPoly Q).coeff e := by
  induction I using IsNoetherian.induction with
  | _ I ih =>
  have hdI : ringKrullDim (S ⧸ I) ≤ (e + 1 : ℕ) := (ringKrullDim_quotient_mono hJI).trans hd
  by_cases htop : I = ⊤
  · subst htop
    rw [idealHilbertPoly_top, Polynomial.coeff_zero]
    symm
    refine Finset.sum_eq_zero fun Q hQ => ?_
    haveI : Ideal.IsPrime Q := (hT Q hQ).1.1.1
    rw [lenAt_of_isPrime, localLength_eq_zero (fun h => Ideal.IsPrime.ne_top ‹_› (top_le_iff.1 h))]
    simp
  by_cases hp : Ideal.IsPrime I
  · haveI := hp
    by_cases hdim : ringKrullDim (S ⧸ I) = (e + 1 : ℕ)
    ·
      have hIT : I ∈ T := by
        refine hT' I ?_ hdim
        obtain ⟨Q', hQ', hle⟩ := Ideal.exists_minimalPrimes_le hJI
        haveI : Q'.IsPrime := hQ'.1.1
        rcases hle.eq_or_lt with rfl | hlt
        · exact hQ'
        · have h1 := ringKrullDim_quotient_add_one_le hlt
          have h2 := ringKrullDim_quotient_mono hQ'.1.2
          have h3 := (h1.trans h2).trans hd
          rw [hdim] at h3
          exact absurd h3 (by exact_mod_cast (by omega : ¬ (e + 1 + 1 ≤ e + 1)))
      rw [Finset.sum_eq_single_of_mem I hIT]
      · rw [lenAt_of_isPrime, localLength_self]
        simp
      · intro Q hQ hne
        haveI : Ideal.IsPrime Q := (hT Q hQ).1.1.1
        have hnle : ¬ I ≤ Q := fun hle =>
          hne (le_antisymm ((hT Q hQ).1.2 ⟨hp, hJI⟩ hle) hle)
        rw [lenAt_of_isPrime, localLength_eq_zero hnle]
        simp
    ·
      obtain ⟨δ, hδ⟩ := exists_ringKrullDim_quotient_mvPolynomial_eq_nat htop
      have hδe : δ ≤ e := by
        have h1 : δ ≤ e + 1 := by rw [hδ] at hdI; exact_mod_cast hdI
        have h2 : δ ≠ e + 1 := fun h => hdim (by rw [hδ, h])
        omega
      have hco : (idealHilbertPoly I).coeff e = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt
          (degree_idealHilbertPoly_lt hI (m := e) (by rw [hδ]; exact_mod_cast hδe))
      rw [hco]
      symm
      refine Finset.sum_eq_zero fun Q hQ => ?_
      haveI : Ideal.IsPrime Q := (hT Q hQ).1.1.1
      have hnle : ¬ I ≤ Q := fun hle => by
        have := ringKrullDim_quotient_mono hle
        rw [(hT Q hQ).2, hδ] at this
        have h3 : e + 1 ≤ δ := by exact_mod_cast this
        omega
      rw [lenAt_of_isPrime, localLength_eq_zero hnle]
      simp
  · obtain ⟨d, f, hf, h1, h2⟩ := exists_form_lt_sup_lt_colon hI htop hp
    have hJ₁ := isHomogeneous_sup_span_singleton hI hf
    have hJ₂ := isHomogeneous_colon_singleton hI hf
    have hdeg : (idealHilbertPoly (Submodule.colon I {f})).degree ≤ (e : ℕ) := by
      have := degree_idealHilbertPoly_lt hJ₂
        ((ringKrullDim_quotient_mono h2.le).trans hdI)
      exact (Polynomial.degree_le_iff_coeff_zero _ _).2 fun m hm =>
        (Polynomial.degree_lt_iff_coeff_zero _ _).1 this m (by
          have : e < m := by exact_mod_cast hm
          omega)
    rw [idealHilbertPoly_eq_sup_add_colon hI hf, Polynomial.coeff_add,
      coeff_comp_X_sub_C_rat hdeg, ih _ h1 hJ₁ (hJI.trans h1.le), ih _ h2 hJ₂ (hJI.trans h2.le),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [lenAt_eq_colon_add_sup (hT Q hQ).1 hJI f]
    push_cast
    ring
end GlobalTheory.ChowHt.Associativity
