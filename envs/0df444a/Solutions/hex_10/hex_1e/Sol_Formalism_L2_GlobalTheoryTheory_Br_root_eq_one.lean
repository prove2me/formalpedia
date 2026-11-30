-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.root_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:08.313484+00:00
-- url     : https://prove2.me/submissions/a7599929-8669-4a35-86dc-d80cd8d86ef7

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Mathlib
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (P : Ideal (𝓞 E)) (T k : ℕ) (b : 𝓞 E) (hT : T.Prime) (hP : P.IsPrime)
    (hTP : (T : 𝓞 E) ∈ P) (hk : 0 < k) (hb : b ^ k = 1) (hb1 : b - 1 ∈ P) (hdeg : Module.finrank ℚ E < T - 1) : b = 1 := by
  by_contra hne
  have hfin : IsOfFinOrder b := isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, hb⟩
  have hd1 : orderOf b ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.1 h1)
  obtain ⟨q, hq, e, he⟩ := Nat.exists_prime_and_dvd hd1
  have hη : IsPrimitiveRoot (b ^ e) q :=
    (IsPrimitiveRoot.orderOf b).pow hfin.orderOf_pos (by rw [he, mul_comm])
  have hbP : Ideal.Quotient.mk P b = 1 := by
    rw [← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
    exact hb1
  have hqP : (q : 𝓞 E) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h0 := congrArg (Ideal.Quotient.mk P) (hη.geom_sum_eq_zero hq.one_lt)
    simpa [map_sum, map_pow, hbP] using h0
  have hTq : T = q := by
    by_contra hne'
    have hcop : Nat.Coprime T q := (Nat.coprime_primes hT hq).2 hne'
    have key : ((Nat.gcd T q : ℤ) : 𝓞 E) =
        (T : 𝓞 E) * (Nat.gcdA T q : 𝓞 E) + (q : 𝓞 E) * (Nat.gcdB T q : 𝓞 E) := by
      rw [Nat.gcd_eq_gcd_ab]
      push_cast
      ring
    rw [hcop.gcd_eq_one] at key
    have h1 : (1 : 𝓞 E) ∈ P := by
      have h := P.add_mem (P.mul_mem_right (Nat.gcdA T q : 𝓞 E) hTP)
        (P.mul_mem_right (Nat.gcdB T q : 𝓞 E) hqP)
      rw [← key] at h
      simpa using h
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 h1)
  have hηE : IsPrimitiveRoot (algebraMap (𝓞 E) E (b ^ e)) T := by
    rw [hTq]
    exact hη.map_of_injective (IsFractionRing.injective (𝓞 E) E)
  have hdg := minpoly.natDegree_le (A := ℚ) (algebraMap (𝓞 E) E (b ^ e))
  rw [← Polynomial.cyclotomic_eq_minpoly_rat hηE hT.pos, Polynomial.natDegree_cyclotomic,
    Nat.totient_prime hT] at hdg
  omega
end Formalism.L2.GlobalTheoryTheory.Br
