-- Prove2me | solution 1 for PeterfalviProblem.FrobFam.edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:54:40.682367+00:00
-- url     : https://prove2.me/submissions/63070f1e-208d-43ce-8cb3-aa75d018ba39

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_97.hex_3b.Thm_PeterfalviProblem_skewPair_edge
import Theorems.hex_7a.hex_03.Thm_PeterfalviProblem_paley_frobenius_iterate
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.normOneVal_pow


section
namespace PeterfalviProblem
section SkewCalculus
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace SkewPair
variable {data : Witness p q G} {e : ℕ}
end SkewPair
private theorem normOneVal_sub_pow_frobenius (j k : ℕ) (x y : normOneUnits p q) :
    normOneVal (x ^ p ^ j) ^ k - normOneVal (y ^ p ^ j) ^ k
      = (normOneVal x ^ k - normOneVal y ^ k) ^ p ^ j := by
  rw [normOneVal_pow, normOneVal_pow, pow_right_comm (normOneVal x) (p ^ j) k,
    pow_right_comm (normOneVal y) (p ^ j) k, ← sub_pow_char_pow]
namespace FrobFam
variable {data : Witness p q G} {e : ℕ}
end FrobFam
end SkewCalculus
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.FrobFam
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.FrobFam
theorem _root_.solution (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {p₀ p₁ r₀ r₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1) :
    FrobFam data e (normOneVal r₀ ^ e - normOneVal p₀ ^ e)
      (normOneVal r₁ ^ e - normOneVal p₁ ^ e)
      (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
      (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) := by
  intro j
  have he := skewPair_edge data hp hq hexp _ _ _ _ (paley_frobenius_iterate hpp j)
    (paley_frobenius_iterate hrr j)
  rw [normOneVal_sub_pow_frobenius j e r₀ p₀, normOneVal_sub_pow_frobenius j e r₁ p₁,
    normOneVal_sub_pow_frobenius j (e * e) p₁ p₀,
    normOneVal_sub_pow_frobenius j (e * e) r₁ r₀] at he
  exact he
end PeterfalviProblem.FrobFam
