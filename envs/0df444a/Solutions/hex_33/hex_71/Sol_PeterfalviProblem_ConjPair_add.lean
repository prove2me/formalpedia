-- Prove2me | solution 1 for PeterfalviProblem.ConjPair.add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:35:34.276799+00:00
-- url     : https://prove2.me/submissions/23152c5a-2190-4cfd-9469-b0666d56aaf4

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
section
namespace PeterfalviProblem
section PairComposition
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
private theorem conj_mul {H : Type*} [Group H] {x b₁ b₂ c₁ c₂ : H}
    (h₁ : x * b₁ * x⁻¹ = c₁) (h₂ : x * b₂ * x⁻¹ = c₂) : x * (b₁ * b₂) * x⁻¹ = c₁ * c₂ := by
  rw [← h₁, ← h₂]; group
namespace ConjPair
variable {data : Witness p q G} {e : ℕ}
private theorem layer_split (data : Witness p q G) (i : ℕ)
    {x y z : GaloisField p q} (h : x = y + z) :
    layerFieldHom data i (Multiplicative.ofAdd x)
      = layerFieldHom data i (Multiplicative.ofAdd y) *
        layerFieldHom data i (Multiplicative.ofAdd z) := by
  subst h
  rw [ofAdd_add]
  exact map_mul _ _ _
end ConjPair
end PairComposition
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.ConjPair
variable {data : Witness p q G} {e : ℕ}
namespace PeterfalviProblem.ConjPair
theorem _root_.solution {s₁ s₁' s₂ s₂' : GaloisField p q} (h₁ : ConjPair data e s₁ s₁')
    (h₂ : ConjPair data e s₂ s₂') : ConjPair data e (s₁ + s₂) (s₁' + s₂') := by
  intro v hv hv0
  rw [layer_split data 1 (show (s₁ + s₂) * v ^ e = s₁ * v ^ e + s₂ * v ^ e by ring),
    layer_split data 1 (show (s₁' + s₂') * v ^ e = s₁' * v ^ e + s₂' * v ^ e by ring)]
  exact conj_mul (h₁ v hv hv0) (h₂ v hv hv0)
end PeterfalviProblem.ConjPair
