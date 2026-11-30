-- Prove2me | solution 1 for APSCounting893.Main.finite_field_scalar_under_root_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:46:16.534767+00:00
-- url     : https://prove2.me/submissions/10079d64-8d58-40db-b166-2842b4e6ff8d

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_field_scalar_under_root_embedding_proof
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    (K : Type) [Field K] (σ : ZMod p →+* K)
    (β : K) (hβ : f.eval₂ σ β=0) :
    ∃ φ : (CoefficientPresentation.finite p hp f hf).Field →+* K,
      Function.Injective φ ∧
      φ (CoefficientPresentation.finite p hp f hf).generator=β ∧
      ∀ cs : List ℚ,(CoefficientPresentation.finite p hp f hf).ValidScalar cs →
        φ ((CoefficientPresentation.finite p hp f hf).scalar cs)=
          ∑ i ∈ Finset.range cs.length,(cs[i]!.num : K)*β^i := by
  classical
  let P := CoefficientPresentation.finite p hp f hf
  let φ : P.Field →+* K := AdjoinRoot.lift σ β hβ
  have hGenerator : φ P.generator=β := AdjoinRoot.lift_root hβ
  refine ⟨φ,φ.injective,hGenerator,?_⟩
  intro cs hValid
  change φ (∑ i ∈ Finset.range cs.length,
      ((cs[i]!.num : P.Field)/(cs[i]!.den : P.Field))*P.generator^i)=_
  simp only [map_sum,map_mul,map_div₀,map_intCast,map_natCast,map_pow,hGenerator]
  apply Finset.sum_congr rfl
  intro i hi
  have hMem : cs[i]!∈cs := by
    rw [getElem!_pos cs i (Finset.mem_range.mp hi)]
    exact List.getElem_mem _
  have hDen : cs[i]!.den=1 := (hValid.2 _ hMem).1
  rw [hDen,Nat.cast_one,div_one]
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    (K : Type) [Field K] (σ : ZMod p →+* K)
    (β : K) (hβ : f.eval₂ σ β=0) :
    ∃ φ : (CoefficientPresentation.finite p hp f hf).Field →+* K,
      Function.Injective φ ∧
      φ (CoefficientPresentation.finite p hp f hf).generator=β ∧
      ∀ cs : List ℚ,(CoefficientPresentation.finite p hp f hf).ValidScalar cs →
        φ ((CoefficientPresentation.finite p hp f hf).scalar cs)=
          ∑ i ∈ Finset.range cs.length,(cs[i]!.num : K)*β^i := by
  exact APSCounting893.Main.finite_field_scalar_under_root_embedding_proof p hp f hf K σ β hβ
