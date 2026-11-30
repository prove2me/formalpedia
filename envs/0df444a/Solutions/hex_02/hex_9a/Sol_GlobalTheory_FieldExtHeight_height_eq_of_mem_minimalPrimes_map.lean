-- Prove2me | solution 1 for GlobalTheory.FieldExtHeight.height_eq_of_mem_minimalPrimes_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:21.718889+00:00
-- url     : https://prove2.me/submissions/35345903-aa6e-49aa-b9a3-bc71e5b8b2df

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_40.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightMaximalLePrimeAddDim
import Definitions.hex_08.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightEqOfMemMinimalPrimesMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldExtHeight
open ReciprocityTheory.CA TensorProduct
namespace GlobalTheory.FieldExtHeight
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S] (𝔭 : Ideal R) [𝔭.IsPrime]
    (Q : Ideal S) (hQ : Q ∈ (𝔭.map (algebraMap R S)).minimalPrimes) :
    Q.height = 𝔭.height := by
  have hQp : Q.IsPrime := hQ.1.1
  have hc : Q.comap (algebraMap R S) = 𝔭 := by
    have hle : Ideal.map (algebraMap R S) 𝔭 ≤ Q := hQ.1.2
    set q := Q.comap (algebraMap R S) with hq
    have : q.IsPrime := Ideal.comap_isPrime _ _
    have : Q.LiesOver q := ⟨rfl⟩
    have hpq : 𝔭 ≤ q := Ideal.map_le_iff_le_comap.mp hle
    obtain ⟨P, hPQ, hP, hPl⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := 𝔭) Q hpq
    have hPext : Ideal.map (algebraMap R S) 𝔭 ≤ P := by
      rw [Ideal.map_le_iff_le_comap]
      exact hPl.over.le
    have hQP : Q ≤ P := hQ.2 ⟨hP, hPext⟩ hPQ
    have hPQe : P = Q := le_antisymm hPQ hQP
    subst hPQe
    exact hPl.over.symm
  have : Q.LiesOver 𝔭 := ⟨hc.symm⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown 𝔭 Q]
  have h0 : (Q.map (Ideal.Quotient.mk (𝔭.map (algebraMap R S)))).height = 0 := by
    have hQ' := hQ
    rw [Ideal.minimalPrimes_eq_comap] at hQ'
    obtain ⟨Q', hQ'm, hQ'e⟩ := hQ'
    have : Q'.IsPrime := hQ'm.1.1
    rw [← hQ'e, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact Ideal.height_eq_zero_iff.mpr hQ'm
  rw [h0, add_zero]
end GlobalTheory.FieldExtHeight
