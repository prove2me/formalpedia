-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.locFree_stdLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:48:50.214378+00:00
-- url     : https://prove2.me/submissions/a5fde8d5-2e6f-422a-9bc1-4008a78aa77c

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Theorems.hex_d6.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_mem_stdLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness
theorem _root_.solution (R : Subalgebra o Ω) (m : ℕ) : LocFree R m (stdLat R (Fin m)) := by
  classical
  refine ⟨fun a ha e he => ?_, 1, fun _ => 1, fun _ => 1, fun _ => R.one_mem, fun _ => R.one_mem,
    by simp, fun _ => ?_⟩
  · rw [mem_stdLat] at he ⊢
    intro j
    simpa using R.mul_mem ha (he j)
  · refine ⟨fun q => (Pi.basisFun Ω (Fin m)) q, (Pi.basisFun Ω (Fin m)).linearIndependent,
      (Pi.basisFun Ω (Fin m)).span_eq, fun e => ?_⟩
    have hsum : ∀ a : Fin m → Ω, (∑ q, a q • (Pi.basisFun Ω (Fin m)) q) = a := by
      intro a
      simpa using (Pi.basisFun Ω (Fin m)).sum_repr a
    constructor
    · rintro ⟨_, hn⟩
      simp only [one_pow, one_smul] at hn
      exact ⟨e, fun q => ⟨0, by simpa using (mem_stdLat R).1 hn q⟩, (hsum e).symm⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨0, ?_⟩
      rw [hsum, pow_zero, one_smul, mem_stdLat]
      intro q
      obtain ⟨n, hn⟩ := ha q
      simpa using hn
end GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness
