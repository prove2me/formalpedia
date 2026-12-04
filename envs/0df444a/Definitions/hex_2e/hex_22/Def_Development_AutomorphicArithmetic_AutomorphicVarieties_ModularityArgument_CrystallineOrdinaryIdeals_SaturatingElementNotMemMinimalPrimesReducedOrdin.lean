-- Prove2me | Definitions.hex_2e.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatingElementNotMemMinimalPrimesReducedOrdin
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatingElementNotMemMinimalPrimesReducedOrdin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:29:37.052484+00:00
-- url     : https://prove2.me/theorems/2e22398c-2972-5c8e-a3bd-24d630c9c6e1
-- title:
--   Saturating Element Not Mem Minimal Primes Reduced Ordin
-- statement:
--   Definitions and structural lemmas for Saturating Element Not Mem Minimal Primes Reduced Ordin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/SaturatingElementNotMemMinimalPrimesReducedOrdin.lean

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
namespace GlobalTheory.OrdLoc
theorem mem_IY_of_del_mul_mem {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O]
    [Algebra ℤ_[l] O] (D : Dat3 l O) (U : D.Univ) {a : U.R}
    (h : del D U.r.hom * a ∈ IY D U) : a ∈ IY D U := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [pow_succ, mul_assoc]; exact hn⟩
theorem del_notMem_of_mem_minimalPrimes_Icr : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O]
    [Algebra ℤ_[l] O] (D : Dat3 l O) (U : D.Univ), ∀ P ∈ (GlobalTheory.OrdLoc.Icr D U).minimalPrimes,
    GlobalTheory.OrdLoc.del D U.r.hom ∉ P := by
  intro l _ O _ _ _ D U P hP hd
  rw [Icr, Ideal.radical_minimalPrimes] at hP
  obtain ⟨y, hy, hxy⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP hd
  exact hy (mem_IY_of_del_mul_mem D U hxy)
end GlobalTheory.OrdLoc
example : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O) (U : D.Univ), ∀ P ∈ (GlobalTheory.OrdLoc.Icr D U).minimalPrimes, GlobalTheory.OrdLoc.del D U.r.hom ∉ P := GlobalTheory.OrdLoc.del_notMem_of_mem_minimalPrimes_Icr


