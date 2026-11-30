-- Prove2me | solution 1 for GlobalTheory.IotaDet.minpoly_separable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:54:16.187756+00:00
-- url     : https://prove2.me/submissions/c4bbf72d-9613-46f6-8776-3a86545688d0

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_78.hex_a6.Thm_GlobalTheory_IotaDet_padic_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution {p : ℕ} [Fact p.Prime] {C Λ : Type} [Field C] [CharZero C] [CommRing Λ]
    [IsDomain Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] (j : ℤ_[p] →+* C) (a : Λ) :
    ((minpoly ℤ_[p] a).map j).Separable := by
  have hint : IsIntegral ℤ_[p] a := IsIntegral.of_finite _ a
  have h1 : Irreducible ((minpoly ℤ_[p] a).map (algebraMap ℤ_[p] ℚ_[p])) :=
    ((minpoly.monic hint).irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).1
      (minpoly.irreducible hint)
  have h2 := h1.separable.map (f := IsFractionRing.lift (K := ℚ_[p]) (padic_injective j))
  rw [Polynomial.map_map] at h2
  have e : (IsFractionRing.lift (K := ℚ_[p]) (padic_injective j)).comp (algebraMap ℤ_[p] ℚ_[p]) = j := by
    ext x
    exact IsFractionRing.lift_algebraMap (padic_injective j) x
  rwa [e] at h2
end GlobalTheory.IotaDet
