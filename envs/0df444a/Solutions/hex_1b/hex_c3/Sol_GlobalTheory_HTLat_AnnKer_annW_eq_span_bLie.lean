-- Prove2me | solution 1 for GlobalTheory.HTLat.AnnKer.annW_eq_span_bLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:59:39.890191+00:00
-- url     : https://prove2.me/submissions/303a88bd-2d16-4cb4-b109-1778363439a5

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_1c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallDual
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAnnihilator
import Theorems.hex_f2.hex_59.Thm_GlobalTheory_HTLat_KerPerp_mem_W_iff
import Theorems.hex_85.hex_24.Thm_GlobalTheory_HTLat_Point_finrank_V
import Theorems.hex_7a.hex_c8.Thm_GlobalTheory_HTLat_Point_pairV_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.AnnKer
namespace GlobalTheory.HTLat.AnnKer
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] (Λ : Type) [CommRing Λ] [StarRing Λ] (P : Point p v O Λ), (∀ x : P.V, (∀ y ∈ P.W, P.pairV x y = 0) ↔ x ∈ Submodule.span C (Set.range P.bLie)) ∧ Module.finrank C (Submodule.span C (Set.range P.bLie)) + Module.finrank C P.W = 2 * P.A.g := by
  intro p _ C _ _ _ v O _ _ _ _ _ _ _ Λ _ _ P
  set L := Submodule.span C (Set.range P.bLie) with hL
  have hWL : P.W = P.pairV.orthogonal L := by
    ext x
    rw [KerPerp.mem_W_iff p C v O Λ P x, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h n hn
      have : L ≤ LinearMap.ker (P.pairV.flip x) := Submodule.span_le.2 (by
        rintro _ ⟨z, rfl⟩
        exact h z)
      exact this hn
    · intro h y
      exact h _ (Submodule.subset_span ⟨y, rfl⟩)
  have hl : ∀ w : P.V, (∀ y, P.pairV w y = 0) → w = 0 := fun w hw =>
    P.eq_of_pairV fun t => by rw [hw, map_zero, LinearMap.zero_apply]
  have hnd : P.pairV.Nondegenerate :=
    ⟨hl, fun w hw => hl w fun y => by rw [P.pairV_swap, hw, neg_zero]⟩
  have hrefl : P.pairV.IsRefl := fun x y h => by rw [P.pairV_swap, h, neg_zero]
  refine ⟨fun x => ?_, ?_⟩
  · rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl L, ← hWL,
      LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun h n hn => ?_, fun h y hy => ?_⟩
    · exact hrefl _ _ (h n hn)
    · exact hrefl _ _ (h y hy)
  · have ho := LinearMap.BilinForm.finrank_orthogonal hnd L
    rw [← hWL, P.finrank_V] at ho
    have hle : Module.finrank C L ≤ 2 * P.A.g := P.finrank_V ▸ Submodule.finrank_le L
    omega
end GlobalTheory.HTLat.AnnKer
