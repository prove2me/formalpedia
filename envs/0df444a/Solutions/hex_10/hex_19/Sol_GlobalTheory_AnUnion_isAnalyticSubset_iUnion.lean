-- Prove2me | solution 1 for GlobalTheory.AnUnion.isAnalyticSubset_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:26:34.559632+00:00
-- url     : https://prove2.me/submissions/b5d11b4d-f04b-4544-99c1-69109a43a506

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAnalyticInFiniteUnion
import Theorems.hex_78.hex_0d.Thm_GlobalTheory_AnUnion_isAnalyticSubset_union
import Theorems.hex_a1.hex_21.Thm_P2M_GlobalTheory_AnUnion_isAnalyticSubset_empty__f2b65b4a9792

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AnUnion
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
variable {d : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.AnUnion
theorem _root_.solution {A : FinHolAtlas d X} : ∀ (r : ℕ) (Zs : Fin r → Set X),
    (∀ i, A.IsAnalyticSubset (Zs i)) → A.IsAnalyticSubset (⋃ i, Zs i)
  | 0, Zs, _ => by simpa using isAnalyticSubset_empty' A
  | r + 1, Zs, h => by
    rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
    exact isAnalyticSubset_union (h 0) (solution r _ fun i => h i.succ)
end GlobalTheory.AnUnion
