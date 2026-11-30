-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.ColRecProof.mem_patSet_remove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:05:30.038916+00:00
-- url     : https://prove2.me/submissions/82ca75f1-c22f-43ad-8ded-bac4835e863b

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
namespace GlobalTheory.CompanionTheory.TyFin.ColRecProof
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {Φ Φ' : ι → ι → Prop} {p q : ι}
    (hne : p ≠ q) (hiff : ∀ i j, Φ' i j ↔ Φ i j ∧ ¬ (i = p ∧ j = q)) (hpq : Φ p q) (u : GL ι K) :
    u ∈ patSet K Φ' ↔ u ∈ patSet K Φ ∧ (u : Matrix ι ι K) p q = 0 := by
  constructor
  · intro h
    refine ⟨fun i j => ⟨(h i j).1, fun hij hn => (h i j).2 hij fun h' => hn ((hiff i j).1 h').1⟩, ?_⟩
    exact (h p q).2 hne fun h' => ((hiff p q).1 h').2 ⟨rfl, rfl⟩
  · rintro ⟨h, h0⟩ i j
    refine ⟨(h i j).1, fun hij hn => ?_⟩
    by_cases hΦ : Φ i j
    · have : i = p ∧ j = q := by
        by_contra hc
        exact hn ((hiff i j).2 ⟨hΦ, hc⟩)
      rw [this.1, this.2]; exact h0
    · exact (h i j).2 hij hΦ
end GlobalTheory.CompanionTheory.TyFin.ColRecProof
