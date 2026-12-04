-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.pp_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:47.785425+00:00
-- url     : https://prove2.me/submissions/3282f77a-fe1d-4901-af34-4313d0588152

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
namespace Formalism.L2.SG.LoopsCut
theorem _root_.solution (k : ℕ) (hk : ∀ t t', X.s0 t t' ≤ k) :
    RowsOther.PP X ⊆ (⋃ s ∈ Finset.Icc 2 k, bigS X s) ∪ X.nsc X.genSet := by
  intro p hp
  unfold RowsOther.PP at hp
  rcases (Set.mem_union _ _ _).1 hp with h | h
  · have h' : p ∈ X.allPairs X.nzSet ∧ 2 ≤ X.s0 p.1 p.2 := h
    left
    refine Set.mem_iUnion₂.2 ⟨X.s0 p.1 p.2, Finset.mem_Icc.2 ⟨h'.2, hk p.1 p.2⟩, ?_⟩
    show p ∈ X.allPairs X.nzSet ∧ X.s0 p.1 p.2 = X.s0 p.1 p.2
    exact ⟨h'.1, rfl⟩
  · right
    exact h
end Formalism.L2.SG.LoopsCut
