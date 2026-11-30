-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.exists_fg_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:38:52.186144+00:00
-- url     : https://prove2.me/submissions/97ff8c2e-9e04-42f8-a453-96f714e8eea8

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxSupRight
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Definitions.hex_a6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGenerators
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerIndex
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution {N Y I : Submodule R W} (hN : N.FG) (h : N ≤ Y ⊔ I) :
    ∃ G : Submodule R W, G.FG ∧ G ≤ Y ∧ G ⊔ I = N ⊔ I := by
  obtain ⟨s, rfl⟩ := hN
  have : ∀ x : s, ∃ y ∈ Y, ∃ i ∈ I, y + i = x := fun x =>
    Submodule.mem_sup.1 (h (Submodule.subset_span x.2))
  choose y hy i hi e using this
  refine ⟨Submodule.span R (Set.range y), Submodule.fg_span (Set.finite_range y),
    Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact hy x), le_antisymm ?_ ?_⟩
  · refine sup_le (Submodule.span_le.2 ?_) le_sup_right
    rintro _ ⟨x, rfl⟩
    rw [eq_sub_of_add_eq (e x)]
    exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span x.2)) (Submodule.mem_sup_right (hi x))
  · refine sup_le (Submodule.span_le.2 ?_) le_sup_right
    intro x hx
    have := e ⟨x, hx⟩
    simp only at this
    rw [← this]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, rfl⟩) (hi _)
end GlobalTheory.DegCnt.InnerIndex
