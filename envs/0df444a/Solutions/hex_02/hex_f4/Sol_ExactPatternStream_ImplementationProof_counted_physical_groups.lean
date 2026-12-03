-- Prove2me | solution 1 for ExactPatternStream.ImplementationProof.counted_physical_groups
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:57:04.904685+00:00
-- url     : https://prove2.me/submissions/a5f6b6ef-dbf3-447c-a705-e72e49abc776

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation
import Theorems.hex_4b.hex_ad.Thm_ExactPatternStream_ImplementationProof_counted_child_bounds
import Theorems.hex_d8.hex_d1.Thm_ExactPatternStream_ImplementationProof_counted_group_open_bounds
import Theorems.hex_38.hex_85.Thm_ExactPatternStream_ImplementationProof_physical_row_call_sites
import Theorems.hex_2e.hex_75.Thm_ExactPatternStream_ImplementationProof_placed_group_child

/- Stage.CountedCompleteMachine -/
section
namespace ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof SeedRow OnlineReport MeasureTheory MainProof
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
attribute [local irreducible] countedPhysicalProgram patternSweepProgram normalizedPhysicalRow learnedReadAddress

theorem counted_physical_groups : CountedPhysicalGroups := by
  intro k
  obtain ⟨U,limits⟩:=counted_child_bounds k
  obtain ⟨V,opening⟩:=counted_group_open_bounds k
  let M:=2*(64*(k+1)+33)
  refine ⟨U+V+M,?_⟩
  intro cw big σ P T hm mn twice hn alpha _ s ω
  let B:=seededBuild P T s
  have enough : M*ell T.length≤ cw*ell T.length:=Nat.mul_le_mul_right _ (show M≤ cw by omega)
  have placed {entry : ℕ} (site : PatternNormalizedAt countedPhysicalProgram entry physicalShortRow physicalLongRow)
      (h i : ℕ) (live : h≤ topIndex B) (hi : i< h):=
    placed_group_child P T s hm mn twice hn alpha enough hi live countedPhysicalProgram ω site
      (limits cw (by omega) P T s hm mn twice hn alpha h live i hi)
      (opening cw (by omega) P T s hm mn twice hn alpha h live i hi)
  constructor
  · dsimp only
    intro h live i hi
    exact placed physical_row_call_sites.1.1 h i live hi _ _ _ (Or.inl ⟨rfl,rfl,rfl⟩)
  · dsimp only
    intro i hi
    exact placed physical_row_call_sites.2.1 _ i le_rfl hi _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩)

end ExactPatternStream.ImplementationProof
end

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof SeedRow OnlineReport MeasureTheory MainProof

theorem solution : CountedPhysicalGroups :=
  @ExactPatternStream.ImplementationProof.counted_physical_groups
