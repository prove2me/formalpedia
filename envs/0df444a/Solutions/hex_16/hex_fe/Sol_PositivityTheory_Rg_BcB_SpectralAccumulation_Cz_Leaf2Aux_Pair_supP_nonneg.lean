-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair.supP_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:22.847344+00:00
-- url     : https://prove2.me/submissions/8988e59d-5483-46c7-8f2f-203c8dd08bd6

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_c3.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_IntegrableDescendSupP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate Filter Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux
open PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
omit [IsTotallyComplex E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
theorem _root_.solution (K : Set (GA E N)) (f g : GA E N → ℂ) (y : GA E N) : 0 ≤ supP K f g y :=
  Real.sSup_nonneg (by rintro _ ⟨k, -, rfl⟩; positivity)
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Pair
