-- Prove2me | Definitions.hex_3b.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteVectorsDense
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFiniteVectorsDense
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:02:33.2815+00:00
-- url     : https://prove2.me/theorems/3b8cf8f5-0bda-5e1b-bd11-82d60314dd23
-- title:
--   KFinite Vectors Dense
-- statement:
--   Definitions and structural lemmas for KFinite Vectors Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KFiniteVectorsDense.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompactSpaceMaximalCompactUnitaryInfinite
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
namespace GlobalTheory.CompanionTheory.DenseKFin
section Fixed
variable {X Γ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [Group Γ]
end Fixed
section Nonarch
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
end Nonarch
section Abstract
variable {G X A K : Type} [Group G] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
end Abstract
section Concrete
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end Concrete
end GlobalTheory.CompanionTheory.DenseKFin
end


