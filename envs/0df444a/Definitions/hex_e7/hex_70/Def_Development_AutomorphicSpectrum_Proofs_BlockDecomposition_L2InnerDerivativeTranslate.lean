-- Prove2me | Definitions.hex_e7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerDerivativeTranslate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2InnerDerivativeTranslate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:18:56.66823+00:00
-- url     : https://prove2.me/theorems/e770113c-e8e6-5115-aad7-5f40b6eaab4a
-- title:
--   L2 Inner Derivative Translate
-- statement:
--   Definitions and structural lemmas for L2 Inner Derivative Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/L2InnerDerivativeTranslate.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.TransDeriv
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G}
variable [μ.IsMulLeftInvariant]
variable [μ.IsMulRightInvariant] [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]
end GlobalTheory.CompanionTheory.TransDeriv


