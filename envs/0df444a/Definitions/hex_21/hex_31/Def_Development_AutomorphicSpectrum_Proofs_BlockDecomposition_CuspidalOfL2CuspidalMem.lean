-- Prove2me | Definitions.hex_21.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalOfL2CuspidalMem
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalOfL2CuspidalMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:19:47.503135+00:00
-- url     : https://prove2.me/theorems/21317067-1f15-5aa5-9307-a247a9aa8977
-- title:
--   Cuspidal Of L2 Cuspidal Mem
-- statement:
--   Definitions and structural lemmas for Cuspidal Of L2 Cuspidal Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalOfL2CuspidalMem.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpLiftL2DiscreteQuotientOnCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped ENNReal Pointwise
noncomputable section
namespace GlobalTheory.CompanionTheory.CuspL2
section Adelic
variable {E : Type} [Field E] [NumberField E] {a r : ℕ}
variable [MeasurableSpace (BlockIx a r → Ad E)] [BorelSpace (BlockIx a r → Ad E)]
end Adelic
end GlobalTheory.CompanionTheory.CuspL2
end


