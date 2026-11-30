-- Prove2me | Definitions.hex_fe.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativePreservesSubquotient
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativePreservesSubquotient
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T07:42:43.713321+00:00
-- url     : https://prove2.me/theorems/fe7192d9-1bf9-574a-a356-a578788d82d0
-- title:
--   Derivative Preserves Subquotient
-- statement:
--   Definitions and structural lemmas for Derivative Preserves Subquotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativePreservesSubquotient.lean

import Mathlib
import Definitions.hex_be.hex_1c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspLinesIrr
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_98.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExact
import Definitions.hex_66.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExact
import Definitions.hex_3c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinus
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir Zc
namespace GlobalTheory.CompanionTheory.BZMirSub
section Tw
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end Tw
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.BZMirSub


