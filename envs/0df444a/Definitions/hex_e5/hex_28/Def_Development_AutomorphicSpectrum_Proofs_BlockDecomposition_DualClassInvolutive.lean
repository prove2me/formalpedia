-- Prove2me | Definitions.hex_e5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutive
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:27:42.205282+00:00
-- url     : https://prove2.me/theorems/e528ffd6-b67f-5bd7-8a37-75b4036813e0
-- title:
--   Dual Class Involutive
-- statement:
--   Definitions and structural lemmas for Dual Class Involutive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualClassInvolutive.lean

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
import Theorems.hex_02.hex_72.Thm_GlobalTheory_ContraRefl_contra_isIrreducible
import Theorems.hex_37.hex_92.Thm_GlobalTheory_SqIntUnit_compactOpen_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
namespace GlobalTheory.CompanionTheory.Zcore
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem isAdmissible_rep (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (x : IrrGL k) : IsAdmissible x.rep := by
  exact hA k x.1 _ x.rep x.2.rep.smooth x.2.rep.irr
theorem isIrreducible_contra_rep (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (x : IrrGL k) :
    (contra x.rep).IsIrreducible := by
  exact GlobalTheory.ContraRefl.contra_isIrreducible (GlobalTheory.SqIntUnit.compactOpen_basis k x.1) (isAdmissible_rep hA x) x.2.rep.irr
end GlobalTheory.CompanionTheory.Zcore
end


