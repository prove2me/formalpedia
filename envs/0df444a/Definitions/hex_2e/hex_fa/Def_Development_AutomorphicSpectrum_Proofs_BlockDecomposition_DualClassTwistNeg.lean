-- Prove2me | Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T06:28:47.248515+00:00
-- url     : https://prove2.me/theorems/2efa6e43-4e7a-5bf7-9078-2898aa799720
-- title:
--   Dual Class Twist Neg
-- statement:
--   Definitions and structural lemmas for Dual Class Twist Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualClassTwistNeg.lean

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_e5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairingEquivContra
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
noncomputable section
namespace GlobalTheory.CompanionTheory.ZcDual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem isIrreducible_contra (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V) (hs : IsSmooth π) (hi : π.IsIrreducible) : (contra π).IsIrreducible := by
  exact GlobalTheory.ContraRefl.contra_isIrreducible (GlobalTheory.SqIntUnit.compactOpen_basis k n) (hA k n V π hs hi) hi
end GlobalTheory.CompanionTheory.ZcDual
end


