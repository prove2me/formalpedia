-- Prove2me | Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TruncatedKernelConvergence
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TruncatedKernelConvergence
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:33:52.577665+00:00
-- url     : https://prove2.me/theorems/d893760d-d257-5945-9e56-392db1932610
-- title:
--   Truncated Kernel Convergence
-- statement:
--   Definitions and structural lemmas for Truncated Kernel Convergence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/TruncatedKernelConvergence.lean

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Theorems.hex_aa.hex_ea.Thm_GlobalTheory_Cusp_wittIndex_plane
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_8c.hex_35.Thm_GlobalTheory_TruncKer_exists_isGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.Chamber GlobalTheory.AdelicU GlobalTheory.TruncKer GlobalTheory.Orb
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Published
def TruncatedKernelConvergence : Prop :=
  ∀ (D : D7) (V : HSp D) (Φ : WittFrame V) (L : _) (a : _), Φ.IsGood D.sp.cm L a →
    ∀ (μ : Measure (GA D V)) [μ.IsHaarMeasure], KernelConvergence Φ (levelAll D.sp.cm.sig V.gram L a) μ
example (D : D7) : wittIndex (CuspDecay.Model.plane D) = 1 ∧
    ∃ (Φ : WittFrame (CuspDecay.Model.plane D)) (L : _) (a : _), Φ.IsGood D.sp.cm L a :=
  ⟨wittIndex_plane D, exists_isGood _⟩
end GlobalTheory.Published
end


