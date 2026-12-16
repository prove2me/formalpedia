-- Prove2me | Definitions.hex_55.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasProdLocalRankinSelbergFactorSelfOfEulerProduc
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasProdLocalRankinSelbergFactorSelfOfEulerProduc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:50:02.842347+00:00
-- url     : https://prove2.me/theorems/5564a9a5-8b8a-538f-bbcd-70be02b544a5
-- title:
--   Has Prod Local Rankin Selberg Factor Self Of Euler Produc
-- statement:
--   Definitions and structural lemmas for Has Prod Local Rankin Selberg Factor Self Of Euler Produc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasProdLocalRankinSelbergFactorSelfOfEulerProduc.lean

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.JSW
open scoped ENNReal
noncomputable section
namespace GlobalTheory.RSPole.EulerPole
open Filter Topology GlobalTheory.RSPole
end GlobalTheory.RSPole.EulerPole
namespace GlobalTheory.RSPole.EulerPole
open Filter Topology GlobalTheory.RSPole
def schurTerm (q : ℕ) {n : ℕ} (a : Fin n → ℂ) (x : ℝ) (l : {l : Fin n → ℕ // Antitone l}) : ℝ :=
  ‖GlobalTheory.JSW.schurAt l.1 a‖ ^ 2 * (q : ℝ) ^ (-(((∑ i, l.1 i : ℕ) : ℝ) * x))
end GlobalTheory.RSPole.EulerPole
namespace GlobalTheory.RSPole.EulerPole
open Filter Topology GlobalTheory.RSPole Set
section
variable {I : Type} (q : I → ℕ) {n : ℕ} (a : I → Fin n → ℂ)
end
end GlobalTheory.RSPole.EulerPole
namespace GlobalTheory.RSPole.EulerPole
open Set
end GlobalTheory.RSPole.EulerPole


