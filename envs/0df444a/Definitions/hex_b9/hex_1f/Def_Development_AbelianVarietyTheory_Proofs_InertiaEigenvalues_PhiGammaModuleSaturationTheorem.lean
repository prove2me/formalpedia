-- Prove2me | Definitions.hex_b9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaModuleSaturationTheorem
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaModuleSaturationTheorem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:23.284347+00:00
-- url     : https://prove2.me/theorems/b91f6a89-e6ac-4414-93b8-e6d5964e9941
-- title:
--   Phi Gamma Module Saturation Theorem
-- statement:
--   Definitions and structural lemmas for Phi Gamma Module Saturation Theorem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiGammaModuleSaturationTheorem.lean

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_32.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatComap
import Definitions.hex_57.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndepSpan
import Definitions.hex_1b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.PhiGam.Sat
variable {k : Type} [Field k]
section
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k V] {l n : ℕ} {R : RingPG k l}
end
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V]
  {W : Type} [AddCommGroup W] [Module k⸨X⸩ W] [Module k⟦X⟧ W] [IsScalarTower k⟦X⟧ k⸨X⸩ W]
variable [Module k V] [Module k W] {l n : ℕ} {R : RingPG k l}
end GlobalTheory.PhiGam.Sat


