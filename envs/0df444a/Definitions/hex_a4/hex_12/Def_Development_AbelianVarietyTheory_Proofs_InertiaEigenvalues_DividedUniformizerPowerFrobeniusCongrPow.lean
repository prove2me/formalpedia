-- Prove2me | Definitions.hex_a4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedUniformizerPowerFrobeniusCongrPow
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedUniformizerPowerFrobeniusCongrPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:06.506639+00:00
-- url     : https://prove2.me/theorems/a412748d-1a89-59d5-9a30-9e6420dda186
-- title:
--   Divided Uniformizer Power Frobenius Congr Pow
-- statement:
--   Definitions and structural lemmas for Divided Uniformizer Power Frobenius Congr Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedUniformizerPowerFrobeniusCongrPow.lean

import Mathlib
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
namespace GlobalTheory.CrysPrism
section
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  (t : Wq l a →ₐ[ℤ_[l]] O) (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  (e : ℕ) [NeZero e]
end
end GlobalTheory.CrysPrism


