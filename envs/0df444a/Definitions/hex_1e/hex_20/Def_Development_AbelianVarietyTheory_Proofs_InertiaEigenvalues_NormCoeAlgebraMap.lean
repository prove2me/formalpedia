-- Prove2me | Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T15:17:56.65557+00:00
-- url     : https://prove2.me/theorems/1e20a2a6-cd32-5f1b-99f6-1744dc003e8b
-- title:
--   Norm Coe Algebra Map
-- statement:
--   Definitions and structural lemmas for Norm Coe Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormCoeAlgebraMap.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_5c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGamGamKTorsion
import Definitions.hex_f1.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitLat
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.HWL.GroupLayer
variable {l : ℕ} [Fact l.Prime]
noncomputable def congSub (l : ℕ) [Fact l.Prime] (s : ℕ) : Subgroup ℤ_[l]ˣ :=
  (Units.map (Ideal.Quotient.mk (Ideal.span {(l : ℤ_[l]) ^ s})).toMonoidHom).ker
end GlobalTheory.HWL.GroupLayer


