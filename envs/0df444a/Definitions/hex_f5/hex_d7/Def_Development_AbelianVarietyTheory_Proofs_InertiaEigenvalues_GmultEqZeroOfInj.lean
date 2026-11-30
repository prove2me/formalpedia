-- Prove2me | Definitions.hex_f5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GmultEqZeroOfInj
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GmultEqZeroOfInj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:27.870131+00:00
-- url     : https://prove2.me/theorems/f5d7009a-bf01-4237-a1ef-bfa30d6702ff
-- title:
--   Gmult Eq Zero Of Inj
-- statement:
--   Definitions and structural lemmas for Gmult Eq Zero Of Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GmultEqZeroOfInj.lean

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PhiGam.Compare
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
end GlobalTheory.PhiGam.Compare


