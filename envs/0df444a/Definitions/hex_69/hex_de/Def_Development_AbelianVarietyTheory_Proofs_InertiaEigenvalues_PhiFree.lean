-- Prove2me | Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:10:53.772605+00:00
-- url     : https://prove2.me/theorems/69decd78-0734-5600-a1a9-e5d89475db2e
-- title:
--   Phi Free
-- statement:
--   Definitions and structural lemmas for Phi Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PhiFree.lean

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPolynomialSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
namespace GlobalTheory.Cyc.PhiFree
open PowerSeries
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O]
end GlobalTheory.Cyc.PhiFree
namespace GlobalTheory.Cyc
open PhiFree CompleteBaseChange
end GlobalTheory.Cyc


