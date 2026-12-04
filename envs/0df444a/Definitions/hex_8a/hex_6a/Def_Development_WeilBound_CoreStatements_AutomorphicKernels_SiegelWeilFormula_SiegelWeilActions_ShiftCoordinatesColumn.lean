-- Prove2me | Definitions.hex_8a.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T07:07:48.300964+00:00
-- url     : https://prove2.me/theorems/8a6a53c8-a08f-5730-a599-94d1d49f35c9
-- title:
--   Shift Coordinates Column
-- statement:
--   Definitions and structural lemmas for Shift Coordinates Column, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ShiftCoordinatesColumn.lean

import Definitions.hex_11.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_UpperBlockRankOneUpdate
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.SiegelWeilFormula.Act.C4.Bq
namespace PositivityTheory.SiegelWeilFormula.Act.C6.M
variable {R : Type} [CommRing R] (s : R →+* R) (e : R) {n : ℕ} (i₀ : Fin n)
def U (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) : Prop := Mᵀ * kunf.jw n e * M.map s = kunf.jw n e
variable {s e i₀}
end PositivityTheory.SiegelWeilFormula.Act.C6.M
end


