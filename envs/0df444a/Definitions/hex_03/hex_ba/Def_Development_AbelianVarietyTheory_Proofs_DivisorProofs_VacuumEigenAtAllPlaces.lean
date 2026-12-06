-- Prove2me | Definitions.hex_03.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenAtAllPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenAtAllPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:04:34.454779+00:00
-- url     : https://prove2.me/theorems/03badbf2-3700-511a-8ee1-dad5bdfab565
-- title:
--   Vacuum Eigen At All Places
-- statement:
--   Definitions and structural lemmas for Vacuum Eigen At All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumEigenAtAllPlaces.lean

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
noncomputable section
open scoped Classical
namespace GlobalTheory.VacEig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
end GlobalTheory.VacEig


