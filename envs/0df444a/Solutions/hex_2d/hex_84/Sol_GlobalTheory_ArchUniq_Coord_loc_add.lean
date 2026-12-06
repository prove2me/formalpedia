-- Prove2me | solution 1 for GlobalTheory.ArchUniq.Coord.loc_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:05:07.08729+00:00
-- url     : https://prove2.me/submissions/77159dcb-0e45-43cb-b256-4ff3d6e5da00

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_22.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_TrSumOf
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Theorems.hex_a7.hex_ed.Thm_GlobalTheory_ArchUniq_Coord_evI_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchUniq
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type}
theorem solution (x y : κ → AF F) : locV (x + y) = locV x + locV y := by
  funext i
  simp only [locV, Pi.add_apply, evI_eq, map_add]
