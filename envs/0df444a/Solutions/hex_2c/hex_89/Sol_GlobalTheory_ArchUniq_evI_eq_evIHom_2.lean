-- Prove2me | solution 2 for GlobalTheory.ArchUniq.evI_eq_evIHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:48:49.520943+00:00
-- url     : https://prove2.me/submissions/2e5a2ccc-1607-4fb8-bfdc-f6d082173f81

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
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
open GlobalTheory GlobalTheory.ArchUniq
theorem solution {F : Type} [Field F] [NumberField F] (a : AF F) : evI F a = evIHom F a := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
