-- Prove2me | solution 2 for GlobalTheory.ThK.UnipRat.vecMulVec_mulVec_rect
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:28.741605+00:00
-- url     : https://prove2.me/submissions/c80d3bf6-8fcd-46c0-aa53-d18c5a18a4ca

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_0c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordSurj
import Theorems.hex_66.hex_4c.Thm_GlobalTheory_StabLineLevi_vmv_mulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipRat
open Matrix GlobalTheory.LeviLine
variable {R : Type} [CommRing R] {n m : ℕ}
theorem _root_.solution (x : Fin n → R) (a z : Fin m → R) : vecMulVec x a *ᵥ z = (a ⬝ᵥ z) • x := by
  first
  | exact (GlobalTheory.StabLineLevi.vmv_mulVec x a z)
  | (intros; exact (GlobalTheory.StabLineLevi.vmv_mulVec x a z))
  | (apply GlobalTheory.StabLineLevi.vmv_mulVec <;> first | assumption | infer_instance)
