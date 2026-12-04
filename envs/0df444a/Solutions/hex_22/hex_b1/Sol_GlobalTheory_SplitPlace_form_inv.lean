-- Prove2me | solution 1 for GlobalTheory.SplitPlace.form_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:47:23.209275+00:00
-- url     : https://prove2.me/submissions/38071a81-389a-4610-a485-ed5a144b31a2

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_ba.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValEqExpNegOne
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_cf.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySupportedEquiv
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AntitoneZeroOneEqOfSumEq
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinsetReps
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitPlace
variable {D : D7}
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
namespace GlobalTheory.SplitPlace
theorem _root_.solution {J M N : Matrix (Fin n) (Fin n) A} (h : Nᵀ * J * M = J) (x y : Fin n → A) :
    (N *ᵥ x) ⬝ᵥ (J *ᵥ (M *ᵥ y)) = x ⬝ᵥ (J *ᵥ y) := by
  conv_rhs => rw [← h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
end GlobalTheory.SplitPlace
