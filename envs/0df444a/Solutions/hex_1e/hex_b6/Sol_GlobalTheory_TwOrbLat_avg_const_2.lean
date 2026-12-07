-- Prove2me | solution 2 for GlobalTheory.TwOrbLat.avg_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:54:42.659437+00:00
-- url     : https://prove2.me/submissions/26a673d2-356a-40e5-a5e0-acade1ebd28d

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGLLatticeSpannedByGLColumnsEqFullLatticeStatement
import Definitions.hex_5e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsEqIffStatement
import Definitions.hex_64.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEqMapNormOneTorusStatement
import Definitions.hex_cf.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactClosureZpowersLeftMulGLIffIntegralStatement
import Definitions.hex_0a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIntegralIffLatticeUnimodularStatement
import Definitions.hex_4f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralUnitGLEqHermitianLatticeCo
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5d.hex_54.Thm_GlobalTheory_OrbIndUnit_avg_const_fun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.TwOrbLat
open GlobalTheory.UnitLemma
variable {K : UQ} {B : InvAlg K}
theorem _root_.solution {H : Type} [Group H] (c : ℂ) : avg (fun _ : H => c) = c := by
  first
  | exact (GlobalTheory.OrbIndUnit.avg_const_fun c)
  | (intros; exact (GlobalTheory.OrbIndUnit.avg_const_fun c))
  | (apply GlobalTheory.OrbIndUnit.avg_const_fun <;> first | assumption | infer_instance)
