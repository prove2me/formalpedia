-- Prove2me | Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairingTensor
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairingTensor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:25:35.715054+00:00
-- url     : https://prove2.me/theorems/8cfcbd67-e673-5e02-a466-30ef562a085d
-- title:
--   Pairing Tensor
-- statement:
--   Definitions and structural lemmas for Pairing Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairingTensor.lean

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_b3.hex_4c.Thm_GlobalTheory_InvPairingTensor_exists_frame
import Theorems.hex_06.hex_2a.Thm_GlobalTheory_InvPairingTensor_exists_real_parts
import Theorems.hex_05.hex_48.Thm_GlobalTheory_InvPairingTensor_inner_act_skew
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
namespace GlobalTheory.ArchRec.PairTensor
open GlobalTheory.InvPairingTensor (exists_real_parts inner_act_skew exists_frame)
variable {p q : ℕ} {T : GrpData p q} (R : DSRep T)
variable {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (a : Mat p q →ₗ[ℂ] Module.End ℂ W)
end GlobalTheory.ArchRec.PairTensor


