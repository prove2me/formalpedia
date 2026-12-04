-- Prove2me | solution 1 for GlobalTheory.ArchRec.ParPair.lamAt_lt_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:21:38.282894+00:00
-- url     : https://prove2.me/submissions/f0778e53-4543-4b75-9d09-57f1af1b4cea

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteSourcePairCentredBlockParameters
import Theorems.hex_9d.hex_a9.Thm_Formalism_L2_NTheta_lamAt_add_add_le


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
open Formalism.L2.NTheta
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.ParPair
variable {R : Ranks} (h : HCParam R)
namespace GlobalTheory.ArchRec.ParPair
theorem _root_.solution {a b : ℕ} (hab : a < b) (hb : b < R.r) : lamAt h b < lamAt h a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have := lamAt_add_add_le h (d + 1) a (by omega)
  rw [← add_assoc] at this
  have h0 : (0 : ℚ) ≤ d := by positivity
  push_cast at this
  linarith
end GlobalTheory.ArchRec.ParPair
