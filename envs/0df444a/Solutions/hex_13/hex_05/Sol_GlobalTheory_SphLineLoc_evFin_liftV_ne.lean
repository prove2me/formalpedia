-- Prove2me | solution 1 for GlobalTheory.SphLineLoc.evFin_liftV_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:45:17.876181+00:00
-- url     : https://prove2.me/submissions/5b5a0dc8-eb47-479d-a55f-e82a87de96d1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_6d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianColumnsLinearParametrisationFinitePlac
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizer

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineLoc
open GlobalTheory.InertLagParam GlobalTheory.UnitaryInjAtPlace
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.KBridge
variable {n : ℕ}
namespace GlobalTheory.SphLineLoc
theorem _root_.solution {v u : Pl F} (h : u ≠ v) (a : Fv F v) : evFin F u (GlobalTheory.LatVac.liftV v a) = 0 :=
  evalV_singleFin_ne h a
end GlobalTheory.SphLineLoc
