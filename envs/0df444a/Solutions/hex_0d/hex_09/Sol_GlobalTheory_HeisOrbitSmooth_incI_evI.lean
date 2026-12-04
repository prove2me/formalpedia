-- Prove2me | solution 1 for GlobalTheory.HeisOrbitSmooth.incI_evI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:02:36.900011+00:00
-- url     : https://prove2.me/submissions/8edc863d-fe9c-4e0e-b442-874008147c0e

import Mathlib
import Definitions.hex_57.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DOpDef
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOrbitCoefficientSmooth
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
open GlobalTheory.HeisOrbit
noncomputable section
open GlobalTheory GlobalTheory.HeisOrbitSmooth
open scoped ContDiff
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HeisOrbitSmooth
theorem _root_.solution {a : AF F} (h : (finOne : AF F) * a = 0) : incI (evI F a) = a := by
  have h2 : a.2 = 0 := by
    have := congrArg Prod.snd h
    calc a.2 = 1 * a.2 := (one_mul _).symm
      _ = 0 := this
  show (⟨_, 0⟩ : Ainf F × Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) = (a : Ainf F × Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F)
  refine Prod.ext ?_ h2.symm
  exact RingEquiv.symm_apply_apply _ _
end GlobalTheory.HeisOrbitSmooth
