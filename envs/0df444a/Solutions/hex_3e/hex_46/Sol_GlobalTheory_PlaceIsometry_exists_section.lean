-- Prove2me | solution 1 for GlobalTheory.PlaceIsometry.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:13:50.288017+00:00
-- url     : https://prove2.me/submissions/f4be2bb8-6e73-4df4-a0b6-0caf61822dd7

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_5f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSchwartzBruhatHalfIffPullbackMatrixStatement
import Definitions.hex_38.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslatesStatement
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerModelIsometryHalfLatticeVolumeOne
import Theorems.hex_7f.hex_fc.Thm_GlobalTheory_PlaceIsometry_isHalf_add
import Theorems.hex_85.hex_91.Thm_GlobalTheory_HalfCoordSB_isHalf_add
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceIsometry
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.PlaceIsometry
theorem _root_.solution {v : FinPl D} {m n : ℕ} {a : AE D} {Λ : AddSubgroup (WO S T)}
    {κ : WO S T → Matrix (Fin m) (Fin n) (Fv D.host.F v)} (h : IsCoord a Λ κ) :
    ∃ σ : Matrix (Fin m) (Fin n) (Fv D.host.F v) → WO S T, (∀ z, IsHalf a (σ z)) ∧ (∀ z, κ (σ z) = z) ∧
      ∀ z t, IsHalf a t → σ (z + κ t) = σ z + t := by
  choose σ h1 h2 using fun z => h.2.1.surjOn (Set.mem_univ z)
  exact ⟨σ, h1, h2, fun z t ht => h.2.1.injOn (h1 _) (isHalf_add (h1 z) ht) (by rw [h2, h.1, h2])⟩
end GlobalTheory.PlaceIsometry
