-- Prove2me | solution 1 for GlobalTheory.FinPl.SmallPl.exists_card_withLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:48:42.378901+00:00
-- url     : https://prove2.me/submissions/ed0d801a-77eb-4319-b6d7-1f5b52e1bb31

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensColPhiOneCharIndSmul
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SourceLiftAtGluedPlaceProof
import Definitions.hex_b2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearModelSplitPlaceCharacterEquivarianceStatement
import Definitions.hex_28.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedPlaceSourceConstantProofStatement
import Definitions.hex_4c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorBijectiveFiniteTranslationCombinStatement
import Definitions.hex_8d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAllStatement
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IndicatorFunctionIdentity
import Definitions.hex_fe.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBilinearEquivariantOrthogonalSummandLiftStatement
import Definitions.hex_4a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatTensorIndicatorCharacterFactsStatement
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharacterDetLatticeStabilizerEqOneStatement
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFramePropertiesStatement
import Definitions.hex_d3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSeStatement
import Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUniqueStatement
import Definitions.hex_8c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallPairPairingAtOneGluedPlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_90.hex_3e.Thm_GlobalTheory_FrameFibre_exists_smul_eq
import Theorems.hex_24.hex_a7.Thm_GlobalTheory_Idele_exists_smul_eq
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl
namespace GlobalTheory.FinPl
namespace SmallPl
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : Type) [Fintype n] [DecidableEq n] :
    ∃ N : ℕ, 0 < N ∧ ∀ Q : Pair k n, (withLat Q.lat).card = N := by
  by_cases h : Nonempty (Pair k n)
  · obtain ⟨Q₀⟩ := h
    refine ⟨(withLat Q₀.lat).card, Finset.card_pos.2 ⟨Q₀, mem_withLat.2 rfl⟩, fun Q => ?_⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL n k) Q₀ Q
    refine Finset.card_nbij' (fun P => g⁻¹ • P) (fun P => g • P) ?_ ?_ ?_ ?_
    · intro P hP
      have hP' : P.lat = g • Q₀.lat := mem_withLat.1 hP
      refine Finset.mem_coe.2 (mem_withLat.2 ?_)
      rw [Pair.smul_lat, hP', inv_smul_smul]
    · intro P hP
      have hP' : P.lat = Q₀.lat := mem_withLat.1 hP
      refine Finset.mem_coe.2 (mem_withLat.2 ?_)
      rw [Pair.smul_lat, Pair.smul_lat, hP']
    · intro P _
      exact smul_inv_smul g P
    · intro P _
      exact inv_smul_smul g P
  · exact ⟨1, one_pos, fun Q => (h ⟨Q⟩).elim⟩
end SmallPl
end GlobalTheory.FinPl
