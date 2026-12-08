-- Prove2me | solution 1 for GlobalTheory.FinPl.Comm.DualCosets.cosetInd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:08:13.640542+00:00
-- url     : https://prove2.me/submissions/0c374bc9-a115-4894-94a1-ef136a462b07

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_c6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorDualLatticeIndicaStatement
import Definitions.hex_0b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicatorStatement
import Definitions.hex_bd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingCharIndicatorDualLatticeCosets
import Theorems.hex_37.hex_65.Thm_GlobalTheory_FinPl_Comm_DualCosets_inDual_add
import Theorems.hex_71.hex_74.Thm_GlobalTheory_FinPl_Comm_DualCosets_inDual_sub
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum InDual Lifts)
open GlobalTheory.FinPl.Comm (fpair)
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Comm GlobalTheory.FinPl.Comm.DualCosets
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.FinPl.Comm.DualCosets
theorem _root_.solution (q : Unif k) (L : Submodule 𝒪[k] (n → k)) (f : Module.Dual 𝓀[k] (Red L)) (η ξ : n → k)
    (hξ : InDual L ξ) : cosetInd q L f (η + ξ) = cosetInd q L f η := by
  unfold cosetInd
  have e : (∃ F : n → k, Lifts L F f ∧ InDual L (η + ξ - q.inv • F)) ↔
      ∃ F : n → k, Lifts L F f ∧ InDual L (η - q.inv • F) := by
    constructor
    · rintro ⟨F, hF, hd⟩
      refine ⟨F, hF, ?_⟩
      have h := inDual_sub hd hξ
      rwa [show η + ξ - q.inv • F - ξ = η - q.inv • F by abel] at h
    · rintro ⟨F, hF, hd⟩
      refine ⟨F, hF, ?_⟩
      have h := inDual_add hd hξ
      rwa [show η - q.inv • F + ξ = η + ξ - q.inv • F by abel] at h
  by_cases h : ∃ F : n → k, Lifts L F f ∧ InDual L (η - q.inv • F)
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h]
end GlobalTheory.FinPl.Comm.DualCosets
