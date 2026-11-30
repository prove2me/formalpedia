-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.isOpen_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:02:39.588476+00:00
-- url     : https://prove2.me/submissions/f8b511e9-5191-4ffe-823a-7f8189d7d3db

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_84.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_exists_open_mem_regAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ W}
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution {κ' : Type} [Finite κ'] (hall : ∀ q, genPt ξ ⤳ q) (y : κ' → Ω) (c : κ') :
    IsOpen {q : W | InChart ξ y c ⟨q, hall q⟩} := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  have h : ∀ c', ∃ O : W.Opens, q ∈ O ∧ ∀ r : Cpt ξ, r.1 ∈ O → y c' / y c ∈ regAt ξ r :=
    fun c' => exists_open_mem_regAt ξ ⟨q, hall q⟩ _ (hq.2 c')
  choose O hqO hO using h
  refine ⟨⋂ c', (O c' : Set W), fun r hr => ⟨hq.1, fun c' => hO c' ⟨r, hall r⟩ ?_⟩,
    isOpen_iInter_of_finite fun c' => (O c').isOpen, Set.mem_iInter.2 hqO⟩
  exact Set.mem_iInter.1 hr c'
end GlobalTheory.CompanionTheory.Ar.CoordMap
