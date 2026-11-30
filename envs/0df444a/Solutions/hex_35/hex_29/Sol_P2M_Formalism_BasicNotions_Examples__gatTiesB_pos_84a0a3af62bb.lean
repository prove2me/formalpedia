-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__gatTiesB_pos_84a0a3af62bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:39:05.125532+00:00
-- url     : https://prove2.me/submissions/1ec64000-cafb-40ee-8bfd-ae5479bae6bb

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_2a.hex_9e.Thm_P2M_Formalism_BasicNotions_Examples__tau1P_mul_gPsi_pow_00b9b5d9f15c
import Theorems.hex_a9.hex_8b.Thm_P2M_Formalism_BasicNotions_Examples__injOn_tau1P_81d3452dae40
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5e.hex_d3.Thm_P2M_Formalism_BasicNotions_Examples__gatTies_pos_base_a2eaaaaebf61


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}
variable (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0) (rOf : D.what₂.Word → ℕ → ℕ)
  (B : D.what₂.Word → ℕ → Set (HH D))
variable (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution
    (hB : ∀ t ∈ B u (D.what₂.places.resChar w), ∀ t' ∈ B u (D.what₂.places.resChar w), ∀ i : ℕ,
      t' = t + i • hP D (D.what₂.places.resChar w) → t' = t)
    {t0 : HH D} (ht0 : t0 ∈ B u (D.what₂.places.resChar w))
    (s : Fin (((withGatB D h0 rOf B).gat u w h).P.n' (vOfB D h0 rOf B u w h t0))) :
    ((D.eTau ((gatTiesB D h0 rOf B).gat_pos u w h ⟨vOfB D h0 rOf B u w h t0, s⟩) : D.R.Psi) :
      D.R.GG) = D.R.tau1 (t0 + s.val • hP D (D.what₂.places.resChar w)) := by
  have h1 := gatTies_pos_base D h0 rOf (fun u p => tau1P D.R.toFrame '' B u p) u w h
    (injOn_tau1P D (served_of h) _ hB) ⟨t0, ht0, rfl⟩ s
  exact congrArg (fun x : ↥(D.R.Psi) => (x : D.R.GG))
    (h1.trans (tau1P_mul_gPsi_pow D (served_of h) t0 s.val))
end Formalism.BasicNotions.Examples₂
