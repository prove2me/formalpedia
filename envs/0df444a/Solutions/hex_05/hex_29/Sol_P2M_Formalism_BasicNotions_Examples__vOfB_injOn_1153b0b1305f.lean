-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__vOfB_injOn_1153b0b1305f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:30.07113+00:00
-- url     : https://prove2.me/submissions/923182cb-b775-4668-9e20-721157624f97

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_ca.hex_ad.Thm_P2M_Formalism_BasicNotions_Examples__tau1P_injective_dd0f72dc6a59
import Theorems.hex_a9.hex_8b.Thm_P2M_Formalism_BasicNotions_Examples__injOn_tau1P_81d3452dae40
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_96.hex_b3.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbIdx_injOn_ce376abf69ac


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
      t' = t + i • hP D (D.what₂.places.resChar w) → t' = t) :
    Set.InjOn (vOfB D h0 rOf B u w h) (B u (D.what₂.places.resChar w)) := fun t ht t' ht' e =>
  tau1P_injective _ (orbIdx_injOn _ _ (injOn_tau1P D (served_of h) _ hB) ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩ e)
end Formalism.BasicNotions.Examples₂
