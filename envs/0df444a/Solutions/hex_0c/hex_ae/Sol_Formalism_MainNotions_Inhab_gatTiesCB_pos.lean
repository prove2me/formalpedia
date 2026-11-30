-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.gatTiesCB_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:42.835487+00:00
-- url     : https://prove2.me/submissions/661ca44a-09e7-4eac-a02c-119a021bdbee

import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Definitions.hex_4c.hex_46.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGat
import Definitions.hex_18.hex_21.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraGatC
import Theorems.hex_74.hex_b7.Thm_Formalism_MainNotions_Inhab_gatTiesC_pos_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a9.hex_8b.Thm_P2M_Formalism_BasicNotions_Examples__injOn_tau1P_81d3452dae40
import Theorems.hex_2a.hex_9e.Thm_P2M_Formalism_BasicNotions_Examples__tau1P_mul_gPsi_pow_00b9b5d9f15c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0)
  (rOf : D.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))
variable (B : D.what₂.Word → ℕ → Set (HH D))
variable (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
namespace Formalism.MainNotions.Inhab
theorem _root_.solution
    (hB : ∀ t ∈ B u (D.what₂.places.resChar w), ∀ t' ∈ B u (D.what₂.places.resChar w), ∀ i : ℕ,
      t' = t + i • hP D (D.what₂.places.resChar w) → t' = t)
    {t0 : HH D} (ht0 : t0 ∈ B u (D.what₂.places.resChar w))
    (s : Fin (((withGatCB D h0 rOf eOf B).gat u w h).P.n' (vOfCB D h0 rOf eOf B u w h t0))) :
    ((D.eTau ((gatTiesCB D h0 rOf eOf B).gat_pos u w h ⟨vOfCB D h0 rOf eOf B u w h t0, s⟩) : D.R.Psi) :
      D.R.GG) = D.R.tau1 (t0 + s.val • hP D (D.what₂.places.resChar w)) := by
  have h1 := gatTiesC_pos_base D h0 rOf eOf (fun u p => tau1P D.R.toFrame '' B u p) u w h
    (injOn_tau1P D (served_of h) _ hB) ⟨t0, ht0, rfl⟩ s
  exact congrArg (fun x : ↥(D.R.Psi) => (x : D.R.GG))
    (h1.trans (tau1P_mul_gPsi_pow D (served_of h) t0 s.val))
end Formalism.MainNotions.Inhab
