-- Prove2me | Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T17:49:07.39346+00:00
-- url     : https://prove2.me/theorems/0623ef67-8952-53e5-87be-a162c8307d28
-- title:
--   Gat Add
-- statement:
--   Definitions and structural lemmas for Gat Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Theorems.hex_27.hex_ab.Thm_Formalism_HC_Frame_iota_add
import Theorems.hex_44.hex_21.Thm_Formalism_HC_Frame_iota_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
def tau1P (φ : Formalism.HC.Frame) (t : φ.A) : ↥φ.Psi := ⟨φ.tau1 t, rfl⟩
def iotaHom (φ : Formalism.HC.Frame) : Multiplicative φ.A →* φ.MA where
  toFun x := φ.iota x.toAdd
  map_one' := φ.iota_zero
  map_mul' x y := φ.iota_add x.toAdd y.toAdd
variable (D : D7) {p : ℕ}
variable (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0) (rOf : D.what₂.Word → ℕ → ℕ)
  (B : D.what₂.Word → ℕ → Set (HH D))
def withGatB : D7 := withGat D h0 rOf (fun u p => tau1P D.R.toFrame '' B u p)
def gatTiesB : GatTies (withGatB D h0 rOf B) := gatTies D h0 rOf (fun u p => tau1P D.R.toFrame '' B u p)
def vOfB (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (t0 : HH D) :
    Fin ((withGatB D h0 rOf B).gat u w h).P.nV :=
  orbIdx (gPsi (H := D.host) (served_of h)) (tau1P D.R.toFrame t0)
variable (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
end Formalism.BasicNotions.Examples₂


