-- Prove2me | Definitions.hex_2e.hex_8e.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraRec
-- name    : Formalism_SharpRestriction_InertJacobiLevels_ExtraRec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:09:28.051174+00:00
-- url     : https://prove2.me/theorems/2e8e8170-e8d2-5ea1-a1d4-fa2d8704e550
-- title:
--   Extra Rec
-- statement:
--   Definitions and structural lemmas for Extra Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraRec.lean

import Definitions.hex_26.hex_5f.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraMods
import Definitions.hex_41.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TiesGen
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_6b.hex_75.Thm_Formalism_MainNotions_Inhab_Shape0_withGatB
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
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
theorem Shape0.withTw (S : Shape0 D) (W : TwGap D) (hV : ∀ i j b k Q ψ, Subsingleton (W.nexp.MtV i j b k Q ψ))
    (hF : ∀ i j b, Subsingleton (W.nexp.Fm i j b)) : Shape0 (withTw D W) where
  mult := S.mult
  amb := S.amb
  mtL := S.mtL
  mj := S.mj
  ee0 := S.ee0
  rr := S.rr
  nu := S.nu
  lat := S.lat
  yTw := S.yTw
  clsTw := S.clsTw
  mtV := hV
  fmN := hF
  ll0 := S.ll0
  Ij0 := S.Ij0
  jw0 := S.jw0
  drows := S.drows
  dgam := S.dgam
  mink := S.mink
  loc := S.loc
  cls0 := S.cls0
def errXTw (X : ErrX D) (W : TwGap D) : ErrX (withTw D W) where
  piG := X.piG
  piG_K := X.piG_K
  piG_norm := X.piG_norm
  piT := X.piT
  piT_K := X.piT_K
  piT_norm := X.piT_norm
  piT_cong := X.piT_cong
  vPl := X.vPl
  vPl_inj := X.vPl_inj
  norm_mem_place_ideal := X.norm_mem_place_ideal
def LevGapD.withTw (G : LevGapD D) (W : TwGap D) : LevGapD (withTw D W) where
  lev := G.lev
  errX := errXTw G.errX W
  piG_lev := G.piG_lev
  piT_lev := G.piT_lev
  tau := G.tau
  tau_def := G.tau_def
section Rec
variable (D1 : D7) (W : TwGap D1) (large₂ : LevGapD D1) (h0 : ∀ u, Module.finrank ℂ (D1.mem u).A.Mu0 = 0)
  (rOf : D1.what₂.Word → ℕ → ℕ) (eOf : ℕ → ℕ) (B : D1.what₂.Word → ℕ → Set (G.HH D1))
def recX : D7 := withGatCB (large₂.withTw W).recS h0 rOf eOf B
def recX_gatT : GatTies (recX D1 W large₂ h0 rOf eOf B) := gatTiesCB (large₂.withTw W).recS h0 rOf eOf B
def recX_le : LevErr (recX D1 W large₂ h0 rOf eOf B) :=
  LevErr.withGatB (D := (large₂.withTw W).recS) h0 rOf eOf B (large₂.withTw W).le
def recX_served (hS : ServedGap) (hb : Function.Bijective D1.embE) (u : (recX D1 W large₂ h0 rOf eOf B).what₂.Word)
    (w : (recX D1 W large₂ h0 rOf eOf B).what₂.places.Pl)
    (h : GIdx (recX D1 W large₂ h0 rOf eOf B).host ((recX D1 W large₂ h0 rOf eOf B).mem u).A.T
      ((recX D1 W large₂ h0 rOf eOf B).what₂.places.resChar w)) :
    haveI : Fact ((recX D1 W large₂ h0 rOf eOf B).what₂.places.resChar w).Prime :=
      ⟨(recX D1 W large₂ h0 rOf eOf B).what₂.places.resChar_prime w⟩
    ServedEmb (recX D1 W large₂ h0 rOf eOf B) u w h :=
  (hS (large₂.withTw W).recS hb h0 rOf eOf (fun u p => tau1P D1.R.toFrame '' B u p) u w h).some
def recX_X (S : Shape0 D1) : DivX (recX D1 W large₂ h0 rOf eOf B) := divXExample _ S.drows S.mj
end Rec
end Formalism.MainNotions.Inhab
end


