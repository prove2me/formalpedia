-- Prove2me | Definitions.hex_93.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrF
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrF
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:54:16.67123+00:00
-- url     : https://prove2.me/theorems/93ec9911-96a8-583e-a5c0-6589fecbf41d
-- title:
--   Tie Tr F
-- statement:
--   Definitions and structural lemmas for Tie Tr F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieTrF.lean

import Definitions.hex_24.hex_2c.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrH
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
namespace Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
  (g' : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) → GAtP (D.what₂.places.resChar w))
  (hd' : ∀ u w h, (g' u w h).d = Module.finrank ℂ (D.mem u).A.Mu0)
open Formalism.L2.Forms
def atTTSet {u : D.what₂.Word} (A : AtTTied (D := D) u) : AtTTied (D := setGat D g' hd') u := { A with }
set_option maxHeartbeats 4000000 in
def clsSet {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m} (K : ClsTied (D := D) u i hi) :
    ClsTied (D := setGat D g' hd') u i hi := { K with }
set_option maxHeartbeats 4000000 in
def valSet {u : D.what₂.Word} {eV : (D.mem u).A.vT ≃ PlT D u} {i : ℕ} {hi : i ≤ D.R.m} {K : ClsTied (D := D) u i hi}
    (W : ValTied (D := D) u eV i hi K) : ValTied (D := setGat D g' hd') u eV i hi (clsSet D g' hd' K) := { W with }
set_option maxHeartbeats 4000000 in
def lvSet {u : D.what₂.Word} {A : AtTTied (D := D) u} {i : ℕ} {hi : i ≤ D.R.m} (P : LvTied (D := D) u A i hi) :
    LvTied (D := setGat D g' hd') u (atTTSet D g' hd' A) i hi := { P with }
set_option maxHeartbeats 4000000 in
def clsPSet {u : D.what₂.Word} (K : ClsPTied (D := D) u) : ClsPTied (D := setGat D g' hd') u := { K with }
set_option maxHeartbeats 4000000 in
def valPSet {u : D.what₂.Word} {K : ClsPTied (D := D) u} (W : ValPTied (D := D) u K) :
    ValPTied (D := setGat D g' hd') u (clsPSet D g' hd' K) := { W with }
set_option maxHeartbeats 4000000 in
def tilSet {u : D.what₂.Word} {A : AtTTied (D := D) u} {K : ClsPTied (D := D) u} {P : LvTied (D := D) u A D.R.m le_rfl}
    (Tl : TilTied (D := D) u A K P) :
    TilTied (D := setGat D g' hd') u (atTTSet D g' hd' A) (clsPSet D g' hd' K) (lvSet D g' hd' P) := { Tl with }
set_option maxHeartbeats 4000000 in
def tilAdSet {u : D.what₂.Word} {A : AtTTied (D := D) u} {K : ClsPTied (D := D) u} {P : LvTied (D := D) u A D.R.m le_rfl}
    {Tl : TilTied (D := D) u A K P} {Km : ClsTied (D := D) u D.R.m le_rfl} (Ta : TilAd (D := D) Tl Km) :
    TilAd (D := setGat D g' hd') (tilSet D g' hd' Tl) (clsSet D g' hd' Km) := { Ta with }
set_option maxHeartbeats 8000000 in

def formsSet {u : D.what₂.Word} (T : FormsTied D u) : FormsTied (setGat D g' hd') u where
  atT := atTTSet D g' hd' T.atT
  cls := fun i hi => clsSet D g' hd' (T.cls i hi)
  val := fun i hi => valSet D g' hd' (T.val i hi)
  gl := T.gl
  gl_K := T.gl_K
  glev := T.glev
  lv := fun i hi => lvSet D g' hd' (T.lv i hi)
  fMe := T.fMe
  fv := T.fv
  upN := T.upN
  dnN := T.dnN
  norm := T.norm
  bw := T.bw
  clsP := clsPSet D g' hd' T.clsP
  valP := valPSet D g' hd' T.valP
  normP := T.normP
  glevP := T.glevP
  til := tilSet D g' hd' T.til
  tilLat := T.tilLat
  tilFv := T.tilFv
  tilAd := tilAdSet D g' hd' T.tilAd
  frExt := T.frExt
  eWz := T.eWz
  evz := T.evz
  jM := T.jM
  per := T.per
  DGam := T.DGam
set_option maxHeartbeats 4000000 in

def forms0Set {u : D.what₂.Word} (T : Forms0 D u) : Forms0 (setGat D g' hd') u where
  atT := atTTSet D g' hd' T.atT
  cls0 := clsSet D g' hd' T.cls0
  val0 := valSet D g' hd' T.val0
  gl := T.gl
  gl_K := T.gl_K
  glev0 := T.glev0
  lv0 := lvSet D g' hd' T.lv0
  fMe0 := T.fMe0
  fv0 := T.fv0
  up_natural_level_zero := T.up_natural_level_zero
  down_natural_level_zero := T.down_natural_level_zero
  norm0 := T.norm0
  bw0 := T.bw0
end Formalism.L2.G


