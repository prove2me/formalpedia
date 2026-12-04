-- Prove2me | Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:55:44.559273+00:00
-- url     : https://prove2.me/theorems/696d8b7a-471e-5c44-8eb7-38255eb30fb7
-- title:
--   Twist Data Agree Across Coefficients
-- statement:
--   Definitions and structural lemmas for Twist Data Agree Across Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistDataAgreeAcrossCoefficients.lean

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
namespace GlobalTheory.TwistChoice
structure SameGalois {D D' : D7} (N : NData D.R D.host D.what₂) (N' : NData D'.R D'.host D'.what₂) : Prop where
  R : D.R = D'.R
  host : HEq D.host D'.host
  loc : D.loc = D'.loc
  Om : HEq (@NData.Om _ _ _ N) (@NData.Om _ _ _ N')
  instOm : HEq (@NData.instOm _ _ _ N) (@NData.instOm _ _ _ N')
  algOm : HEq (@NData.algOm _ _ _ N) (@NData.algOm _ _ _ N')
  plOm : HEq (@NData.plOm _ _ _ N) (@NData.plOm _ _ _ N')
  PlG : HEq (@NData.PlG _ _ _ N) (@NData.PlG _ _ _ N')
structure TwistDataAgreeAcrossCoefficients {D D' : D7} {N : NData D.R D.host D.what₂} {N' : NData D'.R D'.host D'.what₂}
    (X : NTw D.R D.host D.what₂ D.LL0 N) (X' : NTw D'.R D'.host D'.what₂ D'.LL0 N') : Prop where
  cc : HEq X.cc X'.cc
  Tw : HEq X.Tw X'.Tw
  l : HEq X.l X'.l
  O0 : HEq X.O0 X'.O0
  crO0 : HEq X.crO0 X'.crO0
  algO0 : HEq X.algO0 X'.algO0
  topO0 : HEq X.topO0 X'.topO0
  O : HEq X.O X'.O
  crO : HEq X.crO X'.crO
  algO : HEq X.algO X'.algO
  Ok : HEq X.Ok X'.Ok
  crOk : HEq X.crOk X'.crOk
  algOk : HEq X.algOk X'.algOk
  zk : HEq X.zk X'.zk
  pD : HEq X.pD X'.pD
  chi1 : HEq X.chi1 X'.chi1
  Sig : HEq X.Sig X'.Sig
  finSig : HEq X.finSig X'.finSig
  jS : HEq X.jS X'.jS
  side : HEq X.side X'.side
  rhoS : HEq X.rhoS X'.rhoS
  S0 : HEq X.S0 X'.S0
  hEig : HEq X.hEig X'.hEig
  abelian₂ : HEq X.abelian₂ X'.abelian₂
  sideL : HEq X.sideL X'.sideL
  RCG : HEq X.RCG X'.RCG
  grpRCG : HEq X.grpRCG X'.grpRCG
  finRCG : HEq X.finRCG X'.finRCG
  art : HEq X.art X'.art
  th : HEq X.th X'.th
structure SameForms {D D' : D7} {N : NData D.R D.host D.what₂} {N' : NData D'.R D'.host D'.what₂}
    {X : NTw D.R D.host D.what₂ D.LL0 N} {X' : NTw D'.R D'.host D'.what₂ D'.LL0 N'}
    (Y : NExp D.R D.host D.what₂ D.LL0 N X) (Y' : NExp D'.R D'.host D'.what₂ D'.LL0 N' X') : Prop where
  Fm : HEq Y.Fm Y'.Fm
  acgFm : HEq Y.acgFm Y'.acgFm
  modFmK : HEq Y.modFmK Y'.modFmK
  modFmO : HEq Y.modFmO Y'.modFmO
  actG : HEq Y.actG Y'.actG
  U : HEq Y.U Y'.U
  psiU : HEq Y.psiU Y'.psiU
  eAlg : HEq Y.eAlg Y'.eAlg
  Dat : HEq Y.Dat Y'.Dat
  th : HEq Y.th Y'.th
  lev : HEq Y.lev Y'.lev
  thPsi : HEq Y.thPsi Y'.thPsi
  MtV : HEq Y.MtV Y'.MtV
  acgMt : HEq Y.acgMt Y'.acgMt
  modMtK : HEq Y.modMtK Y'.modMtK
  modMtO : HEq Y.modMtO Y'.modMtO
  MtLat : HEq Y.MtLat Y'.MtLat
  thP : HEq Y.thP Y'.thP
  hkF : HEq Y.hkF Y'.hkF
structure SameExport (D D' : D7) : Prop where
  gal : SameGalois D.nd D'.nd
  set : TwistDataAgreeAcrossCoefficients D.ntw D'.ntw
  frm : SameForms D.nexp D'.nexp
  br : HEq D.ntwbr D'.ntwbr
  av : avPrimes D = avPrimes D'
structure SameField (D D' : D7) : Prop where
  LL : D.what₂.LL = D'.what₂.LL
  instLL : HEq D.what₂.instLL D'.what₂.instLL
  places : HEq D.what₂.places D'.what₂.places
  LL0 : HEq D.LL0 D'.LL0
  emb0 : HEq D.ntw.emb0 D'.ntw.emb0
  emb0b : HEq D.ntw.emb0b D'.ntw.emb0b
  tw : ∀ w w', HEq w w' → (TwistedAt D w ↔ TwistedAt D' w')
end GlobalTheory.TwistChoice
end


