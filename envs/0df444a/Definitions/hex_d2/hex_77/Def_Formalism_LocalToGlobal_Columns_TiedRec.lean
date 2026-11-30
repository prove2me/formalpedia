-- Prove2me | Definitions.hex_d2.hex_77.Def_Formalism_LocalToGlobal_Columns_TiedRec
-- name    : Formalism_LocalToGlobal_Columns_TiedRec
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:31:27.626499+00:00
-- url     : https://prove2.me/theorems/d277faa3-06e2-5166-887b-f723f0d1dd94
-- title:
--   Tied Rec
-- statement:
--   Definitions and structural lemmas for Tied Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedRec.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions NumberField
structure ColRows (R : Ranks) where

  LL : Type
  [instLL : Field LL]
  embLL : LL →+* ℂ
  places : Rows.Places LL

  Tau : Type
  [instTau : Fintype Tau]
  card_Tau : Fintype.card Tau = R.f

  Word : Type
attribute [instance] ColRows.instLL ColRows.instTau
structure ColRec where

  R : Ranks

  host : Host R

  sp : @Spaces R host.F host.E _ _ _ _ host.cmStar _

  what₂ : ColRows R

  eTau : what₂.Tau ≃ (R.Psi)
  [wordFin : Fintype what₂.Word]

  u₀ : what₂.Word

  hcW : what₂.Word → what₂.Tau → HCParam R

  mem : ∀ u : what₂.Word, Member R what₂.Tau (hcW u)
  [nfLL : NumberField what₂.LL]
  [starLL : StarRing what₂.LL]

  embE : host.E →+* what₂.LL

  cOf : what₂.Word → host.E

  clsLat : letI := host.cmStar; ∀ u i, (mem u).C.cls i → Submodule (𝓞 host.E) (sp.X i).V

  fm : ∀ u, MemberForms what₂.LL what₂.embLL what₂.places what₂.Tau (hcW u) (mem u).C (mem u).A (mem u).P
attribute [instance] ColRec.wordFin ColRec.nfLL ColRec.starLL
end Formalism.L2.Col
namespace Formalism.BasicNotions
@[reducible] def Rows.Data.colRows {R : Ranks} (S : Rows.Data R) : Formalism.L2.Col.ColRows R where
  LL := S.LL
  embLL := S.embLL
  places := S.places
  Tau := S.Tau
  card_Tau := S.card_Tau
  Word := S.Word
@[reducible] def D7.colRec (D : D7) : Formalism.L2.Col.ColRec where
  R := D.R
  host := D.host
  sp := D.sp
  what₂ := D.what₂.colRows
  eTau := D.eTau
  wordFin := D.wordFin
  u₀ := D.u₀
  hcW := D.hcW
  mem := D.mem
  nfLL := D.nfLL
  starLL := D.starLL
  embE := D.embE
  cOf := D.cOf
  clsLat := D.clsLat
  fm := D.fm
end Formalism.BasicNotions
end


