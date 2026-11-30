-- Prove2me | Definitions.hex_bd.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColG
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZColG
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:03:09.625222+00:00
-- url     : https://prove2.me/theorems/bd3d4901-301f-5d69-a1da-cc7c04687c90
-- title:
--   NZCol G
-- statement:
--   Definitions and structural lemmas for NZCol G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColG.lean

import Definitions.hex_75.hex_07.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical Module
variable {D : D7}
def withNu (L : SizeData₂ D) (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V)
    (len : D.what₂.Word → D.what₂.places.Pl → ℚ) : SizeData₂ D :=
  { L with NuLat := N, lenMN := len }
def instNu {L : SizeData₂ D} (X : Inst D L) (N len) : Inst D (withNu L N len) :=
  { bs := X.bs, bs_orb := X.bs_orb, bs_step := X.bs_step, off := X.off, off_top := X.off_top, off_thin := X.off_thin,
    off_thick := X.off_thick, kapI := X.kapI, ep := X.ep }
variable (c : LatCmp D) {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts)
  (hv : c.VramDef Y) (hT : TAbs D)
def sizeDataNu : SizeData₂ D :=
  withNu L (nuLat (nuDataOf c X Y K hv hT)) (lenOf D (nuLat (nuDataOf c X Y K hv hT)))
def instOfNu : Inst D (sizeDataNu c X Y K hv hT) := instNu X _ _
end Formalism.BasicNotions.Examples₂.NZ


