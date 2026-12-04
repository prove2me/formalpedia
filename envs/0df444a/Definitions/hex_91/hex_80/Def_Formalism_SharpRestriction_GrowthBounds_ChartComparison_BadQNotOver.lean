-- Prove2me | Definitions.hex_91.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_BadQNotOver
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_BadQNotOver
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:14:35.309589+00:00
-- url     : https://prove2.me/theorems/91805b09-d69c-57b7-988c-2eb3f47ca30f
-- title:
--   Bad QNot Over
-- statement:
--   Definitions and structural lemmas for Bad QNot Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/BadQNotOver.lean

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_75.hex_a0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSym
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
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
namespace Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure LocPart (D : D7) {p : ℕ} (G : GAtP p) (Ch : Type) (n : ℕ) where
  cmpt : Ch → Type
  [fin : ∀ β, Fintype (cmpt β)]
  eC : (Σ β, cmpt β) ≃ G.comp
  loc : ∀ β, LocAt D.host.F D.host.E n (gatCh G fun a : cmpt β => eC ⟨β, a⟩)
  pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ D.what₂.Tau
attribute [instance] LocPart.fin
variable {D : D7} {Tw : TwForms D} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop}
  {T : Formalism.L2.Herm.TwChTied D inQ} {H : Formalism.L2.Herm.HermColsCh D} {J : Formalism.L2.Herm.TwChJointS T H}
  {F : ∀ u, FormsTiedSym D u (H.Ch u) (H.chOf u)}
set_option maxHeartbeats 4000000 in

def stepInTw (W : TwFormsTiedS D Tw T J F) (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) (i : ℕ) (h1 : 1 ≤ i)
    (hm : i ≤ D.R.m) {p : ℕ} (G : GAtP p) (dt : ∀ β, DetTie (W.ch u μ hμ i h1 hm β).lev)
    (L : LocPart D G (T.Ch u μ i) (D.R.N i)) : StepIn (Tw.fm u μ) i hm G where
  T := (D.mem u).A.T
  bad := badQ D (T.Q μ)
  eY := twYS T F u μ i hm
  okW := okQ D (T.Q μ)
  Ch := T.Ch u μ i
  chOf := T.chOf u μ i
  lat := fun c => latCrd D i hm (T.lat u μ i c)
  K := W.ch u μ hμ i h1 hm
  val := W.val u μ hμ i h1 hm
  tw := fun β => DetTw.ofChiD (dt β) (cTw D i)
  cmpt := L.cmpt
  eC := L.eC
  loc := L.loc
  pos := L.pos
end Formalism.MainNotions.G.CmpJ
end


