-- Prove2me | Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
-- name    : Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T12:05:37.832488+00:00
-- url     : https://prove2.me/theorems/97b8e506-bad3-56e3-88f1-2a72f8f1671d
-- title:
--   Tied EMt
-- statement:
--   Definitions and structural lemmas for Tied EMt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/TiedEMt.lean

import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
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
open Formalism.BasicNotions
namespace Formalism.L2.Rows
structure EMtTied (D : D7) (C : Formalism.L2.Forms.ColsTiedSym D) {cf : Formalism.L2.Host.CharFrame D} {nch : NChoice D}
    {tp : Formalism.L2.Host.TupTied D cf nch} {Tw : TwForms D} (tw : Formalism.L2.Forms.SymmetricTwistedColumnsAtPrimes tp C Tw) : Prop where

  mu0 : ∀ (u : D.what₂.Word) (F G : (D.mem u).P.Mt),
    inner ℂ (D.eMt u F) (D.eMt u G) = (D.fm u).ipP ((C.forms u).jM G) ((C.forms u).jM F)

  tw : ∀ (u : D.what₂.Word) (μ : D.what₂.Tup), μ ≠ D.what₂.mu0 → ∀ (F G : (D.PTw u μ).Mt),
    inner ℂ (D.eMtTw u μ F) (D.eMtTw u μ G) = (Tw.fm u μ).ipP (tw.ptE.jM u μ G) (tw.ptE.jM u μ F)
def IsoWith {M A : Type} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (e : M →ₗ[ℂ] A) (B : M → M → ℂ) : Prop :=
  ∀ F G, inner ℂ (e F) (e G) = B F G
end Formalism.L2.Rows
end


