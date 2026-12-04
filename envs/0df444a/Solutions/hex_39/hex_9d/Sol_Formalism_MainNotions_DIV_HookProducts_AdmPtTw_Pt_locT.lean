-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.AdmPtTw.Pt_locT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:28:02.460429+00:00
-- url     : https://prove2.me/submissions/3c7aea23-3c98-4d83-8513-b9d406f7b455

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Theorems.hex_40.hex_a5.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_blk_IntSpan_of
import Theorems.hex_cc.hex_d2.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_emb_memT
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPtTw
variable {D : D7} {T : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}
namespace Formalism.MainNotions.DIV.HookProducts.AdmPtTw
theorem _root_.solution (P : PendTw D T u μ) (h4 : ∀ τ, Formalism.MainNotions.PrimeDegreeVariant.IsBr (Nm_succ D.R) (lamTr D u τ) (sgTr D u τ) (P.br τ))
    (hPF : ∀ φ ∈ (T.fm u μ).Fi D.R.m, PtT D u μ φ ∈ (T.fm u μ).ptC) (w : D.what₂.places.Pl) :
    ∀ x ∈ (T.fm u μ).S D.R.m w,
      ∃ y ∈ (T.fm u μ).SP w, (T.fm u μ).ptEmb y = PtT D u μ ((T.fm u μ).emb D.R.m x) := by
  intro x hx
  refine (P.pt_co w _ (hPF _ (emb_memT _ x))).mpr (fun c => ?_)
  rw [P.Pt_eq w _ (emb_memT _ x) c]
  exact blk_IntSpan_of P.br h4 w _ (P.lat_co w x hx c)
end Formalism.MainNotions.DIV.HookProducts.AdmPtTw
