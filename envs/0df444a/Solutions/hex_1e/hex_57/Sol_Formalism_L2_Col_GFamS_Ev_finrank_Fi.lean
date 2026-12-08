-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Ev.finrank_Fi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:03:52.978162+00:00
-- url     : https://prove2.me/submissions/4ee5d734-f469-4953-9c4d-095a5005b7c6

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_f0.hex_bf.Thm_Formalism_L2_Col_GFamS_Ev_emb_li
import Theorems.hex_7d.hex_4d.Thm_Formalism_L2_Col_GFamS_Ev_span_basis
import Theorems.hex_b5.hex_2e.Thm_Formalism_L2_Col_GFam_Ev_emb_li
import Theorems.hex_c3.hex_81.Thm_Formalism_L2_Col_GFam_Ev_span_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFamS.Ev
variable {F : GFamS K} {σ : K →+* ℂ} (E : F.Ev σ)
namespace Formalism.L2.Col.GFamS.Ev
theorem _root_.solution (h : F.Ok) : finrank ℂ E.Fi = F.hDim h := by
  rw [← E.span_basis (F.hB h), finrank_span_eq_card (E.emb_li h _ (F.hB h).linearIndependent), Fintype.card_fin]
end Formalism.L2.Col.GFamS.Ev
