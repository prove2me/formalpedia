-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Ev.atPt_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:59:44.134073+00:00
-- url     : https://prove2.me/submissions/4f0597b4-4305-4bba-9e7f-d722808000f2

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_cd.hex_6c.Thm_Formalism_L2_Col_GFamS_Ev_emb_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_6d.hex_dc.Thm_Formalism_L2_Col_GFam_Ev_emb_apply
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
theorem _root_.solution (φ : F.Forms) (p : F.Pt) :
    E.atPt p (E.emb φ) = E.ev (((φ p.1 : (F.mem p.1).EqFun) : F.D p.1 → F.V) p.2) := by
  unfold atPt trPt
  rw [emb_apply, E.tr_ev]
  show E.ev (F.ρ p.1 ((F.sec p.1).mv p.2) (((φ p.1 : (F.mem p.1).EqFun) : F.D p.1 → F.V) ((F.sec p.1).rep ((F.mem p.1).cls p.2)))) = _
  rw [← (φ p.1).2, (F.sec p.1).mv_smul]
end Formalism.L2.Col.GFamS.Ev
