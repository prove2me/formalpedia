-- Prove2me | solution 1 for Formalism.L2.Col.evzTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T20:59:59.711386+00:00
-- url     : https://prove2.me/submissions/05fd4cb5-21bc-4aff-84c8-5c92216951f6

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_7d.hex_41.Def_Formalism_LocalToGlobal_Columns_TiedXpW
import Theorems.hex_4b.hex_e1.Thm_Formalism_L2_Col_chi_ka
import Theorems.hex_7b.hex_59.Thm_Formalism_L2_Col_evz_core
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_6a.hex_25.Thm_Formalism_L2_Col_embT_eq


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {d : ColDat} (a : ColArgs d) (hS : SpStd d.toColBase) (hH : HostHyp d) (hP : PtSurjP d) (hQ : PtSurj d)
namespace Formalism.L2.Col
theorem _root_.solution (u : d.what₂.Word) (hM : TilMove a u)
    (W : CF.ValTied (D := d.colRec a) u (atTTied a hH u).eV d.R.m le_rfl (classAgreement a hS hH hQ u d.R.m le_rfl))
    (hW : ∀ s, (W.eY s).1 = s.1) :
    CF.EvzTie (tilAd a hS hH hP hQ u hM) W (tieEWz a u) := by
  intro φ c s s' hTr
  have hs : frMul d.σ₀ (ufGL d.X.E (d.R.N d.R.m) (d.tilMv u c).1)⁻¹ s = s' := by
    refine evz_core u c s s' fun τ => ?_
    have h := hTr τ
    have e1 := congrFun (hW s) τ
    have e2 := congrFun (hW s') τ
    have e3 := embT_eq a hH
    rw [e1, e2, e3] at h
    exact h
  refine Eq.trans ?_ (congrArg (fun t => t * φ (((d.colRec a).fm u).til c) s') (chi_ka a hS hH hP hQ u hM c).symm)
  refine Eq.trans ?_ (congrArg (fun t => d.σ₀ (((d.lev d.R.m).chr (d.tilMv u c).2 : d.X.Kˣ) : d.X.K) *
    φ (((d.colRec a).fm u).til c) t) hs)
  rfl
end Formalism.L2.Col
