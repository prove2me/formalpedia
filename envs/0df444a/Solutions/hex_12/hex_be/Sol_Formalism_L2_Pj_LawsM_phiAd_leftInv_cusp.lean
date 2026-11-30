-- Prove2me | solution 1 for Formalism.L2.Pj.LawsM.phiAd_leftInv_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:39.265884+00:00
-- url     : https://prove2.me/submissions/c74dc993-1251-4ed4-b490-0291c010e50f

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Theorems.hex_a5.hex_f5.Thm_Formalism_L2_Pj_LawsM_phiAd_leftInv
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Pj
namespace LawsM
theorem _root_.solution {D : D7} {T : Core D} (h : LawsM T) {j : ℕ} (hj : InR D j)
    {σ : T.Q.c.F →+* ℂ} (hσ : GoodEmb T.Q.c σ) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hdn : Dom a n)
    {f : T.R j} (hf : f ∈ T.cuspA j a n) :
    ∀ γ ∈ GQ (T.V j σ), ∀ g, T.phiAd j σ a f (γ * g) = T.phiAd j σ a f g :=
  h.phiAd_leftInv hj hσ hdn (cusp_le_sec (T.Q.Xo j) T.Q.c (T.U j) a n hf)
end LawsM
end Formalism.L2.Pj
