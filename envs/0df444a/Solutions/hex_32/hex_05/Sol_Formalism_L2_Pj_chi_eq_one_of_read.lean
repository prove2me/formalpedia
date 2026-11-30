-- Prove2me | solution 1 for Formalism.L2.Pj.chi_eq_one_of_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:31:36.195893+00:00
-- url     : https://prove2.me/submissions/70e02aa8-fd13-4e03-b230-66a42e2a5e79

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
import Theorems.hex_50.hex_fb.Thm_Formalism_L2_Pj_rdU_lact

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
variable (U : Unf Xo c σ r)
namespace Formalism.L2.Pj
theorem _root_.solution (hU : IsUnf U) (hR : RdInvG U) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hdn : Dom a n)
    {f : Rul Xo c} (hf : f ∈ sec Xo c a n) {k : U.Comp} {γ : GL (Fin r) E} (hγ : γ ∈ (U.X k).Γ)
    {x : Frame (U.X k).Ψ r} (hx : x ∈ (U.X k).dom) (h0 : rdU U f k x ≠ 0) :
    (U.X k).χ (laU U a n k) γ = 1 := by
  have e1 := rdU_lact U hU hdn hf k γ hγ x hx
  rw [hR a n hdn f hf k γ hγ x hx] at e1
  have e2 : ((U.X k).χ (laU U a n k) γ - 1) * rdU U f k x = 0 := by
    rw [sub_mul, ← e1]; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right h0)
end Formalism.L2.Pj
