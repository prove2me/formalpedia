-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.ev_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:39:27.069583+00:00
-- url     : https://prove2.me/submissions/0ddfe54e-9cf7-4b80-aa99-f14e7c43da00

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr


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
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution (h : S.Ok) (c : S.Cl) (v : S.V) :
    letI := h.fintypeStab (S.outSec.rep c)
    E.ev (avg h c v) = ((Fintype.card (MulAction.stabilizer S.G (S.outSec.rep c)) : ℂ)⁻¹) •
      ∑ γ : MulAction.stabilizer S.G (S.outSec.rep c), E.tr (γ : S.G) (E.ev v) := by
  classical
  letI := h.fintypeStab (S.outSec.rep c)
  unfold avg
  rw [LinearMap.smul_apply, LinearMap.map_smulₛₗ, map_inv₀, map_natCast, LinearMap.sum_apply, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun γ _ => (E.tr_ev _ _).symm
end Formalism.L2.Col.GSD.Ev
