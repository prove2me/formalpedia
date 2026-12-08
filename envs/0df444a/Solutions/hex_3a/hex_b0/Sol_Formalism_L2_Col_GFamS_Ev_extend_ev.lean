-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Ev.extend_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:38:26.670458+00:00
-- url     : https://prove2.me/submissions/c7f3ebd3-a7d6-4228-8ae8-81309c9a5a30

import Mathlib
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Definitions.hex_c9.hex_ba.Def_Formalism_LocalToGlobal_Columns_GFamSEv
import Theorems.hex_d8.hex_c9.Thm_Formalism_L2_Col_GFamS_Ev_ev_eq_lin
import Theorems.hex_8d.hex_ab.Thm_Formalism_L2_Col_GFamS_Ev_co_lin
import Theorems.hex_88.hex_fe.Thm_Formalism_L2_Col_GFam_Ev_co_lin
import Theorems.hex_a2.hex_1e.Thm_Formalism_L2_Col_GFam_Ev_ev_eq_lin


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
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] (ℓ : F.V →ₛₗ[σ] M) (x : F.V) : E.extend ℓ (E.ev x) = ℓ x := by
  rw [extend, LinearMap.comp_apply, ev_eq_lin, co_lin, Fintype.linearCombination_apply]
  conv_rhs => rw [← F.bV.sum_repr x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (LinearMap.map_smulₛₗ ℓ _ _).symm
end Formalism.L2.Col.GFamS.Ev
