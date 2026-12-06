-- Prove2me | solution 1 for Formalism.L2.G.Pend.polDel_hv_nu
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:40.335034+00:00
-- url     : https://prove2.me/submissions/fb3e3892-6389-4f3d-97a9-c6c3216c2ac7

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_1f.hex_99.Thm_Formalism_L2_G_Pend_cMu_toNat
import Theorems.hex_91.hex_f9.Thm_Formalism_L2_G_Pend_colHt_le
import Theorems.hex_db.hex_42.Thm_Formalism_L2_G_Pend_polDel_hv
import Theorems.hex_fb.hex_4c.Thm_Formalism_L2_G_Pend_subD_hvEven
import Theorems.hex_4c.hex_9c.Thm_Formalism_L2_G_Pend_sum_colHt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem solution (j : ℕ) (x : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf)
    (c : ∀ v : X.Pl, Fin (X.G.P.n' v) → ℕ) (h : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), Fin (c v s) → ℕ)
    (hh : ∀ v s k, h v s k ≤ NN X.G.P.m X.t j) :
    polDel X Kc j (∏ v, ∏ s, if IsOddPos s
        then hvOdd X j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven X j v s (x v s) (c v s) (h v s) (hh v s)) =
      ∏ v, ∏ s, if IsOddPos s
        then hvOdd' X Kc j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven' X Kc j v s (x v s) (c v s) (h v s) (hh v s) *
          (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat := by
  have key := polDel_hv X Kc j x (fun v s => (cMu X j v s).toNat) (fun v s k => X.colHt v (j + 1) s k.val)
    (fun v s => hvEven X j v s (x v s) (c v s) (h v s) (hh v s))
    (fun v s _ k => colHt_le X v j s k.val) (fun v s _ => cMu_toNat X v j s) (fun v s _ => sum_colHt X v j s)
  rw [key]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun s _ => ?_
  by_cases ho : IsOddPos s
  · rw [if_pos ho, if_pos ho]
  · rw [if_neg ho, if_neg ho, subD_hvEven X Kc j v s ho]
