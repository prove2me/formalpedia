-- Prove2me | solution 1 for GlobalTheory.InterModel.interNum_one_eq_hdim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:39:10.816087+00:00
-- url     : https://prove2.me/submissions/736cd522-c4bd-4a48-be8f-ad3dac4bc8b2

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Theorems.hex_aa.hex_95.Thm_GlobalTheory_InterModel_interNum_cons_eq_cokernel
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
namespace GlobalTheory.InterModel
theorem _root_.solution (F : X.Modules) {M : LB X} (hM : M.IsLB) (σ : LB.Sec M)
    [Mono (cut F hM σ)] (hF : FiniteCohTwists k F)
    (h : ∀ n, 0 < n → Subsingleton (coh (cokernel (cut F hM σ)) n)) :
    interNum k F ![M] = hdim k (cokernel (cut F hM σ)) 0 :=
  (interNum_cons_eq_cokernel F hM σ hF (P := ![]) isEmptyElim).trans
    ((interNum_of_isEmpty k _ _).trans (chi_eq_hdim_zero k h))
end GlobalTheory.InterModel
