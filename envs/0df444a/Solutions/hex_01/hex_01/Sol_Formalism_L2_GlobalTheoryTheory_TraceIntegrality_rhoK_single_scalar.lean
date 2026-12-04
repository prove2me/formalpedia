-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rhoK_single_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:35:49.430295+00:00
-- url     : https://prove2.me/submissions/c3e98b90-ed70-4f68-93ca-3c67b1c70a4c

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Theorems.hex_85.hex_c2.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_trAct_single_scalar
import Theorems.hex_a6.hex_69.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detTwK_single_scalar
import Theorems.hex_70.hex_9e.Thm_Formalism_L2_Col_brp_wsum
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (lam : ι → DomWeight n) (τ : ι) (t : Kˣ) :
    rhoK lam (Pi.mulSingle τ (brpSc K t)) = ((t : K) ^ wsum (lam τ)) • (1 : Module.End K (VV K lam)) := by
  apply LinearMap.ext
  intro F
  apply Subtype.ext
  show actP lam (Pi.mulSingle τ (brpSc K t)) F.1 = ((t : K) ^ wsum (lam τ)) • F.1
  unfold actP
  rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply, trAct_single_scalar K lam τ t F.1 F.2, detTwK_single_scalar, smul_smul]
  congr 1
  have ht : (t : K) ≠ 0 := t.ne_zero
  rw [wsum, brp_wsum, ← zpow_natCast, ← zpow_add₀ ht]
  congr 1
  push_cast
  ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
