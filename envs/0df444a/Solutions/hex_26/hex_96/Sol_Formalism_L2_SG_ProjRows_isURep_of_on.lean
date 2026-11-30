-- Prove2me | solution 1 for Formalism.L2.SG.ProjRows.isURep_of_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:18:36.040052+00:00
-- url     : https://prove2.me/submissions/4a98edab-7326-4038-9b81-c7a9bfac1f16

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Theorems.hex_6a.hex_26.Thm_Formalism_MainNotions_BridgeCSchur_continuous_umat
import Theorems.hex_3f.hex_e0.Thm_Formalism_MainNotions_BridgeCSchur_umat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ProjRows
open Formalism.MainNotions.S
namespace Formalism.L2.SG.ProjRows
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hU : IsURepOn (UJset ε) σ) :
    IsURep (fun g : Formalism.REAL.UJ ε => σ (umat g)) :=
  ⟨hU.1.1, fun a b => hU.1.2 _ (Formalism.MainNotions.BridgeCSchur.umat_mem a) _ (Formalism.MainNotions.BridgeCSchur.umat_mem b),
    fun g v => hU.2.1 _ (Formalism.MainNotions.BridgeCSchur.umat_mem g) v,
    fun v => (hU.2.2 v).comp_continuous Formalism.MainNotions.BridgeCSchur.continuous_umat Formalism.MainNotions.BridgeCSchur.umat_mem⟩
end Formalism.L2.SG.ProjRows
