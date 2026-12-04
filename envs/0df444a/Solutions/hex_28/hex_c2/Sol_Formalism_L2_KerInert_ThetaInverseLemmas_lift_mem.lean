-- Prove2me | solution 1 for Formalism.L2.KerInert.ThetaInverseLemmas.lift_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:59:53.556476+00:00
-- url     : https://prove2.me/submissions/6ddfe4f5-c336-4a25-9094-24ad21dfeb89

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
open scoped Matrix
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.ThetaInverseLemmas
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n] (R' : Subring ℂ_[p]) (X : Matrix n n ℂ_[p])
    (hX : ∀ i j, X i j ∈ R') : X.det ∈ R' ∧ ∀ i j, X.adjugate i j ∈ R' := by
  let Xl : Matrix n n R' := Matrix.of fun i j => ⟨X i j, hX i j⟩
  have hX' : R'.subtype.mapMatrix Xl = X := by
    ext i j
    rfl
  constructor
  · rw [← hX', ← RingHom.map_det]
    exact (Xl.det).2
  · intro i j
    rw [← hX', ← RingHom.map_adjugate]
    exact (Xl.adjugate i j).2
end Formalism.L2.KerInert.ThetaInverseLemmas
