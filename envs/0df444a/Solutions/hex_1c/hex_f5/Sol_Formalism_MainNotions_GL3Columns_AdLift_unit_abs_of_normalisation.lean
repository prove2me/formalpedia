-- Prove2me | solution 1 for Formalism.MainNotions.GL3Columns.AdLift.unit_abs_of_normalisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:46:20.59617+00:00
-- url     : https://prove2.me/submissions/75ac835f-1ce5-44fd-ae84-552c1ad89a66

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_34.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_KerTiesI
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Theorems.hex_c2.hex_d8.Thm_Formalism_MainNotions_GL3Columns_unit_abs_of_normalisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.StandardLatticesGL3
namespace Formalism.MainNotions.GL3Columns
namespace AdLift
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {e : FamE D} {Q : DtAd D} {u : D.what₂.Word}
    {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {O : LiftObj D C} {i : ℕ} (A : AdLift D cc δ e Q O i) (h : kjOne D cc δ)
    (he : e00 D e (D.R.N i) (D.R.N (i + 1)) ∈ TT D (tor0 D cc δ) (D.R.N i) (D.R.N (i + 1))) (hw : A.WeightGeneratorsInLattice) :
    ∃ c0 : ℂ, A.Θ.IsResidueClassZero c0 ∧ ‖c0‖ = (Real.sqrt (normSq D (tor0 D cc δ) (La0 D (tor0 D cc δ) (D.R.N i) (D.R.N (i + 1)))
      (e00 D e (D.R.N i) (D.R.N (i + 1)))))⁻¹ := by
  exact Formalism.MainNotions.GL3Columns.unit_abs_of_normalisation h _ _ _ he A.Θ hw
end AdLift
end Formalism.MainNotions.GL3Columns
