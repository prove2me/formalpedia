-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.fhSig_isURepOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:59:08.086255+00:00
-- url     : https://prove2.me/submissions/3c8549b7-2c79-4dbb-901c-15eee34aa50f

import Definitions.hex_47.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelDer
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Definitions.hex_00.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PolyCoef
import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Theorems.hex_48.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fhSig_of_mem
import Theorems.hex_57.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_op_mul
import Theorems.hex_c5.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_HW_continuous_torepK
import Theorems.hex_78.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_HW_onep_KG_ext
import Theorems.hex_46.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_HW_toMK_torepK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (τ : KG ε →* unitary (V →L[ℂ] V)) (hτ : Continuous τ) :
    Formalism.MainNotions.S.IsURepOn (Formalism.REAL.Kset ε) (fhSig τ) := by
  have hmul : ∀ a ∈ Kset ε, ∀ b ∈ Kset ε, a * b ∈ Kset ε := by
    intro a ha b hb
    refine ⟨Submonoid.mul_mem _ ha.1 hb.1, ?_⟩
    rw [Matrix.mul_assoc, hb.2, ← Matrix.mul_assoc, ha.2, Matrix.mul_assoc]
  have hone : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Kset ε :=
    ⟨Submonoid.one_mem _, by rw [Matrix.one_mul, Matrix.mul_one]⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [fhSig_of_mem τ hone]
    have h1 : torepK ε hone = 1 := onep_KG_ext (by rw [toMK_torepK]; rfl)
    rw [h1, map_one]
    rfl
  · intro a ha b hb
    rw [fhSig_of_mem τ ha, fhSig_of_mem τ hb, fhSig_of_mem τ (hmul a ha b hb)]
    have h1 : torepK ε (hmul a ha b hb) = torepK ε ha * torepK ε hb := onep_KG_ext (by
      rw [toMK_torepK]
      exact (congrArg₂ (· * ·) (toMK_torepK ε ha) (toMK_torepK ε hb)).symm)
    rw [h1, fh_op_mul]
  · intro g hg v
    rw [fhSig_of_mem τ hg]
    exact Unitary.norm_map _ v
  · intro v
    rw [continuousOn_iff_continuous_restrict]
    show Continuous fun x : ↥(Kset ε) => fhSig τ (x : Matrix (Fin n) (Fin n) ℂ) v
    have hc : Continuous fun x : ↥(Kset ε) =>
        ((τ (torepK ε x.2) : unitary (V →L[ℂ] V)) : V →L[ℂ] V) v :=
      (continuous_subtype_val.comp (hτ.comp (continuous_torepK ε))).clm_apply continuous_const
    refine hc.congr fun x => ?_
    rw [fhSig_of_mem τ x.2]
end ReciprocityTheory.ChartRestriction.DS.HW
