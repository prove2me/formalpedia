-- Prove2me | Definitions.hex_2f.hex_be.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightInverseContinuity
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightInverseContinuity
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:19:41.042433+00:00
-- url     : https://prove2.me/theorems/2fbe6237-0061-5bcc-9331-31fe9166d018
-- title:
--   Weight Inverse Continuity
-- statement:
--   Definitions and structural lemmas for Weight Inverse Continuity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightInverseContinuity.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_0f.hex_c3.Thm_Formalism_L2_DIV_CSD_wt_pos
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.AdelicQuotientData
namespace WeightInverseContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
def invL (z : Lie E a) : Lie E a := toL (Matrix.of z)⁻¹
variable [IsTotallyComplex E]
theorem wt_pos (hK1 : K1) (hk : 1 ≤ a) (M : ℕ) (g : GA E a) : 0 < wt M g :=
  pow_pos (lt_min one_pos ((hK1 E a hk).2.1 g)) M
theorem wt_cont (hK1 : K1) (hk : 1 ≤ a) (M : ℕ) : Continuous (wt M : GA E a → ℝ) :=
  (continuous_const.min (hK1 E a hk).1).pow M
def tf (hK1 : K1) (hk : 1 ≤ a) (M : ℕ) (θ : Sm E a) (hc : Continuous θ.1)
    (hb : ∃ C, ∀ g, ‖θ.1 g‖ ≤ C * wt M g) : XB E a :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun g => θ.1 g / (wt M g : ℂ))
    (hc.div (Complex.continuous_ofReal.comp (wt_cont hK1 hk M)) fun g => by
      exact_mod_cast (wt_pos hK1 hk M g).ne')
    hb.choose (fun g => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (wt_pos hK1 hk M g).le,
        div_le_iff₀ (wt_pos hK1 hk M g)]
      exact hb.choose_spec g)
end WeightInverseContinuity
end PositivityTheory.AdelicQuotientData
end


