-- Prove2me | solution 1 for GlobalTheory.LabLaws.labTameS_of_labTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:04:45.911043+00:00
-- url     : https://prove2.me/submissions/3b64a8b4-a48c-47d1-abbe-21ab736941a7

import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Definitions.hex_33.hex_67.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolCoeffZero
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
import Definitions.hex_e4.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_LabTameOfLabTie
import Theorems.hex_25.hex_71.Thm_GlobalTheory_GoodRowMono_separable_prod_teich
import Theorems.hex_f6.hex_91.Thm_GlobalTheory_WeilDeligne_WD_inePol_wild_of_natDegree_lab
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_8b.hex_c4.Thm_UpperTheory_GalN_Aw_dim
import Theorems.hex_6c.hex_59.Thm_UpperTheory_GalS_RelU_dim
import Theorems.hex_2d.hex_27.Thm_UpperTheory_GalS_SepW_ncW
import Theorems.hex_a2.hex_6c.Thm_UpperTheory_GalS_nc_iff
import Theorems.hex_45.hex_f3.Thm_UpperTheory_GalS_thr_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.LabLaws
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.LabLaws
theorem _root_.solution {T : GlobalTheory.RowTie.WDTie N A} {τ : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ}
    {γ : Fin 2 → PlE H → G H.E N.Om} (hT : LabTie T τ γ) : UpperTheory.GalS.LabTameS N A := by
  refine ⟨fun k v a ha σ hσ hw => ?_, fun k v a ha hs hb => ?_⟩
  · haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩
    rw [(hT k v).2.2, ← T.dim] at ha
    rw [T.inePol _ a σ hσ, ← T.dim]
    exact WD.inePol_wild_of_natDegree_lab ha hw
  · haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩
    rw [(hT k v).2.2, ← T.dim] at ha
    rw [(hT k v).2.2] at hs
    refine (UpperTheory.GalS.nc_iff T a).2 (UpperTheory.GalS.SepW.ncW ⟨WD.tame_of_natDegree_lab ha, _, (hT k v).2.1.1, ?_⟩
      (UpperTheory.GalS.thr_split (H.g_prime k) (A.plGw_over k v) (N.g_split k) (by rwa [T.dim])))
    rw [WD.inePol_eq_of_natDegree_lab _ _ _ ha]
    exact GlobalTheory.GoodRowMono.separable_prod_teich _ (hT k v).1 hs
end GlobalTheory.LabLaws
