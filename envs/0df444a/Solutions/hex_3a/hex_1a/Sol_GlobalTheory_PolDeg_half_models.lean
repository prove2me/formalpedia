-- Prove2me | solution 1 for GlobalTheory.PolDeg.half_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:08:34.40072+00:00
-- url     : https://prove2.me/submissions/7e01836b-59d9-4073-9825-a552818106be

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_a6.hex_ee.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__EqZeroIffSubsingleton_b2bcc44c826ba9bb
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_8d.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_QuotientTiedToDatum
import Definitions.hex_a7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InhabitedAndRefines
import Definitions.hex_0c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfRankOne
import Theorems.hex_94.hex_86.Thm_GlobalTheory_PolDeg_evenDefect_one_iff
import Theorems.hex_fa.hex_9c.Thm_GlobalTheory_PolDeg_evenDefect_rescale
import Theorems.hex_9d.hex_7c.Thm_GlobalTheory_PolDeg_half_ofDeg
import Theorems.hex_31.hex_d3.Thm_GlobalTheory_PolDeg_exists_half_rank_one
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PolDeg
theorem _root_.solution :
    (∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R), EvenDefect D (fun _ => 1) ↔ D.PsiEven) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (h g : D.X → (FractionRing R)ˣ), EvenDefect D h →
      EvenDefect (rescale D g) (fun χ : D.X => h χ * g (-χ) * (g χ)⁻¹)) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R) (h : D.TauBimult),
      Half (ofDeg D h) (RingHom.id R) D (AddEquiv.refl _) fun _ _ => 1) ∧
    ∀ (k : Type) [Field k], ∃ (Q : Data (PowerSeries k)) (D : DegPre (PowerSeries k)) (e : D.X ≃+ Q.X),
      Module.finrank ℤ Q.X = 1 ∧ Half Q (RingHom.id _) D e (fun _ _ => 1) ∧ EvenDefect D fun _ => 1 :=
  ⟨fun _ _ _ D => evenDefect_one_iff D, fun _ _ _ D h g H => evenDefect_rescale D h g H,
    fun _ _ _ D h => half_ofDeg D h, fun k _ => exists_half_rank_one k⟩
end GlobalTheory.PolDeg
