-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OmGlobTerm.morU_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:31:09.093119+00:00
-- url     : https://prove2.me/submissions/1da719a2-154f-47c5-8252-a3c9edecfcc3

import Mathlib
import Definitions.hex_5c.hex_7a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_PullHEq
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_98.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapMPull
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_18.hex_01.Thm_GlobalTheory_CompanionTheory_CosieveBC_hom_ext
import Theorems.hex_dc.hex_c0.Thm_GlobalTheory_CompanionTheory_KFin_sq_surj
import Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_33.hex_75.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_hom_ext
import Theorems.hex_ce.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_hom_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob GlobalTheory.CompanionTheory.CechSerre
universe w
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmGlobTerm
variable {K : Type} [CommRing K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.OmGlobTerm
theorem _root_.solution (hu : 𝟙 X ≫ q = q) (a : ℕ) (Q Q' : ObjectProperty (Thick (smFun X q)))
    (h : ∀ T, Q' T → Q ((pullM (𝟙 X) hu a).G.obj T)) (hle : Q' ≤ Q) (n : ℕ) (x) :
    (morU (pullM (𝟙 X) hu a) (U := Q) (U' := Q') h).pull n x = (resU (HT.grT (smFun X q) a) hle).pull n x := by
  symm
  refine CrystallineSemistableComparison.P.prism (resU (HT.grT (smFun X q) a) hle) (morU (pullM (𝟙 X) hu a) (U := Q) (U' := Q') h)
    { app := fun T => ObjectProperty.homMk (idT hu T.obj)
      naturality := fun T T' f => ?_ } ?_ n x
  · refine ObjectProperty.hom_ext _ ?_
    exact hom_ext (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) rfl
  · intro T x
    obtain ⟨y, hy, rfl⟩ := HT.sq_surj _ _ x
    rfl
end GlobalTheory.CompanionTheory.OmGlobTerm
