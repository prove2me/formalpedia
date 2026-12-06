-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OmGlobSite.rho_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:54:02.413017+00:00
-- url     : https://prove2.me/submissions/f364fe12-ce43-48d9-855a-0417038e48c9

import Mathlib
import Definitions.hex_5c.hex_7a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_PullHEq
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_21.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedRestrictPullBijective
import Definitions.hex_93.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechHodgeToCohomologyIsoStatement
import Definitions.hex_18.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverIntersectionGradedVanishStatement
import Definitions.hex_bc.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverStarIsCosieveStatement
import Definitions.hex_3c.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechHodgeDegenerationNatural
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_d6.hex_3f.Thm_GlobalTheory_HodgeCoh_HdR_pull_comp
import Theorems.hex_eb.hex_71.Thm_GlobalTheory_HodgeCoh_HypF_pull_comp
import Theorems.hex_e2.hex_f0.Thm_GlobalTheory_HodgeCoh_Hyp_pull_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmGlobSite
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.OmGlobSite
theorem _root_.solution {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (p : Y ⟶ Spec (CommRingCat.of K))
    (u : X ⟶ Y) (hu : u ≫ p = q) (U : Cov q) (W : Cov p) (a n : ℕ)
    (hG : ∀ T, KC q U a T → KC p W a ((pullM u hu a).G.obj T)) (x : HT.Hdg p a n) :
    rho q U a n (HT.pullH u hu a n x) =
      (morU (pullM u hu a) (U := KC p W a) (U' := KC q U a) hG).pull n (rho p W a n x) := by
  have h1 := (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id K) (pullM u hu a)
    (CH.Mor.restrict (HT.grT (smFun X q) a) (KC q U a).ι) n x).1
  have h2 := (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id K)
    (CH.Mor.restrict (HT.grT (smFun Y p) a) (KC p W a).ι)
    (morU (pullM u hu a) (U := KC p W a) (U' := KC q U a) hG) n x).1
  change (CH.Mor.restrict (HT.grT (smFun X q) a) (KC q U a).ι).pull n ((pullM u hu a).pull n x) =
    (morU (pullM u hu a) (U := KC p W a) (U' := KC q U a) hG).pull n
      ((CH.Mor.restrict (HT.grT (smFun Y p) a) (KC p W a).ι).pull n x)
  rw [← h1, ← h2]
  rfl
end GlobalTheory.CompanionTheory.OmGlobSite
