-- Prove2me | Definitions.hex_c7.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_FormToCOBijectiveI
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_FormToCOBijectiveI
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:28:49.177237+00:00
-- url     : https://prove2.me/theorems/c7a90d51-6819-58ec-b073-997209675504
-- title:
--   Form To COBijective I
-- statement:
--   Definitions and structural lemmas for Form To COBijective I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CoverRefinementHodge/FormToCOBijectiveI.lean

import Mathlib
import Definitions.hex_fa.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_BridgeLApply
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_cc.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechFormsAddSmulStatement
import Definitions.hex_fc.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechBijectiveStatement
import Definitions.hex_86.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechSmulStatement
import Definitions.hex_b3.hex_df.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_FormCochPullPf
import Definitions.hex_25.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PfPull
import Theorems.hex_97.hex_86.Thm_CrystallineSemistableComparison_Om_Cech_cechOmAdd_smul
import Theorems.hex_2e.hex_b0.Thm_CrystallineSemistableComparison_Om_Cech_formToCO_bijective
import Theorems.hex_52.hex_e8.Thm_CrystallineSemistableComparison_Om_Cech_formToCO_smul
import Theorems.hex_36.hex_e0.Thm_CrystallineSemistableComparison_Om_Glob_glob_iso
import Theorems.hex_58.hex_73.Thm_CrystallineSemistableComparison_Om_Nt2_cov_aff
import Theorems.hex_cc.hex_ef.Thm_GlobalTheory_CompanionTheory_OmBridge_formToCO_smul
import Theorems.hex_83.hex_12.Thm_GlobalTheory_CompanionTheory_OmCech_cechOmAdd_smul
import Theorems.hex_61.hex_d2.Thm_GlobalTheory_CompanionTheory_OmCech_formToCO_bijective
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.CechDR GlobalTheory.HodgeCoh
namespace CrystallineSemistableComparison.Om.Nt2F
open CrystallineSemistableComparison.Om.Glob CrystallineSemistableComparison.Om.Cech CrystallineSemistableComparison.Om.Nt2
def bridgeI (hB : type_of% (@CrystallineSemistableComparison.Om.Cech.formToCO_bijective _)) (hS : type_of% (@CrystallineSemistableComparison.Om.Cech.formToCO_smul _))
    {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (U : Pb.Cov q) (a j : ℕ) :
    (formCos q U.U a).cx.H j ≃ₗ[K] CO q U.U a j :=
  LinearEquiv.ofBijective
    { toFun := formToCO q U.U a j
      map_add' := map_add _
      map_smul' := hS q U.U a j }
    (hB q U.U (cov_aff U) a j)
def lerayI (hA : type_of% (@CrystallineSemistableComparison.Om.Cech.cechOmAdd_smul _)) {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (U : Pb.Cov q) (a j : ℕ) : CO q U.U a j ≃ₗ[K] HodgeC q a j :=
  (cechOmAdd q U.U U.cover (cov_aff U) a j).toLinearEquiv (hA q U.U U.cover (cov_aff U) a j)
def isoI (hG : type_of% (@CrystallineSemistableComparison.Om.Glob.glob_iso _)) (hB : type_of% (@CrystallineSemistableComparison.Om.Cech.formToCO_bijective _))
    (hS : type_of% (@CrystallineSemistableComparison.Om.Cech.formToCO_smul _)) (hA : type_of% (@CrystallineSemistableComparison.Om.Cech.cechOmAdd_smul _))
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] (U : Pb.Cov q)
    (a j : ℕ) : HT.Hdg q a (a + j) ≃ₗ[K] HodgeC q a j :=
  ((Classical.choose (hG K) q U a j).trans (bridgeI hB hS q U a j)).trans (lerayI hA q U a j)
end CrystallineSemistableComparison.Om.Nt2F


