-- Prove2me | solution 1 for GlobalTheory.exists_sec_finite_subset_of_isQuasiAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:46.802991+00:00
-- url     : https://prove2.me/submissions/2e7abced-5e43-48b0-87bb-788d0e04dee3

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_1a.hex_eb.Thm_GlobalTheory_exists_finite_subset_le_of_basis
import Theorems.hex_a4.hex_60.Thm_GlobalTheory_nonzeroLocus_add_le
import Theorems.hex_18.hex_d2.Thm_GlobalTheory_nonzeroLocus_le_add_sup
import Theorems.hex_34.hex_2d.Thm_GlobalTheory_isAffineOpen_nonzeroLocus_add
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_basicOpen
import Theorems.hex_d5.hex_87.Thm_GlobalTheory_nonzeroLocus_secZero
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory
variable {X : Scheme.{0}} {L M : LB X}
namespace GlobalTheory
theorem _root_.solution [X.IsQuasiAffine] (hM : M.IsLB) {S : Set X}
    (hS : S.Finite) {U : X.Opens} (hU : S ⊆ U) : ∃ s : M.Sec,
      S ⊆ nonzeroLocus s ∧ nonzeroLocus s ≤ U ∧ IsAffineOpen (nonzeroLocus s) := by
  obtain ⟨_, ⟨s, rfl, ha⟩, h₁, h₂⟩ := exists_finite_subset_le_of_basis
    (fun A : X.Opens => ∃ s : M.Sec, nonzeroLocus s = A ∧ IsAffineOpen A)
    ⟨_, nonzeroLocus_secZero, isAffineOpen_bot X⟩
    (fun x U hx => by
      obtain ⟨k, hk⟩ := exists_chart hM x
      obtain ⟨_, ⟨r, hr, rfl⟩, hx, hle⟩ := Opens.isBasis_iff_nbhd.1
        (Scheme.IsQuasiAffine.isBasis_basicOpen X) (show x ∈ U ⊓ M.U k from ⟨hx, hk⟩)
      obtain ⟨u, hu⟩ := exists_sec_nonzeroLocus_eq_basicOpen hM r k (hle.trans inf_le_right)
      exact ⟨_, ⟨u, hu, hr⟩, hx, hle.trans inf_le_left⟩)
    (by
      rintro _ _ ⟨s, rfl, hs⟩ ⟨t, rfl, ht⟩
      exact ⟨_, ⟨s + t, rfl, isAffineOpen_nonzeroLocus_add hs ht⟩,
        nonzeroLocus_add_le _ _, nonzeroLocus_le_add_sup _ _,
        add_comm t s ▸ nonzeroLocus_le_add_sup t s⟩) hS hU
  exact ⟨s, h₁, h₂, ha⟩
end GlobalTheory
