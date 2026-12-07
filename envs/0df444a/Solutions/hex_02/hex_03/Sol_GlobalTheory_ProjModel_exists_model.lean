-- Prove2me | solution 1 for GlobalTheory.ProjModel.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:46:49.040798+00:00
-- url     : https://prove2.me/submissions/4fa5d500-ed60-4c1c-be12-506bf4fe9d00

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Theorems.hex_dc.hex_b5.Thm_GlobalTheory_ProjModel_nefFib_of_isAmpleLB
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_ProjModel_coord_mem_smallSec
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq
import Theorems.hex_9b.hex_7e.Thm_GlobalTheory_Cartier_presents_divOfRatSec
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord
import Theorems.hex_ec.hex_a8.Thm_GlobalTheory_ProjSpace_lbIso_pull_O1
import Theorems.hex_72.hex_ba.Thm_GlobalTheory_ProjVar_Var_inter_congr
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts
open GlobalTheory GlobalTheory.ProjModel
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
namespace GlobalTheory.ProjModel
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ∃ (M : TrueGeo.Model (proj F n)) (L : HermLB M.p) (Δ : (proj F n).Dv) (r : (L.B.pull M.j).ι → (proj F n).Fnˣ), Presents Δ (L.B.pull M.j) r ∧ (proj F n).inter (fun _ => Δ) = 1 ∧ ArInt.NefFib L ∧ ∀ x : M.X, ∃ s ∈ L.smallSec, x ∈ ReciprocityTheory.ChartRestriction.G.Out.nonzeroLocus s := by
  intro F _ _ n
  have hL := LB.isLB_pull (O1_isLB (𝓞 F) n) (projModel F n).j
  obtain ⟨r, hr⟩ := exists_isRatSec hL
  have hp := presents_divOfRatSec hL hr
  refine ⟨projModel F n, hermitianTwistingSheaf (𝓞 F) n, _, r, hp, ?_, ?_, fun x => ?_⟩
  · refine (Var.inter_congr fun _ => ?_).trans (inter_projHyp F n)
    refine hp.toPic_eq.trans (Eq.trans ?_ ((proj F n).presents_hyp _).toPic_eq.symm)
    refine (cls_pull (O1_isLB (𝓞 F) n) _ _).trans ((pull_comp _ _ _).trans ?_)
    refine Eq.trans (congrArg _ ?_) (cls_pull (O1_isLB F n) _ _).symm
    exact (cls_eq_iff (LB.isLB_pull (O1_isLB (𝓞 F) n) _) (O1_isLB F n)).2 (lbIso_pull_O1 n _)
  · have := Geo.Tor.isProper_str (𝓞 F) n
    exact nefFib_of_isAmpleLB (hermitianTwistingSheaf (𝓞 F) n) (GlobalTheory.isAmple_projective_O_one (𝓞 F) n)
  · obtain ⟨a, ha⟩ := Opens.mem_iSup.1 ((iSup_nonzeroLocus_coord (𝓞 F) n).ge (Opens.mem_top x))
    exact ⟨_, coord_mem_smallSec _ n a, ha⟩
end GlobalTheory.ProjModel
