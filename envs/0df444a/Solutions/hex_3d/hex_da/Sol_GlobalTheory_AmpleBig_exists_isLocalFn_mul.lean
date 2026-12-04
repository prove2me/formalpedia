-- Prove2me | solution 1 for GlobalTheory.AmpleBig.exists_isLocalFn_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:01:12.107422+00:00
-- url     : https://prove2.me/submissions/71a84fef-ee87-4608-aa61-aa5d9a250f3b

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Theorems.hex_d1.hex_13.Thm_GlobalTheory_LBGerm_mem_secOn_of_germ
import Theorems.hex_b1.hex_09.Thm_GlobalTheory_exists_sec_eq_pow_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory
open GlobalTheory.AmpleBig
variable {X : Scheme.{0}} {L : LB X}
namespace GlobalTheory.AmpleBig
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) {q : ℕ}
    (s : (lbPow L q).Sec) (J : PUnit → L.ι) {e : ℕ} (y : Fin e → Γ(X, nonzeroLocus s)) :
    ∃ a, 1 ≤ a ∧ ∀ i, IsLocalFn (inf_le_right : nonzeroLocus s ⊓ powChart L J ≤ powChart L J)
      (q * a) (resG X inf_le_right (powFn s J) ^ a * resG X inf_le_left (y i)) := by
  choose N hN using fun i => exists_sec_eq_pow_mul (m := 0) hL s
    (fun J => resG X inf_le_left (y i))
    (LBGerm.mem_secOn_of_germ (M := lbPow L 0) _ fun z J J' hs hJ hJ' => by
      rw [gm_lbPow_g 0 (𝟙 X) z J J' hJ hJ', pow_zero, Units.val_one, one_mul]
      exact (gs_res (𝟙 X) z inf_le_left ⟨hs, hJ⟩ (y i)).trans
        (gs_res (𝟙 X) z inf_le_left ⟨hs, hJ'⟩ (y i)).symm)
  refine ⟨Finset.univ.sup N + 1, Nat.le_add_left _ _, fun i => ?_⟩
  obtain ⟨u, hu⟩ := hN i (Finset.univ.sup N + 1)
    ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))
  exact ⟨secCast (zero_add _) u, hu J⟩
end GlobalTheory.AmpleBig
