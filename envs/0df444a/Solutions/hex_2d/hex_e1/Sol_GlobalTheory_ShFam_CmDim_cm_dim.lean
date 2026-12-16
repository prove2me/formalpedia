-- Prove2me | solution 1 for GlobalTheory.ShFam.CmDim.cm_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:44:10.093577+00:00
-- url     : https://prove2.me/submissions/61f2f685-8fc2-43f3-a827-09eaffe2c97d

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Theorems.hex_81.hex_e1.Thm_GlobalTheory_ShFam_CmDim_finrank_host
import Theorems.hex_33.hex_09.Thm_GlobalTheory_ShFam_CmDim_card_tau
import Theorems.hex_83.hex_16.Thm_GlobalTheory_ShFam_CmDim_cmList_nonempty
import Theorems.hex_e2.hex_fa.Thm_Formalism_HC_Frame_two_pow_le_ord
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_cf.hex_91.Thm_GlobalTheory_PinNum_finrank_host
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CmDim
namespace GlobalTheory.ShFam.CmDim
theorem _root_.solution : ∀ (D : D7) (A : Amb D), Nonempty (CmList A) ∧ 2 < Module.finrank ℚ D.host.E / 2 ∧
    ∀ (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (i : s.Comp),
      (Φ.C i).Y.dim = Formalism.DegreeFormula.dimFl D.what₂.Tau N := by
  intro D A
  refine ⟨cmList_nonempty A, ?_, fun N j S κ s Φ i => ?_⟩
  · rw [finrank_host]
    have h : 2 ^ 2 ≤ 2 ^ D.R.e := Nat.pow_le_pow_right two_pos D.host.two_le_e
    have h' : 2 ^ D.R.e ≤ D.R.ord := by
      exact D.R.toFrame.two_pow_le_ord
    omega
  · rw [Φ.dim_eq i, Formalism.DegreeFormula.dimFl, card_tau]
end GlobalTheory.ShFam.CmDim
