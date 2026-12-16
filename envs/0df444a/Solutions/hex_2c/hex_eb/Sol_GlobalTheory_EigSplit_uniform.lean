-- Prove2me | solution 1 for GlobalTheory.EigSplit.uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:25:10.082851+00:00
-- url     : https://prove2.me/submissions/995a2e90-eb16-468b-872b-52f20ef5fde2

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_b2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodPlaceAvoidsBadSetsStatement
import Definitions.hex_a3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodPlaceHeckeEigenMatchStatement
import Definitions.hex_f3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointsEqualEigenMatchStatement
import Definitions.hex_ef.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaEigenCompatibilityFirst
import Theorems.hex_29.hex_a9.Thm_GlobalTheory_EigSplit_eig_zero
import Theorems.hex_ae.hex_c0.Thm_GlobalTheory_EigSplit_summandEigen
import Theorems.hex_dc.hex_dd.Thm_GlobalTheory_EigSplit_eigenAgree
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6b.hex_55.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_Q0
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.EigSplit
namespace GlobalTheory.EigSplit
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), ∀ (X : GlobalTheory.NJoin.RealAt D P.cf P.C P.tp) (_ : GlobalTheory.NJoin.Agree X P.M P.rep), Formalism.MainNotions.SumRepresentations.Conclusion41 D → Formalism.MainNotions.SumRepresentations.adm7 D → Formalism.MainNotions.SumRepresentations.tieLab D → ∀ (i : D.nd.Loc) (hμ : Formalism.IndefR.RecTie.Used0 D (D.nd.mu i)) (j : Fin D.R.m) (hj : j.1 + 1 = D.nd.j i), ∀ (x : D.nd.X i) Pp, GlobalTheory.Hk3.Good X.R (X.tupT (D.nd.mu i)) Pp → Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) (Pp.under (𝓞 D.host.F)) → Pp ∉ D.nd.S i → Pp ∉ D.nd.Q i → ∀ d, GlobalTheory.Hk3.IsLab (Formalism.IndefR.Links.Vc D j) Pp d → ∃ c : ℂ, ∀ Q : D.naut.AV i, D.naut.ptV i Q = some x → ∀ f' : D.what₂.Mt (D.nd.mu i) (j.1 + 1), (hj ▸ f' : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) ∈ D.naut.typeV i Q → ∀ g, ∑ γ ∈ GlobalTheory.Hk3.rep (Formalism.IndefR.Links.Vc D j) Pp d, X.fn hμ j f' (g * γ) = c • X.fn hμ j f' g := by
  intro hAF hL D P X hAg h41 h7 hTie i hμ j hj x Pp hG hS hPS hPQ d hd
  by_cases hex : ∃ (Q0 : D.naut.AV i) (f0 : D.what₂.Mt (D.nd.mu i) (j.1 + 1)), D.naut.ptV i Q0 = some x ∧
      (hj ▸ f0 : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) ∈ D.naut.typeV i Q0 ∧ f0 ≠ 0
  · obtain ⟨Q0, f0, hQ0, hf0, hf00⟩ := hex
    obtain ⟨c0, hc0⟩ := summandEigen hAF hL D P X hAg h41 h7 hTie i hμ j hj Q0 Pp hG hS d hd
    refine ⟨c0, fun Q hQ f' hf' => ?_⟩
    obtain ⟨cQ, hcQ⟩ := summandEigen hAF hL D P X hAg h41 h7 hTie i hμ j hj Q Pp hG hS d hd
    by_cases hf'0 : f' = 0
    · subst hf'0; exact eig_zero X hμ j Pp d c0
    · have := eigenAgree hAF hL D P X hAg h41 h7 hTie i hμ j hj x Q0 Q hQ0 hQ Pp hG hS hPS hPQ d hd f0 f' hf0 hf'
        hf00 hf'0 c0 cQ (hc0 f0 hf0) (hcQ f' hf')
      rw [this]; exact hcQ f' hf'
  · refine ⟨0, fun Q hQ f' hf' => ?_⟩
    have hf'0 : f' = 0 := by
      by_contra hne; exact hex ⟨Q, f', hQ, hf', hne⟩
    subst hf'0; exact eig_zero X hμ j Pp d 0
end GlobalTheory.EigSplit
