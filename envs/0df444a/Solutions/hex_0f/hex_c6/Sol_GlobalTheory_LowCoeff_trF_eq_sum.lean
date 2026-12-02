-- Prove2me | solution 1 for GlobalTheory.LowCoeff.trF_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:12:25.465216+00:00
-- url     : https://prove2.me/submissions/af4bb441-ce70-4da0-b68d-2974a8693ebc

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_b9.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridgeAlt
import Definitions.hex_23.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsTie
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspKilledCoefficientEqZero
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspsIffKilledCoeffVanish
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Definitions.hex_c7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemFormsLowCoeffsVanishIffFourierJacobi
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_e1.hex_9f.Thm_Formalism_L2_Geo_emb_mul_cc_comp
import Theorems.hex_af.hex_c1.Thm_Formalism_L2_Geo_exists_tauEmb_iff
import Theorems.hex_7c.hex_da.Thm_Formalism_L2_Geo_mem_Psi_iff_mul_cc_notMem
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.LowCoeff
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM GlobalTheory.ArcCM
namespace GlobalTheory.LowCoeff
theorem _root_.solution (D : D7) {r : ℕ} (X : Data D.host.E r) (hX : ∀ t, DV.tauEmb D t ∈ X.Ψ) (z : D.host.E) :
    WeightFamilies.trF D z = ∑ τ : X.Ψ, (τ.1 z).re := by
  refine Fintype.sum_bijective (fun t => (⟨DV.tauEmb D t, hX t⟩ : X.Ψ)) ⟨fun s t hst => ?_, fun τ => ?_⟩ _ _
    fun _ => rfl
  · have h1 : DV.tauEmb D s = DV.tauEmb D t := congrArg Subtype.val hst
    exact D.eTau.injective (Subtype.ext ((factEmb D.R D.host).1.1 h1))
  · obtain ⟨g, hg⟩ := (factEmb D.R D.host).1.2 τ.1
    by_cases hP : g ∈ D.R.Psi
    · obtain ⟨t, ht⟩ := (Formalism.L2.Geo.exists_tauEmb_iff D g).2 hP
      exact ⟨t, Subtype.ext (by rw [← hg, ht])⟩
    · rw [Formalism.L2.Geo.mem_Psi_iff_mul_cc_notMem, not_not] at hP
      obtain ⟨t, ht⟩ := (Formalism.L2.Geo.exists_tauEmb_iff D _).2 hP
      refine absurd ?_ ((X.cmType τ.1).1 τ.2)
      have : ComplexEmbedding.conjugate τ.1 = DV.tauEmb D t := by
        rw [← ht, Formalism.L2.Geo.emb_mul_cc_comp, hg]
        ext z
        exact (WeightFamilies.emb_conj D τ.1 z).symm
      rw [this]
      exact hX t
end GlobalTheory.LowCoeff
