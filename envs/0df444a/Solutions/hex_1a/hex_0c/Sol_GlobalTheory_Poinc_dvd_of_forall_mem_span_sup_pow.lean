-- Prove2me | solution 1 for GlobalTheory.Poinc.dvd_of_forall_mem_span_sup_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:31:16.756914+00:00
-- url     : https://prove2.me/submissions/83b8ff97-cc52-4c7e-bae2-f02638126b96

import Mathlib
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionIsDomainAndIsIntegrallyClosed
import Definitions.hex_76.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallCompleteDvrDominatingStatement
import Definitions.hex_9a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanSupPowOfForallCompleteDvrLocalTest
import Theorems.hex_14.hex_7b.Thm_Formalism_DV_GaussP_maximalIdeal_eq
import Theorems.hex_20.hex_0c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_maximalIdeal_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc
namespace GlobalTheory.Poinc
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {x y : V} (hx : x ≠ 0) (h : ∀ e, y ∈ Ideal.span {x} ⊔ maximalIdeal V ^ e) : x ∣ y := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hϖ
  have hs : Ideal.span {x} = maximalIdeal V ^ k := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr hk
  have := h k
  rw [← hs, sup_idem] at this
  exact Ideal.mem_span_singleton.mp this
end GlobalTheory.Poinc
