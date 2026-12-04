-- Prove2me | solution 1 for GlobalTheory.TwistedTransportProof.twistedTransport_of_latClaims
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:50:46.433486+00:00
-- url     : https://prove2.me/submissions/bfdff4a6-3e88-42c9-a1ac-9a5cd0e19b36

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_a8.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransportPrinc
import Definitions.hex_cb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatioConjOfToricRatioConjugates
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomothetyLatSum
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassInvOfUnitTrivial
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValCoordOfMemHatOUnits
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_49.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTransportOfLatClaims
import Theorems.hex_93.hex_0f.Thm_GlobalTheory_TwistedTransportProof_alg_part
import Theorems.hex_5d.hex_de.Thm_GlobalTheory_TwistedTransportProof_conj_part
import Theorems.hex_05.hex_4f.Thm_GlobalTheory_CMVal_latDisc_ne_zero
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_LatVal_Model_exists_isLatOf
import Theorems.hex_93.hex_35.Thm_GlobalTheory_Published_isTotallyComplex_of_sq_eq_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
open GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols (IsTwistedSum IsSymbol conjChar classOf)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt IsConjChar upIdele IsLatOf)
open GlobalTheory.ToricTransport (coordIn IsDatum TwistedTransport)
open GlobalTheory GlobalTheory.TwistedTransportProof
namespace GlobalTheory.TwistedTransportProof
theorem _root_.solution (hP : PeriodEx) (hA : LatAlg) (hC : LatConj) : TwistedTransport := by
  intro K _ _ d δ ι h2 hd hδ
  haveI : IsTotallyComplex K := GlobalTheory.Published.isTotallyComplex_of_sq_eq_neg hd hδ
  obtain ⟨Λ₀, hΛ₀⟩ := GlobalTheory.LatVal.Model.exists_isLatOf d δ ι h2 hd hδ
  obtain ⟨Ω₀, hΩ₀⟩ := IsAlgClosed.exists_pow_nat_eq (latDisc Λ₀) (by norm_num : 0 < 12)
  have hΩ₀0 : Ω₀ ≠ 0 := by
    rintro rfl
    exact latDisc_ne_zero Λ₀ (by rw [← hΩ₀]; norm_num)
  refine ⟨Ω₀, hΩ₀0, fun E _ _ _ _ I _ φ s κ 𝔣 Q χ hD ψ T hT =>
    alg_part h2 hd hδ hΛ₀ hΩ₀ hA E I φ s κ 𝔣 Q χ hD ψ T hT, ?_⟩
  intro Ω _ _ _ j art hj hart g σ t hσ hsym
  obtain ⟨Λ₁, Ω₁, hTT⟩ := hP K ι h2 Λ₀ Ω₀ hΛ₀ hΩ₀0 Ω j art hj hart g σ t hσ hsym
  exact ⟨Ω₁, hTT.2.1, fun E _ _ _ _ I _ φ s κ 𝔣 Q χ hD κ' χ' hw hcc ψ T T' hT hT' =>
    conj_part h2 hd hδ hΩ₀ hTT hC E I φ s κ 𝔣 Q χ hD κ' χ' hw hcc ψ T T' hT hT'⟩
end GlobalTheory.TwistedTransportProof
