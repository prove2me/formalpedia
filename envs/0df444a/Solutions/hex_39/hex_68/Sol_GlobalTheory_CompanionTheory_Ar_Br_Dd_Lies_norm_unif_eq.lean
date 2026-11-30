-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.Lies.norm_unif_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:31:17.365988+00:00
-- url     : https://prove2.me/submissions/219f7a20-b1a7-4e08-832a-4b06a7ed216a

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
import Theorems.hex_c1.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_Lies_norm_le_of_val_le
import Theorems.hex_f9.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_ne_zero_of_unif
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
namespace GlobalTheory.CompanionTheory.Ar.Br.Dd
namespace Lies
theorem _root_.solution {κ : K →+* ℂ_[p]} {la : HeightOneSpectrum (𝓞 K)} (h : Lies κ la) {π π' : K}
    (hπ : la.valuation K π = WithZero.exp (-1 : ℤ)) (hπ' : la.valuation K π' = WithZero.exp (-1 : ℤ)) :
    ‖κ π‖ = ‖κ π'‖ :=
  le_antisymm (h.norm_le_of_val_le (ne_zero_of_unif hπ') (hπ.trans hπ'.symm).le)
    (h.norm_le_of_val_le (ne_zero_of_unif hπ) (hπ'.trans hπ.symm).le)
end Lies
end GlobalTheory.CompanionTheory.Ar.Br.Dd
