-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.exists_isHeckeL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:23.446604+00:00
-- url     : https://prove2.me/submissions/53bcff66-cda8-4b48-9ff0-ab62f183f2c5

import Mathlib
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Theorems.hex_ec.hex_33.Thm_GlobalTheory_CMVal_ExpAt_not_unrAt
import Theorems.hex_8c.hex_7a.Thm_GlobalTheory_HeckeOne_entire_of_not_normPow
import Theorems.hex_e5.hex_71.Thm_GlobalTheory_HeckeOne_isNormPow_iff
import Theorems.hex_4e.hex_76.Thm_GlobalTheory_HeckeOne_unrAt_normChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.ToricDistribution
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} {i : X.Tw} {Q : Finset (HeightOneSpectrum (𝓞 D.host.E))}
  {art : Ideles D.host.E →* Gab D.host.E N.Om} {r : X.RCG i Q →* ℂˣ} {ξ : HChar D.host.E}
namespace GlobalTheory.ToricDistribution
theorem _root_.solution {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {φ : I → E →+* ℂ} {s : ℕ} {κ : I → ℕ}
    {𝔣 : Ideal (OF E)} {T : Finset (HeightOneSpectrum (OF E))} {χ : HChar E} (hb : IsBaseCond 𝔣) (hT : IsFinSetSplitPlacesCoprimeConductor 𝔣 T)
    (hχ : IsValChar φ s κ 𝔣 T χ) : ∃ Λ, IsHeckeL χ Λ := by
  refine GlobalTheory.HeckeOne.entire_of_not_normPow hχ.1 fun ⟨t, ht⟩ => ?_
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hb.2.1
  let v : HeightOneSpectrum (OF E) := ⟨M, hM.isPrime, fun h => hb.1 (le_bot_iff.1 (h ▸ hle))⟩
  have hv : v.asIdeal ∣ 𝔣 := Ideal.dvd_iff_le.2 hle
  obtain ⟨P, -, -, hP, -⟩ := (hb.2.2 v hv).1
  refine ((hχ.2.2.2 v P hP).2 fun hm => (hT v hm).2 hv).not_unrAt (multiplicity_ne_zero.2 hv) ?_
  rw [(GlobalTheory.HeckeOne.isNormPow_iff _ _).1 ht]
  exact GlobalTheory.HeckeOne.unrAt_normChar t P
end GlobalTheory.ToricDistribution
