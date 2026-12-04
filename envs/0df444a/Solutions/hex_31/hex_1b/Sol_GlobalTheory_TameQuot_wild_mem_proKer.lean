-- Prove2me | solution 1 for GlobalTheory.TameQuot.wild_mem_proKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:28:34.017778+00:00
-- url     : https://prove2.me/submissions/b48487ff-1c77-4c22-acd1-4fc610552a89

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_c5.hex_6f.Thm_GlobalTheory_TameQuot_exists_openNormal_le
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_TameQuot_exists_coprime_pow_of_wild
import Theorems.hex_c1.hex_c6.Thm_GlobalTheory_TameQuot_mem_proKer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
namespace GlobalTheory.TameQuot
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (hA : IsPlaceOver A v) (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal) {σ : Ine (F := F) A} (hσ : σ.1 ∈ Wild F A) :
    σ ∈ proKer l (Ine (F := F) A) := by
  have : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  rw [mem_proKer]
  rintro U hn ho ⟨n, hU⟩
  obtain ⟨H, hH, hHo, hHU⟩ := exists_openNormal_le ho
  obtain ⟨m, hm, h⟩ := exists_coprime_pow_of_wild hA hl hH hHo hσ
  have h1 : (QuotientGroup.mk σ : _ ⧸ U) ^ m = 1 := (QuotientGroup.eq_one_iff _).2 (hHU (σ ^ m) h)
  have h2 : (QuotientGroup.mk σ : _ ⧸ U) ^ l ^ n = 1 :=
    (QuotientGroup.eq_one_iff _).2 (hU ▸ U.pow_index_mem σ)
  exact (QuotientGroup.eq_one_iff _).1 ((pow_eq_one_iff_of_coprime (hm.pow_right n)).1 ⟨h1, h2⟩)
end GlobalTheory.TameQuot
