-- Prove2me | solution 1 for GlobalTheory.GalChar.exists_isGal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:24.578949+00:00
-- url     : https://prove2.me/submissions/f2358c16-cef1-4ce6-8b83-b4bf6a078084

import Mathlib
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_2a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCmType
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorSqEqOfSqMemZpowers
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Theorems.hex_d9.hex_7a.Thm_GlobalTheory_GalChar_toQ_injective
import Theorems.hex_c9.hex_d9.Thm_GlobalTheory_GalChar_norm_le_one_of_compact
import Theorems.hex_97.hex_87.Thm_GlobalTheory_GalChar_away_ae
import Theorems.hex_a8.hex_5f.Thm_GlobalTheory_GalChar_eq_of_frob
import Theorems.hex_e2.hex_78.Thm_GlobalTheory_GalChar_isEmbedding_toQ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0a.hex_12.Thm_GlobalTheory_CoefEmbed_embedding_closed_integral
import Theorems.hex_dd.hex_a9.Thm_GlobalTheory_HeckeGal_IsGlobalArtin_exists_isLAdicOf
import Theorems.hex_a8.hex_2c.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
  {O : Type} [CommRing O] [IsDomain O]
variable [TopologicalSpace O] {art : Ideles E →* Gab E Ω} {κ : FractionRing O →+* Qbar l} {ι : Qbar l ≃+* ℂ}
  {χ : HChar E} {n : (E →+* ℂ) → ℤ} {r : G E Ω →* Oˣ} {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
variable [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsTopologicalRing O]
  (hO : IsAdic (IsLocalRing.maximalIdeal O))
  (hκ : ∀ z : ℤ_[l], κ (algebraMap O (FractionRing O) (algebraMap ℤ_[l] O z)) = algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l]))
include hO hκ
namespace GlobalTheory.GalChar
theorem _root_.solution [IsAlgClosure E Ω] (ha : IsGlobalArtin art) (hn : IsAlgPos χ n) {K : Type} [Field K] {ε : K →+* ℂ}
    {f : K →+* FractionRing O} (hf : ∀ x, ι (κ (f x)) = ε x) (hχ : AlmostIn ε χ) : ∃ r : G E Ω →* Oˣ, IsGal art κ ι χ n r := by
  obtain ⟨r, hr, hL⟩ := ha.exists_isLAdicOf ι hn
  obtain ⟨hemb, hcl, hint, -⟩ := GlobalTheory.CoefEmbed.embedding_closed_integral l O hO κ hκ
  let K0 : Subgroup (Qbar l)ˣ := (Units.map κ.toMonoidHom).range
  have hK0 : ∀ u : (Qbar l)ˣ, u ∈ K0 ↔ (u : Qbar l) ∈ Set.range κ := fun u =>
    ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Units.val hy⟩, fun ⟨y, hy⟩ =>
      ⟨Units.mk0 y (by rintro rfl; exact u.ne_zero (by rw [← hy, map_zero])), Units.ext hy⟩⟩
  haveI : IsClosed (K0 : Set (Qbar l)ˣ) := by
    have : (K0 : Set (Qbar l)ˣ) = Units.val ⁻¹' Set.range κ := Set.ext hK0
    rw [this]
    exact hcl.preimage Units.continuous_val
  have h1 : (QuotientGroup.mk' K0).comp r = 1 := by
    refine eq_of_frob ha (QuotientGroup.continuous_mk.comp hr) continuous_const ?_
    filter_upwards [hχ, unr_ae χ, away_ae (E := E) l (Fact.out : l.Prime).ne_zero] with v ⟨y, hy⟩ hu hv A hA σ hσ
    refine (QuotientGroup.eq_one_iff _).2 ((hK0 _).2 ⟨(f y)⁻¹, ?_⟩)
    rw [hL.frob_unr ha (Or.inl hv) hu hA hσ, map_inv₀, ← hy, ← hf, ι.symm_apply_apply]
  haveI : IsGalois E Ω := IsAlgClosure.isGalois E Ω
  have h2 : ∀ g, ∃ y : O, toQ κ y = (r g : (Qbar l)ˣ) := fun g => by
    obtain ⟨x, hx⟩ := (hK0 _).1 ((QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun h1 g))
    obtain ⟨y, rfl⟩ := hint x (hx ▸ norm_le_one_of_compact r hr g)
    exact ⟨y, hx⟩
  choose s hs using h2
  let s' : G E Ω →* O :=
    { toFun := s
      map_one' := toQ_injective κ (by rw [hs, map_one, map_one, Units.val_one])
      map_mul' := fun a b => toQ_injective κ (by rw [map_mul, hs, hs, hs, map_mul, Units.val_mul]) }
  have e : inQ κ s'.toHomUnits = r := MonoidHom.ext fun g => Units.ext (hs g)
  refine ⟨s'.toHomUnits, hn, ?_, e ▸ hL⟩
  rw [(isEmbedding_toQ hO hκ).continuous_iff]
  exact (Units.continuous_val.comp hr).congr fun g => (hs g).symm
end GlobalTheory.GalChar
