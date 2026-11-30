-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeChar0.htW_eq_eigLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:17:11.014843+00:00
-- url     : https://prove2.me/submissions/67cf9d30-da01-4919-a8da-615178613e15

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_04.hex_dc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RegularUnitPoints
import Definitions.hex_5e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimes
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeChar0
attribute [local instance] Over.cartesianMonoidalCategory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
variable (M : LieModel G ξ E) {L : LB G.left} {n : ℕ} {O : Type} [CommRing O] (ρ : O →+* Module.End Ω E)
  (σ : O →+* Ω) {q : Cpt ξ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeChar0
theorem _root_.solution (hd : M.htDual L n ρ σ q = M.eigLat ρ σ q) (hσ : ∀ d, σ d ∈ regAt ξ q) (𝔡 : Ideal O)
    (N : ℕ) (hN : (N : O) ∈ 𝔡) (hu : unitAt ξ q (N : Ω)) : M.htW L n ρ σ 𝔡 q = M.eigLat ρ σ q := by
  refine le_antisymm (Submodule.span_le.2 fun e he => ?_) fun e he => Submodule.subset_span ⟨he.2, fun d _ => ?_⟩
  · have h1 := he.2 _ hN
    rw [hd, map_natCast] at h1
    have h2 : (N : Ω)⁻¹ • (N : Ω) • e ∈ M.lat q := (M.lat q).smul_mem (⟨_, hu.2.2⟩ : regAt ξ q) h1.1
    rw [smul_smul, inv_mul_cancel₀ hu.1, one_smul] at h2
    exact ⟨h2, he.1⟩
  · rw [hd]
    exact (M.eigLat ρ σ q).smul_mem (⟨_, hσ d⟩ : regAt ξ q) he
end GlobalTheory.CompanionTheory.Ar.HodgeChar0
