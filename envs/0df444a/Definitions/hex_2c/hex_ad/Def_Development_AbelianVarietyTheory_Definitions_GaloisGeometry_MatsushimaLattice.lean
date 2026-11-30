-- Prove2me | Definitions.hex_2c.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatsushimaLattice
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatsushimaLattice
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:24:39.300575+00:00
-- url     : https://prove2.me/theorems/2caddbee-d5e7-5542-944b-9ede4628d619
-- title:
--   Matsushima Lattice
-- statement:
--   Definitions and structural lemmas for Matsushima Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/MatsushimaLattice.lean

import Definitions.hex_24.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SmoothCartan
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BorelCoh GroundTheory.Automorphic MeasureTheory
open scoped Matrix ComplexOrder
namespace GlobalTheory.Mt
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
namespace CartanData
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (D : CartanData G 𝔤)
def IsAdm {d : ℕ} (ξ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j, D.lie.IsSmoothFun (F := ℂ) fun g => ξ g i j) ∧
  ∃ Q : Matrix (Fin d) (Fin d) ℂ, Q.PosDef ∧ (∀ X ∈ D.p, Q * D.dξ ξ X = (D.dξ ξ X)ᴴ * Q) ∧
    ∀ X ∈ D.k, Q * D.dξ ξ X = -((D.dξ ξ X)ᴴ * Q)
def IsCCR {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep G H) : Prop :=
  ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure],
    ∀ f : CompactlySupportedContinuousMap G ℂ, IsCompactOperator (π.integrated μ (UnitaryRep.ccToL1 μ f))
def repξ (Γ : Subgroup G) {d : ℕ} (ξ : G →* Matrix (Fin d) (Fin d) ℂ) : Representation ℂ Γ (Fin d → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin d → ℂ)).toRingEquiv.toMonoidHom.comp
    (ξ.comp Γ.subtype)
def MatsushimaAbs : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep G H)
    (d : ℕ) (ξ : G →* Matrix (Fin d) (Fin d) ℂ), IsCCR π → D.IsAdm ξ →
  ∀ (s : Set (Submodule ℂ H)) (hc : ∀ V : s, CompleteSpace (V : Submodule ℂ H)) (hinv : ∀ V : s, π.IsInvariant V),
    IsHilbertSum ℂ (fun V : s => (V : Submodule ℂ H)) (fun V => (V : Submodule ℂ H).subtypeₗᵢ) →
    (∀ V : s, letI := hc V; (π.restrict V (hinv V)).IsIrreducible) →
    ∀ q, FiniteDimensional ℂ (D.HGK π ξ q) ∧
      {V : s | letI := hc V; Nontrivial (D.HGK (π.restrict V (hinv V)) ξ q)}.Finite ∧
      Module.finrank ℂ (D.HGK π ξ q) = ∑ᶠ V : s, letI := hc V; Module.finrank ℂ (D.HGK (π.restrict V (hinv V)) ξ q)
def MatsushimaLattice : Prop :=
  ∀ (Γ : Subgroup G) [DiscreteTopology Γ] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant], CompactSpace (GlobalTheory.AutomorphicL2Unitary.Quot Γ) →
  ∀ (π : UnitaryRep G (GlobalTheory.AutomorphicL2Unitary.L2 Γ μ)), (∀ g, (π.toHom g : GlobalTheory.AutomorphicL2Unitary.L2 Γ μ →L[ℂ] GlobalTheory.AutomorphicL2Unitary.L2 Γ μ) = GlobalTheory.AutomorphicL2Unitary.R Γ μ g) →
  ∀ (d : ℕ) (ξ : G →* Matrix (Fin d) (Fin d) ℂ), D.IsAdm ξ →
  ∀ q, Nonempty (groupCohomology (Rep.of (repξ Γ ξ)) q ≃ₗ[ℂ] D.HGK π ξ q)
end CartanData
end GlobalTheory.Mt


