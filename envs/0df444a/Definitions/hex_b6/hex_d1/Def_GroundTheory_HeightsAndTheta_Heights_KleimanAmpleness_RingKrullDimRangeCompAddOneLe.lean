-- Prove2me | Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:02.068161+00:00
-- url     : https://prove2.me/theorems/b6d10b5e-b544-506f-b4f2-c58d4671aad7
-- title:
--   Ring Krull Dim Range Comp Add One Le
-- statement:
--   Definitions and structural lemmas for Ring Krull Dim Range Comp Add One Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimRangeCompAddOneLe.lean

import Mathlib
import Definitions.hex_a3.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTail
import Definitions.hex_3a.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDegZeroLocalRing
import Theorems.hex_80.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ringKrullDim_eq_of_relDim_2d6e7bcb477f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim ringKrullDim_eq_of_relDim)
noncomputable section
section RangeDim
variable {F A T T' : Type*} [CommRing F] [CommRing A] [CommRing T] [CommRing T'] [Algebra F A] [Algebra F T]
  [Algebra F T']
def rangeCompMap (φ : A →ₐ[F] T) (ψ : T →ₐ[F] T') : φ.range →ₐ[F] (ψ.comp φ).range :=
  (ψ.comp φ.range.val).codRestrict _ (by rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩)
end RangeDim
section Chart
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k)
def partDehom (s : Finset K) : MvPolynomial (Σ k, ι k) F →ₐ[F] MvPolynomial K Ω :=
  aeval fun p => if p.1 ∈ s then C (y p / y ⟨p.1, c p.1⟩) else C (y p) * X p.1
def subst1 (k : K) : MvPolynomial K Ω →ₐ[F] MvPolynomial K Ω :=
  (aeval fun j => if j = k then C (y ⟨k, c k⟩)⁻¹ else X j : MvPolynomial K Ω →ₐ[Ω] MvPolynomial K Ω).restrictScalars F
end Chart
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


