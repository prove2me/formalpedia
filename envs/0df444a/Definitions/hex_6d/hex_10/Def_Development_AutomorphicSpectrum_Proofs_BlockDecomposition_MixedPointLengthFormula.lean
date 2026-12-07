-- Prove2me | Definitions.hex_6d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPointLengthFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPointLengthFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:54:44.271346+00:00
-- url     : https://prove2.me/theorems/6d1002d7-a85c-51d2-8fa4-d8be26c14937
-- title:
--   Mixed Point Length Formula
-- statement:
--   Definitions and structural lemmas for Mixed Point Length Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPointLengthFormula.lean

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_f6.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueFieldMapPtCoordSndM
import Definitions.hex_62.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiprojectivePrimeEqPointIdeal
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog geoNum charOf mCoordIdeal mConeMap)
open GlobalTheory.CompanionTheory.MPDict
namespace GlobalTheory.CompanionTheory.MixZ.PtLenProof
section Top
end Top
section Homog
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
abbrev chartI (c : ∀ k, ι k) : Ideal (MRing ι) := Ideal.span (Set.range fun k => (X ⟨k, c k⟩ : MRing ι) - 1)
end Homog
section Chart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
abbrev ratioCoord (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) : (Σ k, ι k) → Ω := fun p => (y ⟨p.1, c p.1⟩)⁻¹ * y p
abbrev chartMap (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) : MRing ι →ₐ[ℤ] Ω := aeval (ratioCoord y c)
end Chart
end GlobalTheory.CompanionTheory.MixZ.PtLenProof


