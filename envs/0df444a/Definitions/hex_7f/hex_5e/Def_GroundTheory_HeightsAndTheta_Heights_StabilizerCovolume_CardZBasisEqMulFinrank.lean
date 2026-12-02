-- Prove2me | Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T11:57:56.452783+00:00
-- url     : https://prove2.me/theorems/7f5e7474-54d8-53d5-acef-e3d22e4c049f
-- title:
--   Card ZBasis Eq Mul Finrank
-- statement:
--   Definitions and structural lemmas for Card ZBasis Eq Mul Finrank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CardZBasisEqMulFinrank.lean

import Mathlib
import Definitions.hex_bf.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Covolume
import Definitions.hex_f9.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GramLieEqConjTransposeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights.LowerBoundFree
  Module Matrix
open scoped Matrix ComplexConjugate Kronecker
section Tower
variable {Em : Type} [Field Em] [NumberField Em]
def towerZBasis {M : Type} [AddCommGroup M] [Module (𝓞 Em) M] {ρ : ℕ} {v : Fin ρ → M}
    (hv : LinearIndependent (𝓞 Em) v) :
    Basis (Fin ρ × (Em →+* ℂ)) ℤ (Submodule.span (𝓞 Em) (Set.range v)) :=
  ((RingOfIntegers.basis Em).smulTower' (Basis.span hv)).reindex
    (Equiv.prodCongr (Equiv.refl _) (equivReindex Em).symm)
end Tower
namespace FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
def gramLieAll (z : (Σ k, ι k) → ℂ) {ρ : ℕ} (v : Fin ρ → Fin D.N → Em) (σ : Em →+* ℂ) :
    Matrix (Fin ρ) (Fin ρ) ℂ :=
  Sum.elim (fun τ => D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v)
    (fun τ => (D.herm.gramLie (D.j_le.trans (Nat.sub_le _ _)) (D.per z τ) τ v).map (starRingEnd ℂ))
    (D.herm.embEquiv.symm σ)
end FullerData
end GroundTheory.Heights₂.Heights.NineStatements


