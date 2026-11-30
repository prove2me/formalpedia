-- Prove2me | Definitions.hex_d1.hex_e9.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedAFStatement
-- name    : Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedAFStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:10:19.877699+00:00
-- url     : https://prove2.me/theorems/d1e954c3-9019-5616-956c-d4867e94ead9
-- title:
--   Polarised AFStatement
-- statement:
--   Definitions and structural lemmas for Polarised AFStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/AlgebraStatements/PolarisedAFStatement.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.GR
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
open scoped Matrix
def PolarisedAFStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] [Algebra ℤ_[p] R]
    (O : Type) [CommRing O] [Algebra ℤ_[p] O] (σ : O ≃ₐ[ℤ_[p]] O) (cp : R),
    HodgeTateSetting p v R O σ cp → ∀ H : HodgeTateDatum p g v R O σ cp,
    let φ := algebraMap R C
    let AF := afLat p H.AA.carrier
    let H' : Set (Ix g → C) := {x | ∀ l ∈ AF, v (∑ i, φ (l i) * x i) ≤ 1}
    let hb : Matrix (Ix g) (Fin g) C := (((H.E.map (algebraMap ℤ_[p] R))ᵀ)⁻¹ * H.Htᵀ).map φ
    AF = Submodule.span R (Set.range fun k => Matrix.fromRows H.Ht H.Bt k) ∧
    (∀ l : Ix g → R, cp • l ∈ AF) ∧
    HasLen v R ((Ix g → R) ⧸ AF) (v (φ cp) ^ g) ∧
    HasLen v R (AFQuot p H.AA.carrier) (v (φ cp) ^ g) ∧
    (∀ x, x ∈ H' ↔ (∀ k, v ((H.Ht.map φ *ᵥ x) k) ≤ 1) ∧ ∀ k, v ((H.Bt.map φ *ᵥ x) k) ≤ 1) ∧
    (∀ x, (x ∈ H' ∧ H.Ht.map φ *ᵥ x = 0) ↔
      ∃ w : Fin g → C, (∀ k, v (w k) ≤ 1) ∧ x = (φ cp)⁻¹ • (hb *ᵥ w)) ∧
    (∀ w : Fin g → C, (∀ k, v (w k) ≤ 1) → ∃ x ∈ H', H.Ht.map φ *ᵥ x = w) ∧
    GenAF p H.AA.carrier ⊥ ∧ IsTight v p H.AA.carrier
end GlobalTheory.CompanionTheory.Ar.GR


