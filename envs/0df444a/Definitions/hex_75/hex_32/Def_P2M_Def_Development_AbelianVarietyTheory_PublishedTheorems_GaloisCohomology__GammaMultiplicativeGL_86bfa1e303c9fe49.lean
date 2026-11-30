-- Prove2me | Definitions.hex_75.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GammaMultiplicativeGL_86bfa1e303c9fe49
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GammaMultiplicativeGL_86bfa1e303c9fe49
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:00:15.837936+00:00
-- url     : https://prove2.me/theorems/753283eb-8d88-5bf4-9526-12cacfd209e4
-- title:
--   Gamma Multiplicative GL
-- statement:
--   Definitions and structural lemmas for Gamma Multiplicative GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/GammaMultiplicativeGL.lean

import Mathlib
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsSelfDualFor
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.Published
open GlobalTheory.LocLanglands
def GammaMultiplicativeGL : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 →
    ∀ (n m t : ℕ) (π : IrrRep (GL (Fin n) k)) (τ : IrrRep (GL (Fin m) k)) (ρ : Fin t → IrrGL k) (z : Fin t → ℝ)
      (hd : ∑ i, ((ρ i).nu (z i)).1 = m) (e : Fin t → ℂ), 0 < m → m < n →
      IsCuspidal π.ρ → GlobalTheory.Whittaker.IsGeneric ψ π.ρ → GlobalTheory.Whittaker.IsGeneric ψ⁻¹ τ.ρ →
      (∀ i, (ρ i).IsCusp ∧ IsUnitarisable (ρ i).rep) → Antitone z →
      IsSubquotient τ.ρ (prodIrr (fun i => (ρ i).nu (z i)) hd) →
      (∀ i, HasPairGamma ψ π.ρ ((ρ i).nu (z i)).rep (e i)) → HasPairGamma ψ π.ρ τ.ρ (∏ i, e i)
end GlobalTheory.Published
end


