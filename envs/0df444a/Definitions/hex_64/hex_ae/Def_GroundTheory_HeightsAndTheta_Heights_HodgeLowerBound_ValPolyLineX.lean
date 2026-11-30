-- Prove2me | Definitions.hex_64.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ValPolyLineX
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ValPolyLineX
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T08:23:49.422195+00:00
-- url     : https://prove2.me/theorems/64ae8b9d-5bf5-40e3-867d-85554f56e68c
-- title:
--   Val Poly Line X
-- statement:
--   Definitions and structural lemmas for Val Poly Line X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ValPolyLineX.lean

import Mathlib
import Definitions.hex_38.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_VarMapInjective
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace FlagModelAlt
section Values
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def ValPoly (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) {σ : Type} (A : MvPolynomial σ Ω)
    (B : MvPolynomial σ ℂ) : Prop :=
  ∀ μ, IsValueAt y (A.coeff μ) z (B.coeff μ)
end Values
section GenPt
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
abbrev GV (D : ComponentData II Ψ K ι Ω E) : Type := (K ⊕ (Ψ × Fin (D.N - 1))) ⊕ (Ψ × Fin D.N × Fin D.N)
abbrev WedgeVals {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) (R : Type) : Type :=
  ∀ q : Ψ × Fin (D.N - 1), Fin (Pl.M q.1 q.2) → (Fin ((q.2 : ℕ) + 1) → Fin D.N) → R
def genPtR {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) {R : Type} [CommRing R]
    (x : (Σ k, ι k) → R) (V : WedgeVals Pl R) : (Σ k, Pl.ιY k) → MvPolynomial (GV D) R
  | ⟨Sum.inl k, t⟩ => X (Sum.inl (Sum.inl k)) * C (x ⟨k, t⟩)
  | ⟨Sum.inr q, m⟩ => X (Sum.inl (Sum.inr q)) *
      ∑ c : Fin ((q.2 : ℕ) + 1) → Fin D.N,
        (∏ a, X (Sum.inr (q.1, headIdx (step_le q.2) a, c a))) * C (V q m c)
def wedgeVals {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) (b : ∀ τ, Fin D.N → E τ) : WedgeVals Pl Ω :=
  fun q m c => Pl.gen q.1 q.2 m (exteriorPower.ιMulti Ω _ (b q.1 ∘ c))
def genPt {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D) (b : ∀ τ, Fin D.N → E τ) :
    (Σ k, Pl.ιY k) → MvPolynomial (GV D) Ω :=
  genPtR Pl D.y (wedgeVals Pl b)
end GenPt
section Inhabitant
open Line
end Inhabitant
end FlagModelAlt
end GroundTheory.Heights₂.Heights.LowerBoundFree


