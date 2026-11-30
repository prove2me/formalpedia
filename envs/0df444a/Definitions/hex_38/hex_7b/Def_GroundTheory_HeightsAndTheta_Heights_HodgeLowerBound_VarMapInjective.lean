-- Prove2me | Definitions.hex_38.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_VarMapInjective
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_VarMapInjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:07:10.95941+00:00
-- url     : https://prove2.me/theorems/387b5601-3338-5f96-827b-b960e145f708
-- title:
--   Var Map Injective
-- statement:
--   Definitions and structural lemmas for Var Map Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/VarMapInjective.lean

import Mathlib
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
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
section Defs
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
def stepTw {N : ℕ} (i : Fin (N - 1)) : Fin N := Fin.castLE (Nat.sub_le N 1) i
structure Match {D : ComponentDataHodge II Ψ K ι Ω E} (Pl : PlueckerData D.toComponentData)
    (P : IndefiniteRowSideFullHecke.LowerBoundFree.PlueckerData D) : Prop where
  twist : ∀ τ i, Pl.bdeg τ i = P.b
  M_eq : ∀ τ i, Pl.M τ i = P.M τ (stepTw i)
  gen_eq : ∀ τ (i : Fin (D.N - 1)) m (v : Fin ((i : ℕ) + 1) → E τ),
    Pl.gen τ i m (exteriorPower.ιMulti Ω _ v) = P.gen τ (stepTw i) (Fin.cast (M_eq τ i) m) v
variable {D : ComponentDataHodge II Ψ K ι Ω E} {Pl : PlueckerData D.toComponentData}
  {P : IndefiniteRowSideFullHecke.LowerBoundFree.PlueckerData D}
def varMap (h : Match Pl P) : (Σ k, Pl.ιY k) → (Σ k, IndefiniteRowSideFullHecke.LowerBoundFree.ιY P k)
  | ⟨Sum.inl k, t⟩ => ⟨Sum.inl k, (t : ι k)⟩
  | ⟨Sum.inr q, m⟩ => ⟨Sum.inr (q.1, stepTw q.2), Fin.cast (h.M_eq q.1 q.2) m⟩
def forget (h : Match Pl P) : MRing Pl.ιY →ₐ[ℤ] MRing (IndefiniteRowSideFullHecke.LowerBoundFree.ιY P) :=
  rename (varMap h)
end Defs
section Inhabitant
open Line IndefiniteRowSideFullHecke.LowerBoundFree.LineFlag
abbrev linePlData : PlueckerData lineDataHodgeZero.toComponentData := linePl zeroSystem fun _ _ => le_rfl
end Inhabitant
end FlagModelAlt
def FlagModelAlt.Statement : Prop :=
  ∀ {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentDataHodge II Ψ K ι Ω E) (Pl : PlueckerData D.toComponentData)
    (P : IndefiniteRowSideFullHecke.LowerBoundFree.PlueckerData D) (h : FlagModelAlt.Match Pl P),
    Pl.PY = (IndefiniteRowSideFullHecke.LowerBoundFree.PY P).comap (FlagModelAlt.forget h)
end GroundTheory.Heights₂.Heights.LowerBoundFree


