-- Prove2me | Definitions.hex_ec.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlag
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlag
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:07:09.379559+00:00
-- url     : https://prove2.me/theorems/eca7f670-472d-447d-a03d-b84831568399
-- title:
--   Statements Hodge Flag
-- statement:
--   Definitions and structural lemmas for Statements Hodge Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFlag.lean

import Mathlib
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_GenericFibreKerTarget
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
section General
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
structure AdaptedBasis {D : ComponentData II Ψ K ι Ω E} (H : HodgeData D) where

  e : ∀ τ, Fin D.N → E τ
  e_indep : ∀ τ, LinearIndependent Ω (e τ)
  e_span : ∀ τ, Submodule.span Ω (Set.range (e τ)) = ⊤
  e_head : ∀ τ, Submodule.span Ω (Set.range (e τ ∘ headIdx D.j_le_N)) = H.F τ
def ComponentData.flagDim0 (D : ComponentData II Ψ K ι Ω E) : ℕ :=
  Fintype.card Ψ * (D.j * (D.j - 1) / 2 + (D.N - D.j) * (D.N - D.j - 1) / 2)
namespace PlueckerData
variable {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D)
def xV : (Σ k, ι k) → (Σ k, Pl.ιY k) := fun p => ⟨Sum.inl p.1, p.2⟩
def ofΩHom : Ω →+* Pl.ΩY :=
  (algebraMap (MvPolynomial (Ψ × Fin D.N × Fin D.N) Ω) Pl.ΩY).comp C
variable {H : HodgeData D} (B : AdaptedBasis H)
def gvar0 (τ : Ψ) (a b : Fin D.N) : Pl.ΩY :=
  if (a : ℕ) < D.j ∧ D.j ≤ (b : ℕ) then 0 else Pl.gvar τ a b
def pluecker0 (τ : Ψ) (i : Fin (D.N - 1)) (m : Fin (Pl.M τ i)) : Pl.ΩY :=
  ∑ c : Fin ((i : ℕ) + 1) → Fin D.N, (∏ a, Pl.gvar0 τ (headIdx (step_le i) a) (c a)) *
    Pl.ofΩ (Pl.gen τ i m (exteriorPower.ιMulti Ω _ (B.e τ ∘ c)))
def flagGenericPoint : (Σ k, Pl.ιY k) → Pl.ΩY
  | ⟨Sum.inl k, t⟩ => Pl.ofΩ (D.y ⟨k, t⟩)
  | ⟨Sum.inr q, m⟩ => Pl.pluecker0 B q.1 q.2 m
def flagPrime : Ideal (MRing Pl.ιY) := mCoordIdeal (Pl.flagGenericPoint B)
instance isPrime_flagPrime : (Pl.flagPrime B).IsPrime := RingHom.ker_isPrime (mConeMap (Pl.flagGenericPoint B))
end PlueckerData
end General
def HodgeFlagArith.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (Pl : PlueckerData D) (H : HodgeData D)
    (B : AdaptedBasis H),
    IsArithVar (Pl.flagPrime B) (D.n + 1 + D.flagDim0)
namespace Line
def lineAdapted (II : IntersectionSystem)
    (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2]) :
    AdaptedBasis (lineHodge II hII) where
  e _ := ⇑(Pi.basisFun Ω (Fin 2))
  e_indep _ := (Pi.basisFun Ω (Fin 2)).linearIndependent
  e_span _ := (Pi.basisFun Ω (Fin 2)).span_eq
  e_head _ := by
    show Submodule.span Ω (Set.range (⇑(Pi.basisFun Ω (Fin 2)) ∘
        headIdx (show 1 ≤ 2 by decide))) = lineF
    have : Set.range (⇑(Pi.basisFun Ω (Fin 2)) ∘ headIdx (show 1 ≤ 2 by decide)) = {Pi.single 0 1} := by
      ext v
      simp only [Set.mem_range, Function.comp_apply, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩
        rw [Fin.fin_one_eq_zero a]
        simp [headIdx]
      · rintro rfl
        exact ⟨0, by simp [headIdx]⟩
    rw [this]
    rfl
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


