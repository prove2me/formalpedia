-- Prove2me | Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
-- name    : Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:26:15.879884+00:00
-- url     : https://prove2.me/theorems/3e28f93d-0f3e-5bf2-986d-36ebd9e0a2cf
-- title:
--   Ref Linked
-- statement:
--   Definitions and structural lemmas for Ref Linked, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/DivisibilityTowers/RefLinked.lean

import Mathlib
import Definitions.hex_a1.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HasBaseDegreeSetting
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology
namespace GlobalTheory.CompanionTheory.Ar.Top
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
structure RealTie (M : RootModel Ψ N) (S : PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))) (n : ℕ) where

  Re : PB.Realis S M.P
  δ_eq : M.δ = n * Re.deg
  fund_deg : ∀ τ i, (Re.ref (some (τ, i))).a = -∑ k ∈ Finset.Iic i, M.xdeg (τ, k)
  fund_reg : ∀ τ i t, 0 < t → t ≤ S.t₀ → ∀ z ∈ mcPts M.P,
    Real.log ((Re.line (some (τ, i)) t).h z) = -∑ k ∈ Finset.Iic i, Real.log ((M.x t (τ, k)).h z)
  ref_none : (Re.ref none).a = M.A.a ∧ ∀ z ∈ mcPts M.P, (Re.ref none).h z = M.A.h z
  phT_none : ∀ t x, S.phT none t x = 0
structure RealTower (T : RootTower Ψ N) where

  Sys : T.Comp → PB.AnSys (dimFl Ψ N) (Option (Ψ × Fin N))

  n : T.Comp → ℕ

  tie : ∀ B c, RealTie (T.M B c) (Sys c) (n c)
  kA_eq : ∀ B B' c, (T.M B c).kA = (T.M B' c).kA
namespace RealTower
variable {T : RootTower Ψ N} (R : RealTower T)
def Smooth : Prop :=
  ∀ B c, (R.tie B c).Re.J = ⊤ ∧ ∃ _ : Algebra ℚ (T.M B c).Ω, SmoothGenericFibreM (T.M B c).y
def Flat : Prop :=
  ∀ c τ (i : Fin N), (i : ℕ) + 1 = N → ∀ t, IsPsh (R.Sys c).A (((R.Sys c).potT (some (τ, i)) t).rsmul (-1)) ∧
    IsPsh (R.Sys c).A ((R.Sys c).potT (some (τ, i)) t)
def Pos : Prop := ∀ c, IsPosPot (R.Sys c).A ((R.Sys c).th none)
def Unif : Prop := ∀ c, PB.IsUniformised (R.Sys c).A (R.Sys c).open' T.j fun p => (R.Sys c).potH (some p)
def Squares (II : IntersectionSystem) : Prop :=
  ∀ B c, ∃ (d : ℕ) (S : PB.AnSys (d + 1) (Ψ × Fin N)) (K : Type) (_ : Fintype K) (ι : K → Type)
    (_ : ∀ k, Fintype (ι k)) (P : Ideal (MRing ι)) (Re : PB.Realis S P), Nonempty (PB.FlagSys Re T.j) ∧
      PB.toWt (Re.PB II) = (R.tie B c).Re.PBwt II ∧ S.degPoly = ((R.Sys c).comap some).degPoly
def RefLinked (II : IntersectionSystem) : Prop :=
  ∃ (C : ℝ) (thH : ∀ c, LocPot (R.Sys c).X) (Pfix : T.Comp → RPA Ψ N), (∀ c, IsPotential (R.Sys c).A (thH c)) ∧
    ∀ B : ℕ, 2 ≤ B → ∀ c, ∃ (K : Type) (_ : Fintype K) (ι : K → Type) (_ : ∀ k, Fintype (ι k)) (P : Ideal (MRing ι))
      (Re Re' : PB.Realis (R.Sys c) P) (S : Finset ℕ) (α : ℕ → ℝ) (H : HermLine ι),
      Re.PBs II = (R.tie B c).Re.PBs II ∧ Re'.PBs II = Pfix c ∧ Re'.deg = Re.deg ∧ (∀ p ∈ S, p.Prime ∧ 0 ≤ α p) ∧
      IsSmoothHerm H ∧ PB.SamePot Re.R.A Set.univ (potOf Re.R H) ((thH c).pullback Re.π Re.holo.1) ∧
      (∀ a t, 0 < t → t ≤ (R.Sys c).t₀ → PB.VertClose P S α (Re.line a t) (Re'.line a t)) ∧
      (∀ p ∈ S, PB.NefAt P p H.a ∧ ∀ a, PB.NefAt P p ((Re.ref a).a + H.a) ∧ PB.NefAt P p ((Re'.ref a).a + H.a)) ∧
      ∑ p ∈ S, α p * Real.log p ≤ C * Real.log B
end RealTower
end GlobalTheory.CompanionTheory.Ar.Top


