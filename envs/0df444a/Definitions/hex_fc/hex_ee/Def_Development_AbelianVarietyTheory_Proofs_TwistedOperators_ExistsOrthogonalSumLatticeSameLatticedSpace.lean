-- Prove2me | Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:59:34.48297+00:00
-- url     : https://prove2.me/theorems/fceeef2b-efd7-5e20-9993-a5ad1bbbb27e
-- title:
--   Exists Orthogonal Sum Lattice Same Latticed Space
-- statement:
--   Definitions and structural lemmas for Exists Orthogonal Sum Lattice Same Latticed Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOrthogonalSumLatticeSameLatticedSpace.lean

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
def SameSp (V V' : HSp D) : Prop := ∃ L h1 h2, V' = reLat V L h1 h2
theorem SameSp.rank {V V' : HSp D} (h : SameSp V V') : V'.rank = V.rank := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  rfl
def SameL (X X' : LSp D) : Prop := ∃ L h1 h2, X' = ⟨reLat X.sp L h1 h2, X.lat⟩
theorem SameL.sp {X X' : LSp D} (h : SameL X X') : SameSp X.sp X'.sp := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  exact ⟨L, h1, h2, rfl⟩
theorem SameL.lat {X X' : LSp D} (h : SameL X X') : HEq X'.lat X.lat := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  exact HEq.rfl
variable {T : Type} {L : LevCh D T} {sc : Consts}
section Move
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
theorem SameSp.cart {V V' : HSp D} (h : SameSp V V') {s : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
    {s' : D.what₂.Tau → Matrix (Fin V'.rank) (Fin V'.rank) ℂ} (e : HEq s' s) {τ} (hs : IsCartanInv (gramAt D V τ) (s τ)) :
    IsCartanInv (gramAt D V' τ) (s' τ) := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  obtain rfl := eq_of_heq e
  exact hs
theorem SameSp.onb {V V' : HSp D} (h : SameSp V V') {s b : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
    {s' b' : D.what₂.Tau → Matrix (Fin V'.rank) (Fin V'.rank) ℂ} (e : HEq s' s) (e' : HEq b' b) {τ}
    (hs : ∃ ε : Fin V.rank → Bool, (b τ)ᴴ * gramAt D V τ * b τ = Formalism.REAL.Jm ε ∧ s τ * b τ = b τ * Formalism.REAL.Jm ε) :
    ∃ ε : Fin V'.rank → Bool, (b' τ)ᴴ * gramAt D V' τ * b' τ = Formalism.REAL.Jm ε ∧ s' τ * b' τ = b' τ * Formalism.REAL.Jm ε := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  obtain rfl := eq_of_heq e
  obtain rfl := eq_of_heq e'
  exact hs
end Move
structure SameWeil {G G' : GridData L sc} (W : G.Weil) (W' : G'.Weil) : Prop where

  pl : G'.pl = G.pl

  chiH : G'.ch.chiH = G.ch.chiH

  chi : G'.ch.chi = G.ch.chi

  node : ∀ X, SameL (G.node X) (G'.node X)

  ψ : W'.ψ = W.ψ

  θ : W'.θ = W.θ

  cart : ∀ X, HEq (W'.cart X) (W.cart X)

  onb : ∀ X, HEq (W'.onb X) (W.onb X)

  om : ∀ p, HEq (W'.om p) (W.om p)

  vac : ∀ i, HEq (W'.vac i) (W.vac i)

  cos : ∀ i, (∀ κ', ∃ κ, HEq (W'.cosVec i κ') (W.cosVec i κ)) ∧ ∀ κ, ∃ κ', HEq (W'.cosVec i κ') (W.cosVec i κ)
end GlobalTheory.GridJoin
namespace GlobalTheory.GridJoin
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts}
structure NodeMatch (N : GlobalTheory.Grid.Node D) {G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} (W : G'.Weil) (X : GlobalTheory.ChiGrid.Node) :
    Prop where

  sp : SameSp (G'.V X) N.V

  lat : HEq N.Λ (G'.Λ X)

  cart : HEq (Formalism.IndefR.Links.cart N.M) (W.cart X)

  onb : X ≠ .top 0 → ∃ σ : D.what₂.Tau → Equiv.Perm (Fin (G'.V X).rank),
    HEq (Formalism.IndefR.Links.onb N.M) fun τ => (W.onb X τ).submatrix id (σ τ)
structure SpMatch (G : GlobalTheory.Grid.GridPre R) {G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} (W : G'.Weil) : Prop where

  row : ∀ j, j ≤ D.R.m → NodeAgree (G.V 0 j) W (.grid 0 j)

  vert : ∀ i j, i ≤ D.R.m → j ≤ D.R.m → NodeMatch (G.V i j) W (.grid i j)

  core : ∀ i, i ≤ D.R.m → NodeMatch (G.P i) W (.core i)

  top : ∀ j, j ≤ D.R.m → NodeMatch (G.Xp j) W (.top j)

  q0 : G.q0 = GlobalTheory.ChiGrid.q0 D

  w0 : G.w0 = G'.pl.w G'.pl.v0

  e0 : G.e0 = G'.pl.depth sc G'.pl.v0

  places : G.toPlaceDat.W R.Pg = G'.pl.W0

  lvl : G.lvl R = G'.modul

  chiH : ∀ i, 1 ≤ i → i ≤ D.R.m → G.chiH i = G'.ch.chiH i

  chi : ∀ i, 1 ≤ i → i ≤ D.R.m → G.chi i = G'.ch.chi i
def Match (G : GlobalTheory.Grid.GridPre R) {G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} (W : G'.Weil) : Prop :=
  SpMatch G W ∧ ArrAgree G W
end GlobalTheory.GridJoin


