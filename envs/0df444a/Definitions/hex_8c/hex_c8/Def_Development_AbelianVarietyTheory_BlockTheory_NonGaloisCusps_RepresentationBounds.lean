-- Prove2me | Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
-- name    : Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:48:38.254191+00:00
-- url     : https://prove2.me/theorems/8cc83550-dbca-53bb-9bf4-98c97eebbbe0
-- title:
--   Representation Bounds
-- statement:
--   Definitions and structural lemmas for Representation Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/RepresentationBounds.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds
open GlobalTheory.BK PowerSeries
def C₀ : ℕ := 40
structure Bounds (l e : ℕ) (Sig : Finset (ZMod e)) (U : Finset ℤ) (N η H : ℕ) : Prop where

  frob_mem : ∀ c ∈ Sig, (l : ZMod e) * c ∈ Sig

  zero_mem_Sig : (0 : ZMod e) ∈ Sig
  card_Sig : Sig.card ≤ N
  two_le : 2 ≤ N

  range_U : ∀ i ∈ U, -(η : ℤ) ≤ i ∧ i ≤ (H : ℤ)
  zero_mem_U : (0 : ℤ) ∈ U
  card_U : U.card ≤ N + 1
  one_le : 1 ≤ η
  lt : η < H

  large : C₀ * (H * N ^ 2 + N ^ 3) < l
def rho (l : ℕ) {e : ℕ} (Sig : Finset (ZMod e)) (N : ℕ) : ℕ := 2 * (N - 1) * maxPeriod l Sig
def KillsCoker {V₁ V₂ : Type} [AddCommGroup V₂] (f : V₁ → V₂) (n : ℕ) (W₁ : Set V₁) (W₂ : Set V₂) : Prop :=
  ∀ y ∈ W₂, ∃ x ∈ W₁, f x = n • y
section
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
def KillsAll {D₁ : BKDat O K l e a ι η H} {D₂ : BKDat O K l e a κ η H} (F : BKHom D₁ D₂) (n : ℕ) :
    Prop :=
  KillsCoker F.app n D₁.L D₂.L ∧
  KillsCoker F.app n D₁.M D₂.M ∧
  KillsCoker F.app n (D₁.EM η) (D₂.EM η) ∧
  KillsCoker F.app n D₁.Minv D₂.Minv ∧
  KillsCoker F.app n D₁.Y D₂.Y ∧
  KillsCoker F.app n D₁.Y' D₂.Y'
end
def Stmt : Prop :=
  ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
    (l e a : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
    (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Sig : Finset (ZMod e)) (U : Finset ℤ) (N η H : ℕ), Bounds l e Sig U N η H →
    ∀ (D₁ : BKDat O K l e a ι η H) (D₂ : BKDat O K l e a κ η H),
      D₁.IsOfType (Sig : Set (ZMod e)) (U : Set ℤ) → (∀ τ, D₂.desc.chars τ ⊆ (Sig : Set (ZMod e))) →
      ∀ F : BKHom D₁ D₂, IsFiniteLength (A O K) F.coker →
        KillsAll F (l ^ rho l Sig N)
example (l e N : ℕ) : rho l ({0} : Finset (ZMod e)) N = 2 * (N - 1) := by
  simp [rho, maxPeriod, frobPeriod, Function.minimalPeriod_eq_one_iff_isFixedPt.2
    (show Function.IsFixedPt (fun x => (l : ZMod e) * x) 0 from mul_zero _)]
end GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds


