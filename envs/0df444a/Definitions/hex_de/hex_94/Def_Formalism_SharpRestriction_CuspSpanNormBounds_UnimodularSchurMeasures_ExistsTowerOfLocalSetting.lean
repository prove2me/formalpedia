-- Prove2me | Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:49:51.744267+00:00
-- url     : https://prove2.me/theorems/de94b124-3f94-45c7-a8bd-43f8d913b22a
-- title:
--   Exists Tower Of Local Setting
-- statement:
--   Definitions and structural lemmas for Exists Tower Of Local Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ExistsTowerOfLocalSetting.lean

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions Formalism.BasicNotions.TH
def LocalOrderedConclusion (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (u : Fin k → ℝ) (v : Fin (k - 1) → ℝ)
    (b : Fin (2 * r + 2) → ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : CayleySignature.Mat k r → (H →L[ℂ] H)),
    IsDSHpk k r (eps48 k r) (lam48 k r v b) σ →
  ∀ (Vp : Type) [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp]
    (π : CayleySignature.Mat k r → (Vp →L[ℂ] Vp)), IsHCTypeW k r z u π →
  ∃ B : H → Vp, IsBesselMapSm z (psiGen k r z c) σ π B ∧ HasOrdLe k r (rk48 k r ^ 2 / 2 + 1) σ B ∧
    ∃ x ∈ smoothVecs (k := k) (r := r) σ, B x ≠ 0
def OrderedAtRanks (D : D7) (C : ℝ) : Prop :=
  ∀ (z : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (c : Fin D.R.rS → ℂ) (u : Fin D.R.k → ℝ) (v : Fin (D.R.k - 1) → ℝ)
    (b : Fin (2 * D.R.rS + 2) → ℝ), RealPlaceNumericalSetting D.R.k D.R.rS z c u v b → GapC C D.R.k D.R.rS b →
    LocalOrderedConclusion D.R.k D.R.rS z c u v b
theorem two_rS_add_two_eq_m (D : D7) : 2 * D.R.rS + 2 = D.R.m := by
  have h1 := D.R.m_even
  have h2 := D.R.two_le_m
  obtain ⟨j, hj⟩ := h1
  show 2 * (D.R.m / 2 - 1) + 2 = D.R.m
  omega
def gapCentre (m : ℕ) (g : ℤ) (b : ℕ → ℤ) (j : ℕ) : ℤ := if j + 1 < m then (b j + b (j + 1)) / 2 else b j + g
def towerOfIntegers (D : D7) (X : ThetaX D) (t : ℕ) (h1 : Odd t) (h2 : D.R.r + 5 ≤ t) (uZ : Fin D.R.k → ℤ)
    (vZ : Fin (D.R.k - 1) → ℤ) (bN : ℕ → ℤ) (g : ℤ) : TPar D where
  t := t
  t_odd := h1
  t_ge := h2
  u := fun _ i => (uZ i : ℚ) + 1 / 2
  v := fun _ i => (vZ i : ℚ)
  b := fun _ j => (bN j.1 : ℚ)
  e := fun _ j => (gapCentre D.R.m g bN j.1 : ℚ)
  eta := fun τ => -X.infTy X.etaT τ
  eta_half := by
    intro τ
    rcases X.etaT_inf τ with h | h
    · right; rw [h]
    · left; rw [h]; ring
def towerParamU {D : D7} (P : TPar D) (τ : D.what₂.Tau) : Fin D.R.k → ℝ := fun i => (P.u τ i : ℝ)
def towerParamV {D : D7} (P : TPar D) (τ : D.what₂.Tau) : Fin (D.R.k - 1) → ℝ := fun i => (P.v τ i : ℝ)
def towerParamB {D : D7} (P : TPar D) (τ : D.what₂.Tau) : Fin (2 * D.R.rS + 2) → ℝ :=
  fun j => (P.b τ (Fin.cast (two_rS_add_two_eq_m D) j) : ℝ)
def LocalOrderedSomeModel (k r : ℕ) (u : Fin k → ℝ) (v : Fin (k - 1) → ℝ) (b : Fin (2 * r + 2) → ℝ) : Prop :=
  ∃ (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ), Formalism.QuantumDeterminants.inWb k r z ∧ 0 < Formalism.QuantumDeterminants.Tz k r z ∧ (∀ a, c a ≠ 0) ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (σ : CayleySignature.Mat k r → (H →L[ℂ] H)), IsDSHpk k r (eps48 k r) (lam48 k r v b) σ ∧
    ∃ (Vp : Type) (_ : NormedAddCommGroup Vp) (_ : InnerProductSpace ℂ Vp) (_ : FiniteDimensional ℂ Vp)
      (π : CayleySignature.Mat k r → (Vp →L[ℂ] Vp)), IsHCTypeW k r z u π ∧
    ∃ B : H → Vp, IsBesselMapSm z (psiGen k r z c) σ π B ∧ HasOrdLe k r (rk48 k r ^ 2 / 2 + 1) σ B ∧
      ∃ x ∈ smoothVecs (k := k) (r := r) σ, B x ≠ 0
def LocalTransport : Prop :=
  ∀ (k r : ℕ) (u : Fin k → ℝ) (v : Fin (k - 1) → ℝ) (b : Fin (2 * r + 2) → ℝ), Formalism.QuantumDeterminants.IsHCParam u →
    Formalism.QuantumDeterminants.IsHCParam (lam48 k r v b) → LocalOrderedSomeModel k r u v b →
    ∀ (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z → (∀ a, c a ≠ 0) →
      LocalOrderedConclusion k r z c u v b
def Step4 (D : D7) (X : ThetaX D) : Prop :=
  ∀ P : TPar D, Hyp3 X P →
  ∀ (π : Submodule ℂ (X.AF (X.Xs P.t 0))) (φ : X.AF (X.Xs P.t 0)) (F : X.cusp (X.Ys P.t 0))
    (pos : X.Pos (X.Xs P.t 0) (X.Ys P.t 0) (X.iXYs P.t 0)),
    IsAutRep X _ π → π ≤ X.typeX P 0 → φ ∈ π → IsDv X P 0 (F : X.AF (X.Ys P.t 0)) → bB X P.t 0 pos 0 φ F ≠ 0 →
    ∀ τ, LocalOrderedSomeModel D.R.k D.R.rS (towerParamU P τ) (towerParamV P τ) (towerParamB P τ)
def FamilyOrderedAtRanks {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C : ℝ) : Prop :=
  ∀ (x : ℝ) (_ : Fm.x1 < x) (i : Fm.Ix x), OrderedAtRanks (Fm.D x i) C
def Step4F {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∀ (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x), Step4 (Fm.D x i) (Fm.ex x hx i).th
end Formalism.MainNotions.LeviCoordinates
end


