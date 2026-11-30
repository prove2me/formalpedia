-- Prove2me | Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:36:07.71925+00:00
-- url     : https://prove2.me/theorems/27ea0054-10ad-5fe9-a6a6-4891f92f3adf
-- title:
--   Amp Tensor DSd Nonempty Of Subsingleton
-- statement:
--   Definitions and structural lemmas for Amp Tensor DSd Nonempty Of Subsingleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/AmpTensorDSdNonemptyOfSubsingleton.lean

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.S.Inh
section
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
def amp_lam (k r N M : ℕ) : Fin (2 * r + k + 1) → ℝ := fun s =>
  (((2 * r + k + 1 : ℕ) : ℝ) - 1) / 2 +
    (if s.val < k - 1 then (N : ℝ) * ((k : ℝ) - (s.val : ℝ)) else -(M : ℝ) - (N : ℝ) * (s.val : ℝ))
def amp_u (k r N : ℕ) (δ : ℝ) : Fin k → ℝ := fun i =>
  (((2 * r + k + 1 : ℕ) : ℝ) - 1) / 2 + (N : ℝ) * ((k : ℝ) - (i.val : ℝ)) + (if i.val = 1 then δ else 1 / 2)
def amp_HType (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (u : Fin k → ℝ) : Prop :=
  ∃ (Wp : Type) (_ : NormedAddCommGroup Wp) (_ : InnerProductSpace ℂ Wp) (_ : FiniteDimensional ℂ Wp)
    (π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)), IsHCTypeW k r z u π
def amp_HDS (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)), IsDSHpk k r ε lam σ
def amp_HHaarW (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : Prop :=
  ∃ μ : Measure (Mt k r), IsHaarOn (UWset k r z) μ ∧ μ Set.univ = 1
def amp_HHaarG (k r : ℕ) : Prop := ∃ μ : Measure (Mt k r), IsHaarOn (UH (Hpk k r)) μ
def amp_HQuot (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : Prop :=
  ∀ (μG μW : Measure (Mt k r)) (κ : ℝ≥0∞), IsHaarOn (UH (Hpk k r)) μG → IsHaarOn (UWset k r z) μW → μW Set.univ = 1 →
    0 < κ → κ ≠ ⊤ → ∃ ν : Measure (Mt k r), IsQuotMeas μG (muS μW (haarLie (Nset k r) κ)) ν
def amp_HAmp (D : D7) (large₂ : SizeData₂ D) (C1 : ℝ) : Prop :=
  ∃ (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (W : LocW D.R.k D.R.rS) (A : LocS W) (γ : MatKR D.R.k D.R.rS)
    (p : Point ℂ (D.R.rS + 1)) (θ' : ℝ) (νR : Measure (Mt D.R.k D.R.rS)),
    HypTT D w w' ∧ normWin D large₂ C1 θ ∧ GoodW D τ w w' θ W ∧ GoodS D (lamD D τ) A ∧ A.deg = D.dsig τ ∧
      RelPt D W.z W.z' γ p ∧ normWin D large₂ C1 θ' ∧ RMeas D W γ θ' νR
def amp_HRepD (D : D7) : Prop :=
  (∀ lam, IsHCParam lam → amp_HDS D.R.k D.R.rS (epsSH D.R) lam) ∧
  (∀ z u, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → IsHCParam u → amp_HType D.R.k D.R.rS z u) ∧
  (∀ z, inWb D.R.k D.R.rS z → 0 < Tz D.R.k D.R.rS z → amp_HHaarW D.R.k D.R.rS z)
def amp_HNumB (D : D7) (Ch Cg : ℝ) (T T' : ℕ) (b : ℝ) (u u' : D.what₂.Tau → Fin D.R.k → ℝ) : Prop :=
  (∀ v, IsHCParam (u v) ∧ IsHCParam (u' v) ∧
    StdHyp Ch Cg D.R.k D.R.rS (epsSH D.R) (lamSH D.R (D.hc v)) (u v) (u' v) T T' (kaRe D) b) ∧
  1 ≤ (T : ℝ) * kaRe D ^ (2 * D.R.rS) ∧ 1 ≤ (T' : ℝ) * kaRe D ^ (2 * D.R.rS)
end
end Formalism.MainNotions.S.Inh


