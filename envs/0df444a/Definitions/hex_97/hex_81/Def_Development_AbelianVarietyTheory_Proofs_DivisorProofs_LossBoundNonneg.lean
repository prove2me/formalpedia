-- Prove2me | Definitions.hex_97.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LossBoundNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LossBoundNonneg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:32.29848+00:00
-- url     : https://prove2.me/theorems/97813df5-6396-5d60-8fa5-5269c62161ee
-- title:
--   Loss Bound Nonneg
-- statement:
--   Definitions and structural lemmas for Loss Bound Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LossBoundNonneg.lean

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLossDegreeBounds
import Definitions.hex_39.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BracketAbsoluteSums
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LossItemsCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.HCEntries
section Programme
variable {l d : ℕ} [NeZero d]
end Programme
section Point
variable {D : D7} {L : SizeData₂ D} {X : ErrX D} {K : Consts} {c : ErrC}
def OffSupp (L : SizeData₂ D) (X : ErrX D) (K : Consts) (c : ErrC) : Prop :=
  ∀ u, ∀ j ∈ SizeData₂.lifts D, ∀ w, w ∉ L.supp → Eval L X K c u j w = 0
def TypeLossAt (L : SizeData₂ D) (X : ErrX D) (K : Consts) (c : ErrC) : Prop :=
  ∀ u, ∀ j ∈ SizeData₂.lifts D, ∀ (i : Fin 2), ∀ w ∈ PlacesAboveMainDegree.plAbove D (D.host.g i), Eval L X K c u j w =
    Fval L j w + vNN X i u j w + c.g * (D.R.f : ℝ) * (Nm D ^ 2 + (D.R.m : ℝ) ^ 2 * L.etaSz)
def RamSizeAt (L : SizeData₂ D) : Prop :=
  (D.host.TT.card : ℝ) * (2 * L.sc.b + 4 * (D.R.k : ℝ) * L.sc.b') * Real.log (D.host.d : ℝ) +
    4 * (D.R.f : ℝ) * D.R.k * L.sc.b' * Real.log (D.host.d : ℝ) ≤ L.B0
def ShiftLipAt (L : SizeData₂ D) : Prop :=
  ∀ p : ℕ, p.Prime → (IsResidueClassZero D p ∨ IsSg D p) → (p : ℝ) ≤ L.sc.X'' D.R.n → ¬ (IsResidueClassZero D p ∧ hP D p = 0) →
    ∀ A B : ZMod (nP D p) → ℝ, (∀ s, 0 ≤ A s) → (∀ s, 0 ≤ B s) →
      |lpF p (nP D p) (fun s => A s + B s) - lpF p (nP D p) A| ≤ ∑ s, B s
def ShiftSizeAt (L : SizeData₂ D) (C : ℝ) : Prop := C * (exch D * L.sc.X'' D.R.n) ≤ L.sc.b
def TypeUnitAt (D : D7) : Prop := ∀ u (i : Fin 2), padicValNat (D.host.g i) (D.mem u).C.DGam = 0
end Point
section Family
variable {eps : ℝ} (Fm : FamP eps)
def ItemsWithDvd (C : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), PlacesAboveMainDegree.GamDvd (Fm.D x i) →
    LevelLossDegreeBounds.ItemsAt (Fm.L x i) (Fm.ex x hx i).errX Fm.GK Fm.cX.err C
def DvdFam : Prop := ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, PlacesAboveMainDegree.GamDvd (Fm.D x i)
def TypeUnitFam : Prop := ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, TypeUnitAt (Fm.D x i)
end Family
end GlobalTheory.LossItemsCompare
end


