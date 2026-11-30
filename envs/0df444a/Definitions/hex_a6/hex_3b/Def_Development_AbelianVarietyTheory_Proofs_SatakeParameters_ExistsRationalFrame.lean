-- Prove2me | Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRationalFrame
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRationalFrame
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T21:47:01.524142+00:00
-- url     : https://prove2.me/theorems/a63b4111-055e-54a0-bee3-7b0e9fe9b4f1
-- title:
--   Exists Rational Frame
-- statement:
--   Definitions and structural lemmas for Exists Rational Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRationalFrame.lean

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_c7.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LatticeFramesPrimeToLevel
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnUnitCmp
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointHilbertLifts
section Units
variable {l : ℕ} [Fact l.Prime] {lam : (algebraicClosure ℚ ℂ) →+* ℂ_[l]}
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (φ : H.E →+* ℂ) {N : ℕ} (g : GL (Fin N) (Ad H))
end Units
section Rescale
theorem applyAt0_smul {Lt : Type} (N0 N1 l : ℕ) [Fact l.Prime] (a : ℂ_[l])
    (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (P : MvPolynomial (KM.XZ Lt N0 N1) ℤ) :
    KM.applyAt0 N0 N1 l (a • Th) P = a • KM.applyAt0 N0 N1 l Th P := by
  unfold KM.applyAt0
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.smul_monomial, map_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  ring
variable {D : D7} {Dx : DivX D} {Tw : TwForms D}
def rescale (E : KerEnt D Dx Tw)
    (t : ∀ u μ (w : D.what₂.places.Pl) (i : ℕ), (D.chTw u μ).cls i → (D.chTw u μ).cls (i + 1) → ℂ_[D.what₂.places.resChar w])
    (ht : ∀ u μ w i c c', t u μ w i c c' ≠ 0) : KerEnt D Dx Tw :=
  { E with
    Th := fun u μ w i c c' => (E.un u μ w i c c' / t u μ w i c c') • E.Th u μ w i c c'
    un := t
    un_ne := ht
    kform := fun u μ w hw i hi c c' v v' h I => by
      rw [E.kform u μ w hw i hi c c' v v' h I, applyAt0_smul, map_smul, smul_eq_mul, ← mul_assoc,
        mul_div_cancel₀ _ (ht u μ w i c c')] }
end Rescale
section Ties
variable {D : D7} {Dx : DivX D} {Tw : TwForms D} {C : CharFrame D} {nch : NChoice D}
def RamTie (Dx : DivX D) (Tp : TupTied D C nch) : Prop :=
  ∀ μ (l : ℕ), l.Prime → (l ∉ Dx.Qp μ ↔ ∀ v, OverP D.host l v → (Tp.xi μ).UnrAt v)
def FrameOf {u : D.what₂.Word} {μ : D.what₂.Tup} (g : Reps D u μ) (fr : Frames D u μ) {l : ℕ} [Fact l.Prime]
    (lam : (algebraicClosure ℚ ℂ) →+* ℂ_[l]) {i : ℕ} (c : (D.chTw u μ).cls i) (y : (D.chTw u μ).Y i) : Prop :=
  ∀ τ, IsLatFrame lam D.host (embTau D τ) (g i c) (fr i y τ)
def UnTie (E : KerEnt D Dx Tw) (g : ∀ u μ, Reps D u μ) (fr : ∀ u μ, Frames D u μ) : Prop :=
  ∀ u μ w, LevFree Dx u μ w → ∀ i, i < D.R.m → ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)),
    ∃ y y', FrameOf (g u μ) (fr u μ) (E.lam w) c y ∧ FrameOf (g u μ) (fr u μ) (E.lam w) c' y' ∧
      E.un u μ w i c c' = lamV (E.lam w) (epsFr D u μ i c c' y y')
def EpsPowIn (D : D7) : Prop :=
  ∀ u μ i, i < D.R.m → ∀ c c', ∃ n : ℕ, 0 < n ∧ eps D u μ i c c' ^ n ∈ Set.range D.what₂.embLL
def UnitAtLam (Tp : TupTied D C nch) (lam : ∀ w : D.what₂.places.Pl, (algebraicClosure ℚ ℂ) →+* ℂ_[D.what₂.places.resChar w])
    (u : D.what₂.Word) (μ : D.what₂.Tup) (g : Reps D u μ) (fr : Frames D u μ) : Prop :=
  ∀ w : D.what₂.places.Pl, PrimeToLevels D Tp u μ (D.what₂.places.resChar w) →
    ∀ i, i < D.R.m → ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1))
      (y : (D.chTw u μ).Y i) (y' : (D.chTw u μ).Y (i + 1)),
      FrameOf g fr (lam w) c y → FrameOf g fr (lam w) c' y' → UnitAt (lam w) (epsFr D u μ i c c' y y')
variable (E : KerEnt D Dx Tw) (Tp : TupTied D C nch) (g : ∀ u μ, Reps D u μ) (fr : ∀ u μ, Frames D u μ)
end Ties
end GlobalTheory.UnUnitCmp


