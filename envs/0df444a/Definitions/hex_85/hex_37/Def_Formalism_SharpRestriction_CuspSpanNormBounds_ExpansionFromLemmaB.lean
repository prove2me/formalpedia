-- Prove2me | Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:02.217944+00:00
-- url     : https://prove2.me/theorems/85372d65-1e9c-5966-aef8-be67b0b2a015
-- title:
--   Expansion From Lemma B
-- statement:
--   Definitions and structural lemmas for Expansion From Lemma B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ExpansionFromLemmaB.lean

import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_84.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FramedTwoCoboundaries
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
namespace Formalism.MainNotions.DiscreteSeriesInnerProducts
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.TheoremBConstants
section Fdeg
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Fdeg
section SchurH
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end SchurH
section P90P
open Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
def betaInf (L : LocBessel k r) (μG : Measure (Mt k r))
    (F : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (L.Wq →L[ℂ] L.Wp)) : ℂ :=
  ∫ p : (Mt k r × Mt k r) × (Mt k r × Mt k r),
    ∫ x, hsInner (F (Matrix.of x))
      ((psi k r L.z L.c (Matrix.of p.1.2) * star (psi k r L.z' L.c (Matrix.of p.2.2))) •
        ((ContinuousLinearMap.adjoint (L.π (Matrix.of p.1.1)⁻¹)).comp
          ((F ((Matrix.of p.1.1 * Matrix.of p.1.2)⁻¹ * Matrix.of x * (Matrix.of p.2.1 * Matrix.of p.2.2))).comp
            (L.π' (Matrix.of p.2.1)⁻¹)))) ∂μG
    ∂((L.μW.prod L.μN).prod (L.μW'.prod L.μN))
def lfun (L : LocBessel k r) (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) (P : H →L[ℂ] L.Wp)
    (p : Mt k r × Mt k r) : ℂ :=
  star (psi k r L.z L.c (Matrix.of p.2)) *
    ∑ c, ⟪ContinuousLinearMap.adjoint P (stdOrthonormalBasis ℂ L.Wp c),
      σ (Matrix.of p.1 * Matrix.of p.2) (ContinuousLinearMap.adjoint P (L.π (Matrix.of p.1)⁻¹ (stdOrthonormalBasis ℂ L.Wp c)))⟫_ℂ
def rfun (L : LocBessel k r) (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) (Q : L.Wq →L[ℂ] H)
    (p : Mt k r × Mt k r) : ℂ :=
  psi k r L.z' L.c (Matrix.of p.2) *
    ∑ i, ⟪σ (Matrix.of p.1 * Matrix.of p.2) (Q (L.π' (Matrix.of p.1)⁻¹ (stdOrthonormalBasis ℂ L.Wq i))),
      Q (stdOrthonormalBasis ℂ L.Wq i)⟫_ℂ
def withDS (L : LocBessel k r) (μ : Fin (2 * r + k + 1) → ℝ) (hμ : IsHCParam μ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H))
    (hσ : IsDSHpk k r L.ε μ σ) : LocBessel k r where
  ε := L.ε
  lam := μ
  hlam := hμ
  z := L.z
  z' := L.z'
  hz := L.hz
  hz' := L.hz'
  u := L.u
  u' := L.u'
  Hs := H
  σ := σ
  hσ := hσ
  Wp := L.Wp
  π := L.π
  hπ := L.hπ
  Wq := L.Wq
  π' := L.π'
  hπ' := L.hπ'
  c := L.c
  μW := L.μW
  μW' := L.μW'
  hμW := L.hμW
  hμW' := L.hμW'
  κN := L.κN
def swapL (L : LocBessel k r) : LocBessel k r where
  ε := L.ε
  lam := L.lam
  hlam := L.hlam
  z := L.z'
  z' := L.z
  hz := L.hz'
  hz' := L.hz
  u := L.u'
  u' := L.u
  Hs := L.Hs
  σ := L.σ
  hσ := L.hσ
  Wp := L.Wq
  π := L.π'
  hπ := L.hπ'
  Wq := L.Wp
  π' := L.π
  hπ' := L.hπ
  c := L.c
  μW := L.μW'
  μW' := L.μW
  hμW := L.hμW'
  hμW' := L.hμW
  κN := L.κN
end P90P
section Named
open Formalism.QuantumDeterminants.WeylGroupFacts
def KFinSmooth : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)),
    IsDSHpk k r ε lam σ → ∀ v : H, IsKFinHpk (k := k) (r := r) σ v → v ∈ smoothVecs (k := k) (r := r) σ
def BeSide {k r : ℕ} {H Wp : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup Wp]
    [InnerProductSpace ℂ Wp] [CompleteSpace Wp] (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ)
    (π : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (Wp →L[ℂ] Wp)) (μW μN : Measure (Mt k r))
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) : Prop :=
  ∃ w ∈ smoothVecs (k := k) (r := r) σ, ∃ v : H, IsKFinHpk (k := k) (r := r) σ v ∧
    ∫ p : Mt k r × Mt k r,
      (⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ * star (psi k r z c (Matrix.of p.2))) • π (Matrix.of p.1)⁻¹ ∂(μW.prod μN) ≠ 0
def BeNz (D : D7) (Ch Cg Cq Cg₀ : ℝ) : Prop :=
  1 ≤ Cq → Cg₀ ≤ Cg →
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b κ : ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Mx D.R.k D.R.rS → (H →L[ℂ] H)) (μG νq νq' : Measure (Mt D.R.k D.R.rS)) (B : H → L.Wp) (B' : H → L.Wq),
    NearbyChamberParameters D Ch Cg Cq L lam0 μ ka b κ → IsDSHpk D.R.k D.R.rS L.ε μ σ →
    IsHaarOn (UH (Hpk D.R.k D.R.rS)) μG → IsQuotMeas μG (muSof L.μW L.μN) νq → IsQuotMeas μG (muSof L.μW' L.μN) νq' →
    IsBesselMapSm L.z (psi D.R.k D.R.rS L.z L.c) σ L.π B →
    IsBesselMapSm L.z' (psi D.R.k D.R.rS L.z' L.c) σ L.π' B' →
    (∀ v ∈ smoothVecs (k := D.R.k) (r := D.R.rS) σ, l2SG νq (fun g => B (σ g v)) = (‖v‖₊ : ENNReal) ^ 2) →
    (∀ v ∈ smoothVecs (k := D.R.k) (r := D.R.rS) σ, l2SG νq' (fun g => B' (σ g v)) = (‖v‖₊ : ENNReal) ^ 2) →
    BeSide L.z L.c L.π L.μW L.μN σ ∧ BeSide L.z' L.c L.π' L.μW' L.μN σ
def LemmaBInf (D : D7) (Ch Cg Cq Cg₀ : ℝ) : Prop :=
  1 ≤ Cq → Cg₀ ≤ Cg →
  ∀ (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (ka b κ : ℝ)
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (μG : Measure (Mt D.R.k D.R.rS)),
    IsSection D.R.k D.R.rS L.z L.z' μsec → IsHaarOn (UH (Hpk D.R.k D.R.rS)) μG →
    ∃ cM : ℝ, 0 < cM ∧
      ∀ (μ : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [CompleteSpace H] (σ : Mx D.R.k D.R.rS → (H →L[ℂ] H)) (P : H →L[ℂ] L.Wp) (Q : L.Wq →L[ℂ] H),
        NearbyChamberParameters D Ch Cg Cq L lam0 μ ka b κ → IsDSHpk D.R.k D.R.rS L.ε μ σ →
        (∀ x, IsKFinHpk (k := D.R.k) (r := D.R.rS) σ (ContinuousLinearMap.adjoint P x)) →
        (∀ x, IsKFinHpk (k := D.R.k) (r := D.R.rS) σ (Q x)) →
        jNorm2 L (fun g => P.comp ((σ g).comp Q)) μsec =
          ENNReal.ofReal (cM * (betaInf L μG (fun g => P.comp ((σ g).comp Q))).re)
end Named
end Formalism.MainNotions.DiscreteSeriesInnerProducts


