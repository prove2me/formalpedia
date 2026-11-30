-- Prove2me | Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:31:02.18108+00:00
-- url     : https://prove2.me/theorems/d3f6413e-845f-4ff7-af9f-2e476b6fc8c5
-- title:
--   Conclusion1 Of Gain Bound All
-- statement:
--   Definitions and structural lemmas for Conclusion1 Of Gain Bound All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
def InWin (L : SizeData₂ D) (a b : HH D → ℤ) : Prop :=
  ∀ t ∈ D.host.TT, L.sc.a ≤ (a t : ℝ) ∧
    (a t : ℝ) ≤ L.sc.a + L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ∧ L.sc.b' ≤ (b t : ℝ)
def GainBoundAtPairUniform (X : Inst D L) (K : Consts) (C bo : ℝ) (a b : HH D → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (IsResidueClassZero D p ∨ IsSg D p) → (p : ℝ) ≤ L.sc.X'' D.R.n →
    (∀ j ∈ SizeData₂.lifts D, 0 ≤ gainP X K a b p j ∧
      gainP X K a b p j ≤ 4 * (D.host.TT.card : ℝ) * L.sc.a / (p : ℝ)) ∧
    (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ TTP X K a b p,
        (askP X a b p j s - lo K L C bo p)) - (D.R.m : ℝ) * fl D L.sc C p ≤
      (∑ j ∈ SizeData₂.lifts D, gainP X K a b p j) - tauP X K a b p
def GainBoundAllUniform (X : Inst D L) (K : Consts) (C bo : ℝ) : Prop := ∀ a b, InWin L a b → GainBoundAtPairUniform X K C bo a b
def GainBoundAt (X : Inst D L) (K : Consts) (C bo : ℝ) (a b : HH D → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (IsResidueClassZero D p ∨ IsSg D p) → (p : ℝ) ≤ L.sc.X'' D.R.n →
    (∀ j ∈ SizeData₂.lifts D, 0 ≤ gainP X K a b p j ∧
      gainP X K a b p j ≤ 4 * (D.host.TT.card : ℝ) * L.sc.a / (p : ℝ)) ∧
    (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ TTP X K a b p,
        (askG X a b p j s - lo K L C bo p)) - (D.R.m : ℝ) * fl D L.sc C p ≤
      (∑ j ∈ SizeData₂.lifts D, gainP X K a b p j) - tauP X K a b p
def GainBoundAll (X : Inst D L) (K : Consts) (C bo : ℝ) : Prop := ∀ a b, InWin L a b → GainBoundAt X K C bo a b
def RequiresAll (X : Inst D L) : Prop :=
  ∀ a b : HH D → ℤ, (∀ s ∈ D.host.TT, (a s : ℝ) ≤ 2 * L.sc.a) → (∀ s ∈ D.host.TT, (0 : ℝ) ≤ (b s : ℝ)) →
    ∀ p : ℕ, p.Prime → ∀ j ∈ SizeData₂.lifts D, ∀ s ∈ D.host.TT,
    askP X a b p j s ≤ askG X a b p j s ∧
    askG X a b p j s ≤ askP X a b p j s + Nm D * Real.logb p (2 * L.sc.a)
def StarAt (X : Inst D L) (K : Consts) (C bo : ℝ) (a b : HH D → ℤ) (p j : ℕ) (t0 : HH D) : Prop :=
  ∑ s ∈ topsOn X p t0, (askP X a b p j s - lo K L C bo p) ≤
    gU X K a b p j t0 + dl X K p t0 - Pr X K b p j t0 - (⌈tv X K a b p t0⌉₊ : ℝ) - (Dp K L p : ℝ) - 1
def StarAll (X : Inst D L) (K : Consts) (C bo : ℝ) : Prop :=
  ∀ a b, InWin L a b → ∀ p, Cand D L K p → ∀ t0 ∈ goodReps X p, ∀ j ∈ SizeData₂.lifts D, StarAt X K C bo a b p j t0
open Classical in

def candF (D : D7) (L : SizeData₂ D) (K : Consts) : Finset ℕ :=
  (Finset.range ⌈L.sc.X'⌉₊).filter (fun p => Cand D L K p)
open Classical in

def ZZ (X : Inst D L) (K : Consts) (a b : HH D → ℤ) : ℝ :=
  ∑ p ∈ candF D L K, Real.log p / p *
    ((if L.sc.x ^ (-L.sc.eps) < Sig X K a b p then 1 else 0) + Sig X K a b p)
def MeanEx (X : Inst D L) (K : Consts) : Prop :=
  (∀ a b p, Cand D L K p → 0 ≤ Sig X K a b p) ∧
  ∃ a ∈ box D (winA D L.sc), ∃ b ∈ box D (winB D K L.sc), ZZ X K a b ≤ L.sc.x ^ (-9 : ℝ) / 4
def AdmFam {eps : ℝ} (Fm : FamP eps) (K : Consts) (X : ∀ x (i : Fm.Ix x), Inst (Fm.D x i) (Fm.L x i))
    (Y : ∀ x (i : Fm.Ix x), LatInst (Fm.D x i)) (C31 Ce Cm : ℝ) : Prop :=
  ∀ δ > 0, ∃ x0 : ℝ, 1 < x0 ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x,
    admitted (Fm.D x i) (Fm.L x i) (X x i) (Y x i) K ⟨C31, Ce, Cm, δ⟩
end Formalism.MainNotions.AuxBlock8.Pf
end


