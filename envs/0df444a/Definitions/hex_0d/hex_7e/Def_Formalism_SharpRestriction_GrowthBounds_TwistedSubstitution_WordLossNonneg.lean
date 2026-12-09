-- Prove2me | Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
-- name    : Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T17:52:58.911212+00:00
-- url     : https://prove2.me/theorems/0d7e882a-f82c-556e-af48-5dda2fdfc724
-- title:
--   Word Loss Nonneg
-- statement:
--   Definitions and structural lemmas for Word Loss Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/WordLossNonneg.lean

import Definitions.hex_55.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemAtDZeroIff
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting
section TotallyRealRoots
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
def touchT (jz : ℤ) (u : ℕ) (s : Fin n') : Prop :=
  ∃ x ∈ Fr.letters jz, posOf n' x = s ∧ x ≤ posU Fr (Fr.LLset jz).card jz u
def opCost (s : Fin n') (jz : ℤ) (u : ℕ) : ℝ := if touchT Fr jz u s then 2 else 0
def wordLoss {k : ℕ} (l : List (Fin n' × (Fin k × Fin k))) (jz : ℤ) (u : ℕ) : ℝ :=
  (l.map fun z => opCost Fr z.1 jz u).sum
end TotallyRealRoots
def RestLeOfG : Prop :=
  ∀ (sc sL : ℝ) (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
    (F : MvPolynomial (TV n' (m + 1)) (KK O)),
    MemAtG sc sL p O hk Fr deg Y N₁ G' cP F → MemAtLe sc sL (fun _ _ => 0) p O hk Fr deg Y N₁ G' cP F
def OneOpStep (C CLa : ℝ) : Prop :=
  ∀ (p : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (n' m r : ℕ) [Fact p.Prime] [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ)
    (K : ℕ) [NeZero r] [NeZero K] (hk : m + 1 = r + K) (hrk : r ≤ m + 1) (F : Frames n' r) (nb : ℕ)
    (B : Fin nb → RRing O n' (r + K)),
    DataII C CLa p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K F nb B →
    ∀ (loss : ℤ → ℕ → ℝ) (Fp : MvPolynomial (TV n' (m + 1)) (KK O)),
      MemAtLe 0 (1 / 8) loss p O hk F (flatDeg lam0) Y (orbitWindowCount r de h x) (goodG' r de h x)
        (cPrime n' r TT.card c0 cpp cStar) Fp →
      ∀ s ∈ TT, ∀ a b : Fin (m + 1),
        MemAtLe 0 (1 / 8) (fun jz u => loss jz u + opCost F s jz u) p O hk F (flatDeg lam0) Y (orbitWindowCount r de h x)
          (goodG' r de h x) (cPrime n' r TT.card c0 cpp cStar) (X (s, a) * pderiv (s, b) Fp)
def WordBoundStep (C CLa : ℝ) : Prop :=
  ∀ (p : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (n' m r : ℕ) [Fact p.Prime] [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
    (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ)
    (K : ℕ) [NeZero r] [NeZero K] (hk : m + 1 = r + K) (hrk : r ≤ m + 1) (F : Frames n' r) (nb : ℕ)
    (B : Fin nb → RRing O n' (r + K)),
    DataII C CLa p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar K F nb B →
    ∀ l : List (Fin n' × (Fin (m + 1) × Fin (m + 1))), (∀ z ∈ l, z.1 ∈ TT) →
      (∀ s, (l.filter fun z => z.1 = s).length ≤ c0) →
      ∀ (jz : ℤ) (u : ℕ), u < (F.LLset jz).card + r →
        wordLoss F l jz u ≤ 1 / 8 * (sl p F (flatDeg lam0) Y (r + K) jz (posU F (F.LLset jz).card jz u) : ℝ)
def RestLeOfG' : Prop := RestLeOfG
def RestOneOp (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : Prop :=
  tableLineDegreeFive.admitted D CLa Ck Crk Cdeg → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → OneOpStep C CLa
def RestWordBound (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : Prop :=
  tableLineDegreeFive.admitted D CLa Ck Crk Cdeg → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → WordBoundStep C CLa
end Formalism.MainNotions.TestSideWords


