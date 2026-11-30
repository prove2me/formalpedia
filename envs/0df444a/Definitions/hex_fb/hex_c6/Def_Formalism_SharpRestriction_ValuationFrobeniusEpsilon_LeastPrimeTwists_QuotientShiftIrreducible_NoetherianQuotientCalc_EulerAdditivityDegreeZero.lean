-- Prove2me | Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:47:07.330029+00:00
-- url     : https://prove2.me/theorems/fbc67eaa-4497-5324-8a33-f6ead7fc59fe
-- title:
--   Euler Additivity Degree Zero
-- statement:
--   Definitions and structural lemmas for Euler Additivity Degree Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityDegreeZero.lean

import Mathlib
import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
def GMod.quots {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R] :
    List (Deg k × R) → GMod B R k → GMod B R k
  | [], F => F
  | (_, s) :: ts, F => GMod.quots ts (F.quot s)
def RulePos : Prop :=
  ∀ (k : ℕ) (X : HidaSetting k) (ts : List (Deg k × X.R)) (F : X.Mod), Valid X.𝒜 ts → F.IsGr X.𝒜 →
    admitted X.𝒜 ts F.Ann → ∀ᶠ m in atTop, 0 ≤ chi ts F m
def RuleUB : Prop :=
  ∀ (k : ℕ) (X : HidaSetting k) (ts us : List (Deg k × X.R)) (F : X.Mod), Valid X.𝒜 (ts ++ us) →
    F.IsGr X.𝒜 → admitted X.𝒜 (ts ++ us) F.Ann →
    ∀ᶠ m in atTop, chi (ts ++ us) F m ≤ chi us (F.quots ts) m
def RuleMono : Prop :=
  ∀ (k : ℕ) (X : HidaSetting k) (ts : List (Deg k × X.R)) (F' F F'' : X.Mod), Valid X.𝒜 ts →
    F'.IsGr X.𝒜 → F.IsGr X.𝒜 → F''.IsGr X.𝒜 → SES F' F F'' → admitted X.𝒜 ts F.Ann →
    ∀ᶠ m in atTop, chi ts F'' m ≤ chi ts F m
def RuleSmall : Prop :=
  ∀ (k : ℕ) (X : HidaSetting k) (ts : List (Deg k × X.R)) (F : X.Mod), Valid X.𝒜 ts → F.IsGr X.𝒜 →
    admitted X.𝒜 [] F.Ann → ∀ᶠ m in atTop,
      chi ts F m = ∑ I ∈ (Finset.univ : Finset (Fin ts.length)).powerset,
        (-1 : ℤ) ^ I.card * ((Module.length X.B (F.gr (m - ∑ i ∈ I, (ts.get i).1))).toNat : ℤ)
def EulerAdditivityDegreeZero : Prop :=
  ∀ (k : ℕ) (X : HidaSetting k) (ts : List (Deg k × X.R)) (F : X.Mod) (d : Deg k) (s s' : X.R),
    Valid X.𝒜 ((0, s) :: (d, s') :: ts) → F.IsGr X.𝒜 → admitted X.𝒜 ((d, s * s') :: ts) F.Ann →
    ∀ᶠ m in atTop, chi ((d, s * s') :: ts) F m = chi ((0, s) :: ts) F m + chi ((d, s') :: ts) F m
def RuleCong : Prop :=
  ∀ (k : ℕ) (X : HidaSetting k) (ts ts' : List (Deg k × X.R)) (F : X.Mod),
    List.Forall₂ (fun p q => p.1 = q.1 ∧ p.2 - q.2 ∈ F.Ann) ts ts' → ∀ m, chi ts F m = chi ts' F m
end Formalism.MainNotions.V.Pf.V2.Calc


