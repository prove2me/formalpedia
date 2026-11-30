-- Prove2me | Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T10:18:55.309083+00:00
-- url     : https://prove2.me/theorems/2b95f924-68a2-50a0-b943-a4c9eb421be6
-- title:
--   Second Constant Nonneg
-- statement:
--   Definitions and structural lemmas for Second Constant Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SecondConstantNonneg.lean

import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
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
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
def lX (s : Scale) : ℝ := Real.log s.X' * (1 + Real.log s.X')
structure PrimeSumNumericFacts (D : D7) (L : SizeData₂ D) (K : Consts) (C bo : ℝ) : Prop where

  one_le_card_tops : (1 : ℝ) ≤ (D.host.TT.card : ℝ)

  n1 : c1 L C * (L.sc.X'' D.R.n + 2) ≤ L.sc.a / L.sc.x / 40

  n1' : cfl D L.sc C * (L.sc.X'' D.R.n + 2) ≤ L.sc.a / L.sc.x / 40

  n2 : Real.log 4 * L.sc.p0 D.R.k * c2 L C ≤ L.sc.a / L.sc.x / 40

  n3 : Real.log 4 * L.sc.X' * c3 L C bo ≤ 3 / 2 * (L.sc.a / L.sc.x)

  n4 : lX L.sc * c4 K L C ≤ L.sc.a / L.sc.x / 40

  n5 : 120 ≤ L.sc.x

  n7 : L.sc.x ^ (-2 + L.sc.eps) ≤ 1 / L.sc.x / 120

  n9 : (L.sc.X'' D.R.n * thS L + 2) * (Real.log (2 * L.sc.X'' D.R.n) * (thW D L.sc * L.sc.w'' D.R.n + L.Sc)) ≤
    L.sc.a / L.sc.x / 40
structure Sets (X : Inst D L) (K : Consts) (A3 A4 PS : Finset ℕ) (badf : ℕ → ℝ) : Prop where
  hA3 : ∀ p : ℕ, p.Prime → IsResidueClassZero D p → (p : ℝ) < L.sc.X' →
      (addOrderOf (hP D p) : ℝ) < L.sc.x ^ (L.sc.eps / 4) → p ∈ A3
  hA4 : ∀ p : ℕ, p.Prime → (p : ℝ) < L.sc.X' → InBand D K L.sc p → p ∈ A4
  hPS : ∀ p, Cand D L K p → p ∈ PS
  hPSsub : PS ⊆ prB L.sc.X'
  hbad : ∀ p, Cand D L K p →
      ((D.host.TT \ D.host.TT.filter (fun t => X.bs (stepP D p) t ∈ goodReps X p)).card : ℝ) ≤ badf p
  hbad0 : ∀ p, 0 ≤ badf p
  s3 : ∑ p ∈ A3, Real.log p / p ≤ L.sc.x ^ (-hG L.sc + L.sc.eps)
  s4 : ∑ p ∈ A4, Real.log p / p ≤ L.sc.x ^ (-1 : ℝ)
  s2 : ∑ p ∈ PS, Real.log p / p * badf p ≤ (D.host.TT.card : ℝ) * L.sc.x ^ (-2 + L.sc.eps)
def E1 (X : Inst D L) (K : Consts) (C bo : ℝ) (a b : HH D → ℤ) (A3 A4 PS : Finset ℕ) (badf : ℕ → ℝ) (p : ℕ) : ℝ :=
  (if p ∈ prB (L.sc.X'' D.R.n + 1) then (1 : ℝ) else 0) *
      ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * c1 L C + (D.R.m : ℝ) * cfl D L.sc C) +
  (if p ∈ prB (L.sc.p0 D.R.k) then Real.log p else 0) * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * c2 L C) +
  (if p ∈ prB L.sc.X' then Real.log p else 0) * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * c3 L C bo) +
  (if p ∈ prB L.sc.X' then Real.log p / p else 0) * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * c4 K L C) +
  (if p ∈ A3 then Real.log p / p else 0) * (3 * ((D.R.m : ℝ) * (D.host.TT.card : ℝ)) * L.sc.a) +
  (if p ∈ A4 then Real.log p / p else 0) * (3 * ((D.R.m : ℝ) * (D.host.TT.card : ℝ)) * L.sc.a) +
  (if p ∈ PS then Real.log p / p * badf p else 0) * (3 * (D.R.m : ℝ) * L.sc.a) +
  (if p ∈ candF D L K then Real.log p / p * (2 * dropI X K a b p + 4 * Sig X K a b p) else 0) *
      (4 * ((D.R.m : ℝ) * (D.host.TT.card : ℝ)) * L.sc.a)
end Formalism.MainNotions.AuxBlock8.Pf.G5
end


