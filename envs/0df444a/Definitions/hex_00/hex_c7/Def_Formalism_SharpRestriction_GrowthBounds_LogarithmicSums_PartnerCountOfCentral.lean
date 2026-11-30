-- Prove2me | Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:54:05.971807+00:00
-- url     : https://prove2.me/theorems/00c755a2-c513-402c-b497-cf86b7d6459f
-- title:
--   Partner Count Of Central
-- statement:
--   Definitions and structural lemmas for Partner Count Of Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PartnerCountOfCentral.lean

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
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
namespace Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
def phi (D : D7) (p : ℕ) (t0 : HH D) (i : Fin (addOrderOf (hP D p))) : HH D := t0 + (i : ℕ) • hP D p
def Mn (X : Inst D L) (a b : HH D → ℤ) (p j : ℕ) (s : HH D) : ℝ :=
  ∑' e : ℕ, if Odd e then min ((a s : ℝ) / (p : ℝ) ^ e) (fill X b j (partner D p s e)) else 0
structure NumStar (D : D7) (L : SizeData₂ D) (K : Consts) (C31 C bo : ℝ) : Prop where

  hL2 : L2 D L.sc < goodU L.sc.delta1

  h3G : ((3 * Gp L.sc : ℕ) : ℝ) ≤ L.sc.x ^ (L.sc.eps / 4)
  hlx : 1 ≤ Real.log L.sc.x

  hGu : C31 * Real.log L.sc.x / L.sc.delta1 * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) ≤ L.sc.b'

  hc0 : c0num L ≤ 3 * L.sc.b'

  hkQ : ∀ p : ℕ, p.Prime → (p : ℝ) < L.sc.p0 D.R.k → (D.R.k : ℝ) * Qp L.sc p ≤ L.sc.b'

  hDII : ∀ p : ℕ, p.Prime →
    K.DII * ((N1 L.sc : ℝ) ^ 3 + (rG L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 2) * Real.logb p L.sc.a ≤ L.sc.b'
  hC3 : 3 ≤ C

  hCt : K.tII * (rG L.sc : ℝ) ≤ C
  hCD : 2 * (3 : ℝ) + 4 * K.tII + 160 * C31 + 7 ≤ C
  hCP : K.Pr1 * C31 ≤ C

  hN1 : K.kappaThresholdOne * (N1 L.sc : ℝ) ≤ C * Real.log L.sc.x

  hbo : ∀ p : ℕ, p.Prime → L.sc.p0 D.R.k ≤ (p : ℝ) → (p : ℝ) < L.sc.X' → ∀ n' : ℕ, n' ≤ D.R.n →
    K.Pr1 * (C31 * Real.log L.sc.x / L.sc.delta1) * (L.etaSz + cG L + Nm D) +
      K.kappaThresholdTwo * (Qp L.sc p * c6f K L p n' +
        (D.R.k : ℝ) * Qp L.sc p + (D.R.k : ℝ) * Real.logb p L.sc.a + cG L) +
      2 * (C31 * Real.log L.sc.x / L.sc.delta1) * cG L +
      40 * C31 * Real.log L.sc.x * (K.DI * (L.sc.x ^ (Scale.A / 2)) ^ 2 *
        ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) * Real.logb p L.sc.a) + 3 ≤ bo
end Formalism.MainNotions.AuxBlock8.Pf.St
end


