-- Prove2me | solution 1 for GlobalTheory.ColPeriod.valuation_le_one_of_mem_Zmu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:45:38.018312+00:00
-- url     : https://prove2.me/submissions/753a20e3-f760-457b-9b3f-ffdc57142a07

import Mathlib
import Definitions.hex_76.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeFactsAt
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator (FnModAt FnMod facTop facPen Zmu)
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (StdOver IsFrames)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (jetSum RatIdx)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat InDeg HAt LatWithBasis)
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {a b : ℕ} {P : HeightOneSpectrum (𝓞 E)}
  {N : Submodule (𝓞 E) (Sp E a)} {N' : Submodule (𝓞 E) (Sp E b)} {f : Sp E a ≃ₗ[E] Sp E a} {f' : Sp E b ≃ₗ[E] Sp E b}
namespace GlobalTheory.ColPeriod
theorem _root_.solution [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {g : ℕ} (hg : g.Prime) {x : K}
    (hx : x ∈ Zmu K g) : w.valuation K x ≤ 1 := by
  have h1 : IsIntegral ℤ x := by
    refine (Algebra.adjoin_le (S := integralClosure ℤ K) fun ζ hζ => ?_) hx
    have h2 : 0 < g * (g - 1) := Nat.mul_pos hg.pos (by have := hg.two_le; omega)
    exact IsIntegral.of_pow h2 (by rw [show ζ ^ (g * (g - 1)) = 1 from hζ]; exact isIntegral_one)
  exact w.valuation_le_one (K := K) ⟨x, h1⟩
end GlobalTheory.ColPeriod
