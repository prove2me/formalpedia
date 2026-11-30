-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitFL.PolyIn.comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:21:27.105955+00:00
-- url     : https://prove2.me/submissions/10dd6d6f-f3e3-4807-81f5-056c63c1a1c8

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]
namespace GlobalTheory.CompanionTheory.UnitFL
namespace PolyIn
theorem _root_.solution {n : ℕ} {Γ : Matrix (Fin n) (Fin n) E} {a b : GL (Fin n) E}
    (ha : PolyIn Γ a) (hb : PolyIn Γ b) : Commute a b := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  apply Units.ext
  show (a : Matrix (Fin n) (Fin n) E) * b = b * a
  rw [hp, hq, ← map_mul, ← map_mul, mul_comm]
end PolyIn
end GlobalTheory.CompanionTheory.UnitFL
