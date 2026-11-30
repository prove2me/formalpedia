-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg.isHom_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:27:43.600411+00:00
-- url     : https://prove2.me/submissions/ddf27b9f-69e0-4fd5-8242-ab153ad133bb

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
import Definitions.hex_f6.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LmuNumNonneg
import Definitions.hex_db.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEqStatement
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LieSubDegreeBoundByDualStatement
import Definitions.hex_5e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeSumEigenSubDegreesStatement
import Definitions.hex_6f.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExistsStatement
import Definitions.hex_e7.hex_69.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenFlagSlopeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg
namespace GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg
theorem _root_.solution {K : Type} [Field K] {C : ACurve K} {p : ℕ} {O : Type} [CommRing O] [StarRing O]
    {d : ℕ} (D : ConjData C p O d) (a : O) : IsHom C D.lie D.lie (endAct D.ρ a) := by
  intro i x hx
  obtain ⟨y, hy, rfl⟩ := (D.hodge.2.2.2.2 i x).1 hx
  have h2 : (D.ρH a y).1 ∈ D.lie i :=
    (D.hodge.2.2.2.2 i _).2 ⟨_, D.ρH_hom a i y hy, rfl⟩
  rw [D.ρH_fst] at h2
  simpa [endAct] using h2
end GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg
