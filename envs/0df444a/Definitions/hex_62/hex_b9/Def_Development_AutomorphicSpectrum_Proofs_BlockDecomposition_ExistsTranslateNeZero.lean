-- Prove2me | Definitions.hex_62.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTranslateNeZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTranslateNeZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:51:50.861239+00:00
-- url     : https://prove2.me/theorems/62b9ce13-390e-5ab4-95fa-76e7237dd2eb
-- title:
--   Exists Translate Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Translate Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsTranslateNeZero.lean

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_2c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitAdelicMatrixLocalComponentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun PositivityTheory.JacquetShalikaLocal
namespace GlobalTheory.CompanionTheory.SatakeBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def IsFix (π : CuspSub E a) (w : HeightOneSpectrum (𝓞 E)) (v : π.V) : Prop :=
  ∀ k ∈ KGL w a, π.locRep w k v = v
def sphSpan (π : CuspSub E a) (w : HeightOneSpectrum (𝓞 E)) : Submodule ℂ (Sm E a) :=
  Submodule.span ℂ {φ | ∃ (g : GL (Fin a) (w.adicCompletion E)) (v : π.V), IsFix π w v ∧ φ = (π.locRep w g v).1}
end GlobalTheory.CompanionTheory.SatakeBound
end


