-- Prove2me | Definitions.hex_d7.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRatCentTwConj
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRatCentTwConj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:03:42.550811+00:00
-- url     : https://prove2.me/theorems/d7b7f0af-8e3c-5047-93cf-625ee6c11c85
-- title:
--   Mem Rat Cent Tw Conj
-- statement:
--   Definitions and structural lemmas for Mem Rat Cent Tw Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemRatCentTwConj.lean

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Theorems.hex_84.hex_2a.Thm_PositivityTheory_Rg_Tf_Loc_mem_twCent
import Theorems.hex_de.hex_af.Thm_PositivityTheory_Rg_Tf_Loc_twConj_mul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (quotIntegral IsQuotNormaliser twConj twConj_mul_left mem_twCent)
namespace GlobalTheory.CompanionTheory.OrbInv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.CompanionTheory.OrbInv
end


