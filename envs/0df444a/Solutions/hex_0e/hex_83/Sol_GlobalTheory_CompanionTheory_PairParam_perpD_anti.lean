-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairParam.perpD_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:16.865314+00:00
-- url     : https://prove2.me/submissions/6416145a-bea5-49c9-b186-59114d8c568b

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
import Theorems.hex_7f.hex_12.Thm_GlobalTheory_CompanionTheory_PairParam_perp_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam
open PositivityTheory.Rg.BcB.D4
namespace GlobalTheory.CompanionTheory.PairParam
theorem _root_.solution {K : Type} [Field K] {n : ℕ} (σ : K →+* K) (d : GL (Fin n) K) {W W' : Submodule K (Fin n → K)}
    (h : W ≤ W') : perpD σ d W' ≤ perpD σ d W :=
  Submodule.map_mono (perp_anti σ h)
end GlobalTheory.CompanionTheory.PairParam
