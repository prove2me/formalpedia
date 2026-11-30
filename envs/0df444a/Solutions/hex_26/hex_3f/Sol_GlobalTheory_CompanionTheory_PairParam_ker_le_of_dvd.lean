-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairParam.ker_le_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:47:54.443481+00:00
-- url     : https://prove2.me/submissions/4cc3ac79-7ea9-496f-b558-67290c243484

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant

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
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.PairParam
theorem _root_.solution (f : Module.End K V) {P p : K[X]} (h : P ∣ p) :
    LinearMap.ker (aeval f P) ≤ LinearMap.ker (aeval f p) := by
  obtain ⟨c, rfl⟩ := h
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [mul_comm, map_mul, Module.End.mul_apply, hx, map_zero]
end GlobalTheory.CompanionTheory.PairParam
