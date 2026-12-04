-- Prove2me | Definitions.hex_24.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryPairPullbackLatticesTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryPairPullbackLatticesTranslates
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T11:08:01.484014+00:00
-- url     : https://prove2.me/theorems/24a54564-a9ae-59c8-b004-fd5b9b818b77
-- title:
--   Unitary Pair Pullback Lattices Translates
-- statement:
--   Definitions and structural lemmas for Unitary Pair Pullback Lattices Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryPairPullbackLatticesTranslates.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_b0.hex_08.Thm_Formalism_L2_KerInert_ie_tPull_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
namespace GlobalTheory.MomPull
variable {D : D7} {N N' : ℕ}
def tPullL (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (γ : Matrix (Fin N) (Fin N) D.host.E)
    (γ' : Matrix (Fin N') (Fin N') D.host.E) : VC D N N' →ₗ[ℂ] VC D N N' where
  toFun := Formalism.L2.KerInert.tPull D (tor0 D cc δ) γ γ'
  map_add' := Formalism.L2.KerInert.ie_tPull_add cc δ γ γ'
  map_smul' := Formalism.L2.KerInert.ie_tPull_smul cc δ γ γ'
end GlobalTheory.MomPull


