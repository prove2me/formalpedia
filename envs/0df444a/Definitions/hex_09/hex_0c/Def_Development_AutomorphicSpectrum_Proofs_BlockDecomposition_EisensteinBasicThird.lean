-- Prove2me | Definitions.hex_09.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicThird
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:17.619651+00:00
-- url     : https://prove2.me/theorems/090c08a1-95a7-500c-b0df-7551ffcf9a34
-- title:
--   Eisenstein Basic Third
-- statement:
--   Definitions and structural lemmas for Eisenstein Basic Third, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicThird.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_35.hex_8f.Thm_GroundTheory_Automorphic_Reduction_finAt_mul
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul
import Theorems.hex_54.hex_e1.Thm_GroundTheory_Automorphic_Reduction_isCompact_maxCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open Ad3 Ad3.R
open GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact finAt_mul infAt_mul finAt_one infAt_one)
open GroundTheory.Automorphic.GLnLocal (integralGL)
namespace GlobalTheory.CompanionTheory.RSCompact
abbrev KV (v : Pl) : Type := integralGL (Qv v) 2
instance compactSpace_KV (v : Pl) : CompactSpace (KV v) :=
  isCompact_iff_compactSpace.1 (GLnLocal.isCompact_integralGL (Qv v) 2)
instance compactSpace_KA : CompactSpace KA :=
  isCompact_iff_compactSpace.1 Reduction.isCompact_maxCompact
instance secondCountable_KV (v : Pl) : SecondCountableTopology (KV v) :=
  TopologicalSpace.Subtype.secondCountableTopology _
def proj (S : Finset Pl) : KA →* ∀ v : S, KV v.1 where
  toFun κ v := ⟨finAt v.1 κ.1, κ.2.2 v.1⟩
  map_one' := by
    funext v
    exact Subtype.ext (finAt_one v.1)
  map_mul' a b := by
    funext v
    exact Subtype.ext (finAt_mul v.1 a.1 b.1)
end GlobalTheory.CompanionTheory.RSCompact
end


