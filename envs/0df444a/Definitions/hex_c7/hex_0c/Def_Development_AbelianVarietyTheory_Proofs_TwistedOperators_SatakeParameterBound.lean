-- Prove2me | Definitions.hex_c7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterBound
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:35:54.39282+00:00
-- url     : https://prove2.me/theorems/c70c6659-3e7e-5069-abb8-db0a8e585b82
-- title:
--   Satake Parameter Bound
-- statement:
--   Definitions and structural lemmas for Satake Parameter Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeParameterBound.lean

import Mathlib
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGLStatement
import Definitions.hex_9e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowDvdOfHermMatEq
import Definitions.hex_72.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisable
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeActsByScalarCommutative
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b8.hex_2c.Thm_GlobalTheory_LFun_HeckeScalar_orbitMap_permRep
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LFun.HeckeScalar
namespace GlobalTheory.LFun.IsoBound
section General
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : Representation ℂ G H}
  {K : Subgroup G} {x : H}
def gen (hx : x ∈ fixed ρ K) : Representation ℂ G (LinearMap.range (orbitMap ρ K x)) :=
  sub ρ _ (by
    rintro g _ ⟨φ, rfl⟩
    exact ⟨_, orbitMap_permRep hx g φ⟩)
end General
end GlobalTheory.LFun.IsoBound
end


