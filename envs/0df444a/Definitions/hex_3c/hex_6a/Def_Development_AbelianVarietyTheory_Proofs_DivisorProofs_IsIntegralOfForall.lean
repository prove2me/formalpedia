-- Prove2me | Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:25:59.873047+00:00
-- url     : https://prove2.me/theorems/3c6a03c2-9557-5128-ad17-9f3dbd0ab537
-- title:
--   Is Integral Of Forall
-- statement:
--   Definitions and structural lemmas for Is Integral Of Forall, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForall.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped Pointwise
namespace GlobalTheory.IntegralFractionLift
section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω)
abbrev below (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω) :
    ValuationSubring L := V.comap (algebraMap L Ω)
theorem mem_of_isIntegral {x : Ω} (hx : IsIntegral (below L V) x) : x ∈ V := by
  let f : below L V →+* V := ((algebraMap L Ω).comp (below L V).subtype).codRestrict V fun a => a.2
  have h : IsIntegral V x := IsIntegral.map_of_comp_eq f (RingHom.id Ω) (by ext; rfl) hx
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact y.2
end
section
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω)
def centre (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω) :
    Ideal (integralClosure (below L V) Ω) :=
  (IsLocalRing.maximalIdeal V).comap
    ((integralClosure (below L V) Ω).val.toRingHom.codRestrict V fun b => mem_of_isIntegral V b.2)
end
end GlobalTheory.IntegralFractionLift


