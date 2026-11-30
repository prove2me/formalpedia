-- Prove2me | Definitions.hex_f9.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SameGenusFixPushIff
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SameGenusFixPushIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:58:24.945285+00:00
-- url     : https://prove2.me/theorems/f9f472b8-91f9-501c-9273-723d75adffd7
-- title:
--   Same Genus Fix Push Iff
-- statement:
--   Definitions and structural lemmas for Same Genus Fix Push Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SameGenusFixPushIff.lean

import Definitions.hex_f7.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DualEquivSymmApply
import Theorems.hex_a7.hex_43.Thm_Formalism_L2_SG_Pf_OrthogonalComplementGenusMass_extId_restr
import Theorems.hex_76.hex_27.Thm_Formalism_L2_SG_Pf_OrthogonalComplementGenusMass_gmap_extId_push
import Theorems.hex_2e.hex_96.Thm_Formalism_L2_SG_Pf_OrthogonalComplementGenusMass_gmap_push
import Theorems.hex_55.hex_76.Thm_Formalism_L2_SG_Pf_OrthogonalComplementGenusMass_push_injective
import Theorems.hex_a7.hex_e7.Thm_Formalism_L2_SG_Pf_OrthogonalComplementGenusMass_restr_extId
import Theorems.hex_d2.hex_9c.Thm_Formalism_L2_SG_Pf_OrthogonalComplementGenusMass_restr_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
namespace Formalism.L2.SG.Pf.OrthogonalComplementGenusMass
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] {h : V →ₗ⋆[K] V →ₗ[K] K} {U : Submodule K V}
def stabEquivW (hs : h.IsSymm) (hc : IsCompl U (orthK h U)) (N : Submodule (𝓞 K) ↥(orthK h U)) :
    stabFix h U (push (orthK h U) N) ≃ Formalism.ThetaLiftIndependence.autL (formOn h (orthK h U)) N where
  toFun g := ⟨restr g.2.1, restr_mem g.2.1, push_injective _ (by rw [← gmap_push g.2.1]; exact g.2.2)⟩
  invFun g := ⟨extId hc g.1, extId_mem hs hc g.2.1, by rw [gmap_extId_push hs hc g.2.1, g.2.2]⟩
  left_inv g := Subtype.ext (extId_restr hc g.2.1)
  right_inv g := Subtype.ext (restr_extId hs hc g.2.1)
end Formalism.L2.SG.Pf.OrthogonalComplementGenusMass


