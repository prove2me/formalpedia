-- Prove2me | Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:10.987159+00:00
-- url     : https://prove2.me/theorems/9c9e7376-8632-5897-aa87-102e848e60c4
-- title:
--   Iterated Deriv Scale
-- statement:
--   Definitions and structural lemmas for Iterated Deriv Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivScale.lean

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
noncomputable section
open MeasureTheory Filter Topology
namespace GlobalTheory.PsCo.PcdSFB
def diag_int_map {ι : Type} [Fintype ι] (d : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun x => (d x • LinearMap.id : ℂ →ₗ[ℂ] ℂ).comp (LinearMap.proj x)
end GlobalTheory.PsCo.PcdSFB
end
end
section
noncomputable section
open MeasureTheory Filter Topology
open GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc3
open scoped ContDiff
namespace GlobalTheory.PsCo.PcdSFB
end GlobalTheory.PsCo.PcdSFB
end
end
section
namespace GlobalTheory.PsCo.Pcd
end GlobalTheory.PsCo.Pcd
end


