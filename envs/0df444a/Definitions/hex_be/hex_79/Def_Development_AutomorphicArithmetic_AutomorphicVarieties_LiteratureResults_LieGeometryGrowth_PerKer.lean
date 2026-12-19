-- Prove2me | Definitions.hex_be.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PerKer
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PerKer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:46:16.550908+00:00
-- url     : https://prove2.me/theorems/be7944f5-3a7c-5439-b61d-34b4ae099191
-- title:
--   Per Ker
-- statement:
--   Definitions and structural lemmas for Per Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PerKer.lean

import Definitions.hex_9e.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_FNonneg
import Definitions.hex_b1.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRhamInj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Dr NumberField GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
namespace UpperTheory.V.Lit.Geo
section
variable {Γ M N : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
end
section
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}
  (G : Dr.Geo Γ V S d)
end
end UpperTheory.V.Lit.Geo


