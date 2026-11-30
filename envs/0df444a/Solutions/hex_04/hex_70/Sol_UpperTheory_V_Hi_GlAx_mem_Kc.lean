-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.mem_Kc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:29:54.715255+00:00
-- url     : https://prove2.me/submissions/ba5f7cd0-ae39-4b69-ac4b-af053df98234

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_a9.hex_be.Thm_UpperTheory_V_Hi_GlAx_Bd_mono
import Theorems.hex_5c.hex_57.Thm_UpperTheory_V_Hi_GlAx_mem_KO
import Theorems.hex_cf.hex_5a.Thm_UpperTheory_V_Hi_GlAx_map_eq_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution {c : ℕ} {g : GL (Fin n) k} : g ∈ Kc k n c ↔ Bd c g ∧ Bd c g⁻¹ := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨(map_eq_one c h).1 hh, ?_⟩
    rw [← map_inv]
    exact (map_eq_one c _).1 (inv_mem hh)
  · rintro ⟨h1, h2⟩
    obtain ⟨h, rfl⟩ := mem_KO.2 ⟨h1.mono (by omega), h2.mono (by omega)⟩
    exact ⟨h, (map_eq_one c h).2 h1, rfl⟩
end UpperTheory.V.Hi.GlAx
