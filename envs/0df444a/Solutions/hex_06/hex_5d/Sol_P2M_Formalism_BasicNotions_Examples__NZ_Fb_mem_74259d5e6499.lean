-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_Fb_mem_74259d5e6499
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:44:27.583945+00:00
-- url     : https://prove2.me/submissions/3a7c3513-9353-4ae1-8fd2-4581a3db2817

import Definitions.hex_23.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevJ
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Definitions.hex_8a.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevK
import Theorems.hex_bd.hex_0f.Thm_Formalism_MainNotions_G_Inhab_mem_funMod
import Theorems.hex_4a.hex_78.Thm_P2M_Formalism_BasicNotions_Examples__NZ_valE_mem_578b3b54bd6f
import Theorems.hex_37.hex_3d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_valE_smul_c0f404314587


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0) (C : Type) [Fintype C] [DecidableEq C]
variable (v0 : Fin P.nV)
include v0
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (c : C) : Fb P hp C c ∈ (gatC P hp C).M := by
  classical
  intro c' _
  refine (Formalism.MainNotions.G.Inhab.mem_funMod (levB P hp) P.HtupW (Fb P hp C c c')).mpr ⟨fun L hL => ?_, fun L hL => ?_,
    fun γ L => ?_⟩
  · unfold Fb; split_ifs
    · exact valE_mem P hp L hL
    · exact Submodule.zero_mem _
  · unfold Fb; split_ifs
    · unfold valE; rw [dif_neg hL]
    · rfl
  · unfold Fb; split_ifs
    · exact valE_smul P hp v0 γ L
    · rw [map_zero, smul_zero]
end Formalism.BasicNotions.Examples₂.NZ
