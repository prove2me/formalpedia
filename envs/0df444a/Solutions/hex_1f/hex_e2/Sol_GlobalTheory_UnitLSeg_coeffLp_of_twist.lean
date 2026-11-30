-- Prove2me | solution 1 for GlobalTheory.UnitLSeg.coeffLp_of_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:42.510003+00:00
-- url     : https://prove2.me/submissions/d5464650-3a47-4498-bdb7-fa1a8d901b8f

import Mathlib
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrableStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Definitions.hex_eb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySegmentOfCentralUnit
import Theorems.hex_56.hex_75.Thm_GlobalTheory_UnitLSeg_stab_le
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.UnitLSeg
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.UnitLSeg
theorem _root_.solution {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {p : ℝ}
    {π : Representation ℂ (GL (Fin N) k) V} {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) (hu : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (h : CoeffLp p (twist π (detChar (Fin N) χ))) : CoeffLp p π := by
  intro _ _ μ hμ v l hl
  have ho : IsOpen ((stabForm (twist π (detChar (Fin N) χ)) l : Subgroup (GL (Fin N) k)) : Set (GL (Fin N) k)) :=
    Subgroup.isOpen_mono (stab_le π χ l) (IsOpen.inter hl (hχ.detChar (n := Fin N)))
  obtain ⟨F, hF, hm⟩ := h μ hμ v l ho
  refine ⟨F, fun g => ?_, hm⟩
  rw [hF, twist_apply, map_smul, norm_smul, detChar_apply, hu, one_mul]
end GlobalTheory.UnitLSeg
