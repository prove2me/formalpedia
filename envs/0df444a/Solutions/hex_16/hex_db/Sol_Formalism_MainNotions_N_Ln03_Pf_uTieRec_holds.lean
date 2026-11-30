-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.uTieRec_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:46:31.078328+00:00
-- url     : https://prove2.me/submissions/0dd83841-123b-4e94-b9a1-c4e8946e82f5

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec
import Theorems.hex_30.hex_8b.Thm_Formalism_MainNotions_N_Ln03_Pf_zpEquiv_apply_symm
import Theorems.hex_b8.hex_38.Thm_Formalism_MainNotions_N_Ln03_Pf_zpEquiv_valuation
import Theorems.hex_3c.hex_5a.Thm_Formalism_MainNotions_N_Ln03_Pf_norm_chiQ
import Theorems.hex_8e.hex_44.Thm_Formalism_MainNotions_N_Ln03_Pf_v_algebraMap_zp
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing Formalism.MainNotions.N.Ln03
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (D : D7) (HW : HWOf D.loc) : UTieRec D HW := by
  intro l _ K LL h _
  obtain ⟨g0, hg0⟩ := ((HW l).W K 1 LL h.2.2).resΓ_onto ((HW l).W K 1 LL h.2.2).gam
  have hres := ((HW l).W K 1 LL h.2.2).χΓ_res g0
  rw [hg0] at hres
  have hn : ‖((((D.loc l).PD K).χ g0 : ℚ_[l]ˣ) : ℚ_[l])‖ = 1 := by
    rw [(D.loc l).PD_χ]
    exact norm_chiQ (D.loc l) _
  set u : ℤ_[l]ˣ := PadicInt.mkUnits hn with hu
  have hu' : ((u : ℤ_[l]) : ℚ_[l]) = ((((D.loc l).PD K).χ g0 : ℚ_[l]ˣ) : ℚ_[l]) := PadicInt.mkUnits_eq hn
  have hχ : ((((HW l).W K 1 LL h.2.2).χΓ ((HW l).W K 1 LL h.2.2).gam : ↥(OL LL)) : ↥LL.1) =
      algebraMap ℤ_[l] ↥LL.1 (u : ℤ_[l]) := by
    rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] ↥LL.1, PadicInt.algebraMap_apply, hu']
    exact hres
  refine ⟨Units.map (zpEquiv ((D.loc l).PD_p K).symm).toRingHom.toMonoidHom u, ?_, ?_⟩
  · show (zpEquiv ((D.loc l).PD_p K).symm (u : ℤ_[l]) - 1).valuation = 1
    rw [← map_one (zpEquiv ((D.loc l).PD_p K).symm), ← map_sub, zpEquiv_valuation ((D.loc l).PD_p K)]
    have hg := ((HW l).W K 1 LL h.2.2).gam_gen
    rw [(HW l).W_s K 1 LL h.2.2] at hg
    change (D.loc l).v LL ((((HW l).W K 1 LL h.2.2).χΓ ((HW l).W K 1 LL h.2.2).gam : ↥(OL LL)) - 1) =
      ((1 : ℕ) : WithTop ℚ) at hg
    rw [hχ, ← map_one (algebraMap ℤ_[l] ↥LL.1), ← map_sub] at hg
    have hne : (u : ℤ_[l]) - 1 ≠ 0 := by
      intro h0
      rw [h0, map_zero, AddValuation.map_zero] at hg
      exact WithTop.top_ne_coe hg
    rw [v_algebraMap_zp (D.loc l) LL _ hne] at hg
    exact_mod_cast hg
  · apply Subtype.ext
    show ((algebraMap ℤ_[l] ↥(OL LL) (zpEquiv ((D.loc l).PD_p K)
      (zpEquiv ((D.loc l).PD_p K).symm (u : ℤ_[l])))) : ↥LL.1) = _
    rw [zpEquiv_apply_symm, hχ]
    rfl
end Formalism.MainNotions.N.Ln03.Pf
