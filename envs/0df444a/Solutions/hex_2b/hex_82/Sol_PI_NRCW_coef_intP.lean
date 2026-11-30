-- Prove2me | solution 1 for PI.NRCW.coef_intP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:23.899696+00:00
-- url     : https://prove2.me/submissions/fd5b5ea1-897d-4e9a-b4fb-c098ec09df0d

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Theorems.hex_8a.hex_46.Thm_PI_NRCW_mul_not_mem_P
import Theorems.hex_9b.hex_88.Thm_PI_NRCW_mem_LP
import Theorems.hex_a6.hex_4f.Thm_PI_NRCW_smul_eq_E
import Theorems.hex_f7.hex_e1.Thm_P2M_PI_NRCW_mem_localization_of_mem__a2ef927816e0
import Theorems.hex_09.hex_50.Thm_PI_NRCW_coefX_of_mem_spanO
import Theorems.hex_a2.hex_58.Thm_PI_NRCW_fixedConv_at
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_45.hex_dd.Thm_PI_NRCW_coefX_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (P : HeightOneSpectrum (𝓞 D.host.E))
namespace PI.NRCW
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {T : D.host.E} {G : LFlag (VS D) D.R.rS T}
    (hC : IsFixedConv Λ (gS D) G) (hP : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal) {w : (VS D).V}
    (hw : w ∈ LP P Λ) (hwX : w ∈ G.fl.X) (a : Fin D.R.rS) : IntP P (G.fl.coefX w a) := by
  obtain ⟨s, hs, hsw⟩ := (mem_LP P).mp hw
  have hsX : s • w ∈ G.fl.X := by rw [smul_eq_E]; exact Submodule.smul_mem _ _ hwX
  have h1 : s • w ∈ LP P (XLam Λ G) := mem_localization_of_mem₃ P (by rw [XLam, Submodule.mem_inf]; exact ⟨hsw, hsX⟩)
  rw [fixedConv_at P hC hP] at h1
  obtain ⟨t, ht, h2⟩ := (mem_LP P).mp h1
  obtain ⟨-, h3⟩ := coefX_of_mem_spanO G.fl h2
  obtain ⟨o, ho⟩ := h3 a
  refine ⟨t * s, mul_not_mem_P P ht hs, o, ?_⟩
  rw [smul_eq_E, smul_eq_E, coefX_smul _ (Submodule.smul_mem _ _ hwX), coefX_smul _ hwX] at ho
  have e2 : algebraMap (𝓞 D.host.E) D.host.E o = (o : D.host.E) := rfl
  rw [← e2, ho]
  push_cast
  ring
end PI.NRCW
