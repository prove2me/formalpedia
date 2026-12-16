-- Prove2me | solution 1 for GlobalTheory.T.exists_cuspForm_four_clauses_explicitConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:38:34.055948+00:00
-- url     : https://prove2.me/submissions/e71d69f5-4ec8-461a-81ac-a5167967c443

import Mathlib
import Definitions.hex_4f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsCuspFormFourClausesExplicitConstant
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsCuspFormFourClausesExplicitConstantStatement
import Theorems.hex_05.hex_19.Thm_GlobalTheory_EtaAn_exists_form_four_clauses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (DF q : ℕ) (R0 P tableLineDegreeTwo : ℝ), RunOK D.host.E D.R.r DF q R0 D.R.m → (∀ j, InR D j → p16 D.host.E D.R.r q D.R.m 5 (max 1 (Fintype.card (T.U j T.σ₀).Comp) * 5 ^ (8 * I2.PT.f D.host.E * D.R.r ^ 2)) ≤ min P tableLineDegreeTwo) → 0 ≤ P → ETEx h P (EtArch h (I2.th (E := D.host.E) q R0) tableLineDegreeTwo) := by
  first | exact @GlobalTheory.EtaAn.exists_form_four_clauses | exact GlobalTheory.EtaAn.exists_form_four_clauses | (intros; apply GlobalTheory.EtaAn.exists_form_four_clauses <;> assumption)
end _root_.GlobalTheory.T
