-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.lGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:33:23.262605+00:00
-- url     : https://prove2.me/submissions/3037027b-d2d1-4a8c-89e0-3a0c71c42c61

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_94.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenA
import Definitions.hex_31.hex_8b.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsCellFunctional
import Definitions.hex_3c.hex_81.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoKO
import Definitions.hex_b1.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_FixedNeBotOfEquiv
import Theorems.hex_78.hex_d1.Thm_P2M_DiscreteGroups_sglob_DzType_fixed_ne_bot_of_equiv__737004eb4b3d
import Theorems.hex_e3.hex_2b.Thm_DiscreteGroups_sglob_DzType_lowS_one
import Theorems.hex_b2.hex_4f.Thm_DiscreteGroups_sglob_DzType_lowS_KO
import Theorems.hex_a5.hex_e8.Thm_DiscreteGroups_sglob_DzType_lowS_upper
import Theorems.hex_b2.hex_b3.Thm_DiscreteGroups_sglob_DzType_lowS_diag
import Theorems.hex_7d.hex_dc.Thm_DiscreteGroups_sglob_DzType_psi_of_lifts
import Theorems.hex_88.hex_37.Thm_DiscreteGroups_sglob_DzType_cellVec_fixed
import Theorems.hex_ee.hex_d1.Thm_DiscreteGroups_sglob_DzType_exists_cell_functional
import Theorems.hex_c7.hex_82.Thm_DiscreteGroups_sglob_DzType_genA
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_SmGL_IrrRep_nonempty_equiv_rep
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution : LGen := by
  intro H E _ _ w g _ i hi ψ₀ _ ψ hψc hL m
  obtain ⟨hirr, hsph, hcen⟩ := genA H (w.adicCompletion E) m
  let τ₀ : IrrRep (GL (Fin m) (w.adicCompletion E)) :=
    ⟨PS (w.adicCompletion E) m, psOne (w.adicCompletion E) m, isSmooth_parInd _ _, hirr⟩
  refine ⟨τ₀, 1, ?_, hcen, ?_⟩
  · obtain ⟨φ⟩ := IrrRep.nonempty_equiv_rep τ₀
    exact fixed_ne_bot_of_equiv' φ.symm hsph
  · obtain ⟨l, hl, hlv⟩ := exists_cell_functional (lowS_one i hi m) (lowS_KO i hi m) (lowS_upper i hi m)
      (lowS_diag i hi m) ψ hψc (psi_of_lifts i hi hL)
    exact ⟨l, cellVec (lowS_one i hi m) (lowS_diag i hi m), hl, hlv, fun x hx =>
      cellVec_fixed (lowS_one i hi m) (lowS_diag i hi m) ⟨x, hx, rfl⟩⟩
end DiscreteGroups.sglob.DzType
