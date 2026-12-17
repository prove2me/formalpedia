-- Prove2me | solution 1 for GlobalTheory.Mem.LocalPack.Test.exists_embedding_of_ringTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:50.799825+00:00
-- url     : https://prove2.me/submissions/39000428-1311-4b60-bac1-402d953b173a

import Mathlib
import Definitions.hex_7c.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TieEmbeddingCastLevelTie
import Definitions.hex_42.hex_a0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieAll
import Definitions.hex_46.hex_fa.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieFin
import Definitions.hex_9e.hex_81.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_GTiedFOfIsRecCEv
import Definitions.hex_64.hex_30.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsiC
import Definitions.hex_aa.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_BlockRationalityField
import Definitions.hex_11.hex_92.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BlockRatReal
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Definitions.hex_c7.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_ColSpanMulUnit
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroOfSetting
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AddCharIsIntegral
import Definitions.hex_66.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsEmbeddingOfRingTie
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_35.hex_05.Thm_Formalism_L2_G_embRec_int
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_66.hex_67.Thm_PI_UnitaryGroupMassFormula_UJClassMass_resChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LocalPack GlobalTheory.Mem.LocalPack.Test
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.LocalPack.Test
theorem _root_.solution {D : D7} {u : D.what₂.Word} {w : D.what₂.places.Pl}
    {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {v : Fin (D.gat u w hg).P.nV} (h : RingTie D u w hg v) :
    ∃ e : D.what₂.LL →+* (D.gat u w hg).Kf, ∀ x, (0 : WithTop ℤ) ≤ D.what₂.places.val w x ↔
      e x ∈ Set.range (algebraMap (D.gat u w hg).O (D.gat u w hg).Kf) := by
  obtain ⟨eW, eQ, eO, eK, -, hOK, -, -, -⟩ := h
  refine ⟨eK.toRingHom.comp (embRec D w _), fun x => (embRec_int D w ((D.gat u w hg).P.n' v) x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    exact ⟨eO y, by rw [← hOK, hy]; rfl⟩
  · rintro ⟨y, hy⟩
    refine ⟨eO.symm y, eK.injective ?_⟩
    rw [hOK, RingEquiv.apply_symm_apply, hy]
    rfl
end GlobalTheory.Mem.LocalPack.Test
