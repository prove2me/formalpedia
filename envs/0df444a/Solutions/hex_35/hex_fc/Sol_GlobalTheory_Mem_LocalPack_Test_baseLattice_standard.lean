-- Prove2me | solution 1 for GlobalTheory.Mem.LocalPack.Test.baseLattice_standard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:19:56.050814+00:00
-- url     : https://prove2.me/submissions/81148576-1d68-47bc-ac28-72e02d03d39d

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
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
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
theorem _root_.solution {D : D7} {Gt : GatTies D} {c : LatCmp D} (G : AllTies D Gt c) :
    ∃ B : GL (Fin D.R.k) D.host.E, Cmp.StdB D B ∧
      ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
        (w' : HeightOneSpectrum (𝓞 D.host.F)) (h : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal)
        (t : Fin D.R.k → w'.adicCompletion D.host.F),
        (∃ x ∈ Formalism.L2.Herm.locL w' (G.herm.lev0 u).Lb, ∀ a, ((G.herm.g u w hg).spl w' h (x a)).1 = t a) ↔
          ∀ a, (((bc (((RingHom.fst _ _).comp ((G.herm.g u w hg).spl w' h).toRingHom).comp
            (inclE (F := D.host.F) (w'.adicCompletion D.host.F))) B)⁻¹ : GL (Fin D.R.k) (w'.adicCompletion D.host.F)) :
              Matrix (Fin D.R.k) (Fin D.R.k) (w'.adicCompletion D.host.F)).mulVec t a ∈
                w'.adicCompletionIntegers D.host.F := by
  refine ⟨G.cmp.B, G.cmp.B_std, fun u w hg w' h t => ?_⟩
  rw [← G.cmp.fr_B u w hg w' h]
  exact (G.herm.g u w hg).fr_lat w' h t
end GlobalTheory.Mem.LocalPack.Test
