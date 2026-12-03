-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.GlobalTheory.lat_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:06:45.108487+00:00
-- url     : https://prove2.me/submissions/2abc589d-95a2-4296-a465-2daab83b04f6

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_b3.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstNormRealNonneg
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_30.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCBlk
import Theorems.hex_4f.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_eLat_facts
import Theorems.hex_36.hex_21.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_eT_mp
import Theorems.hex_36.hex_18.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_latV_eq
import Theorems.hex_22.hex_20.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_prod_dlB_eq_covolume
import Theorems.hex_02.hex_d4.Thm_Formalism_FourierDecayAlt_P_Cx2_eLat_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC Formalism.FourierDecayAlt.P.PBC.GlobalTheory
open Formalism.FourierDecayAlt Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBC.GlobalTheory
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hg : 0 < S.g) (hU : S6.Unram E) (b s : ℕ) :
    ∃ (_ : DiscreteTopology (PBC.latV S (J.LaB E S.g S.G.r b s)))
      (_ : IsZLattice ℝ (PBC.latV S (J.LaB E S.g S.G.r b s))),
      ZLattice.covolume (PBC.latV S (J.LaB E S.g S.G.r b s)) = ∏ _v : Fin S.f, KB.dlB S b s := by
  have hL := latV_eq S (S6.perLat E S.g (S6.nuBlock S.G.r b s) s)
  obtain ⟨hd, hz⟩ := eLat_facts (E := E) S.g hg (S6.nuBlock S.G.r b s) s
  rw [show J.LaB E S.g S.G.r b s = (S6.perLat E S.g (S6.nuBlock S.G.r b s) s).toAddSubgroup from rfl, hL,
    prod_dlB_eq_covolume S hg hU b s]
  haveI := hd
  haveI := hz
  have hd' : DiscreteTopology (ZLattice.comap ℝ (J.eLat E (S6.perLat E S.g (S6.nuBlock S.G.r b s) s) 1)
      (eT S).toLinearEquiv.toLinearMap) :=
    ZLattice.comap_discreteTopology _ _ (eT S).continuous (eT S).injective
  haveI := hd'
  have hz' : IsZLattice ℝ (ZLattice.comap ℝ (J.eLat E (S6.perLat E S.g (S6.nuBlock S.G.r b s) s) 1)
      (eT S).toLinearEquiv.toLinearMap) := inferInstance
  exact ⟨hd', hz', ZLattice.covolume_comap _ _ _ (eT_mp S)⟩
end Formalism.FourierDecayAlt.P.PBC.GlobalTheory
