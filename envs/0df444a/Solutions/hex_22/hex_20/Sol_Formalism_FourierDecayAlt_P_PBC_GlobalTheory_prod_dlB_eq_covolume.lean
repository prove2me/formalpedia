-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.GlobalTheory.prod_dlB_eq_covolume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:29.440927+00:00
-- url     : https://prove2.me/submissions/644c2463-db55-4e9f-aa55-16c3be13c1eb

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
import Theorems.hex_37.hex_10.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_f_eq_deg
import Theorems.hex_37.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx2_rd_pos
import Theorems.hex_48.hex_ba.Thm_Formalism_FourierDecayAlt_P_Jx3_rd_pos
import Theorems.hex_a8.hex_50.Thm_Formalism_FourierDecayAlt_P_Jx4_rd_pos
import Theorems.hex_36.hex_32.Thm_Formalism_FourierDecayAlt_P_Jx7_rd_pos
import Theorems.hex_6e.hex_23.Thm_Formalism_FourierDecayAlt_P_S6x2_rd_pos
import Theorems.hex_a0.hex_e0.Thm_Formalism_FourierDecayAlt_P_unipotent_dual_lattice_covolume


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
    ∏ _v : Fin S.f, KB.dlB S b s =
      ZLattice.covolume (J.eLat E (S6.perLat E S.g (S6.nuBlock S.G.r b s) s) 1) := by
  rw [Formalism.FourierDecayAlt.P.unipotent_dual_lattice_covolume E hU S.g _ s hg]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, f_eq_deg S]
  unfold KB.dlB D.deG
  have hrd := Formalism.FourierDecayAlt.P.Jx4.rd_pos E
  have hg' : (0 : ℝ) < (S.g : ℝ) := by exact_mod_cast hg
  have e : S6.rd E ^ (2 * S6.nuBlock (S.G.r : ℤ) (b : ℤ) (s : ℤ)) / (2 / (S6.rd E * (S.g : ℝ) ^ 3)) =
      S6.rd E ^ (2 * S6.nuBlock (S.G.r : ℤ) (b : ℤ) (s : ℤ)) * (S6.rd E / 2) * (S.g : ℝ) ^ 3 := by
    field_simp
  rw [e, mul_pow, mul_pow, ← zpow_natCast, ← zpow_mul, ← pow_mul]
end Formalism.FourierDecayAlt.P.PBC.GlobalTheory
