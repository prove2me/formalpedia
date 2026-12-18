-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.isFlat_flatSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:00.256262+00:00
-- url     : https://prove2.me/submissions/fa504b85-d0c9-475a-82f2-4fea0dfc712b

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometryStatement
import Definitions.hex_2c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOneStatement
import Definitions.hex_3f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExactStatement
import Definitions.hex_d1.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalFunctionMatrixRelationStatement
import Definitions.hex_ba.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundaryStatement
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodsChangeOfEigenFrameStatement
import Definitions.hex_4c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocallyHolomorphicPeriodsFamilyStatement
import Definitions.hex_79.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHermitianPeriodLatticeBasisSameSignatureStatement
import Definitions.hex_6b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H0NeBotOfHorizontalFunctionStatement
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlat
import Theorems.hex_11.hex_65.Thm_GlobalTheory_ShFam_Hor_exists_generates
import Theorems.hex_8b.hex_5e.Thm_GlobalTheory_ShFam_Hor_horFn_horOf
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_FlatNorm_exists_generates
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_d0.hex_d7.Thm_GlobalTheory_T_H0_divOf_ne_bot_of_horFn
import Theorems.hex_6b.hex_93.Thm_GlobalTheory_T_exists_hermitianPeriodLatticeBasis_same_signature
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
  Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
namespace GlobalTheory.ShFam.Hor
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (fl : s.Flag) (k : s.Comp) (τ : D.what₂.Tau), IsFlat (fl.C k) (DV.tauEmb D τ) (flatSec s fl k τ) := by
  intro D A N j S κ s fl k τ
  have hσ : Formalism.L2.PjFree.GoodEmb κ.c κ.σ₀ := rfl
  obtain ⟨g, e, Fu, -⟩ := (s.unf κ.σ₀ hσ).1.2.2.2.2.2
  choose x hm hx using fun i : Fin Fu.n =>
    GlobalTheory.T.exists_hermitianPeriodLatticeBasis_same_signature _ A.H S.Dw (Fu.Di i) (DV.tauEmb D τ) (Fu.sig i)
  have hr : 1 ≤ S.Dw.p + S.Dw.q := by have := S.two_le; have := S.rank_eq; omega
  obtain ⟨h1, h2⟩ := GlobalTheory.T.H0_divOf_ne_bot_of_horFn _ A.H S.Dw κ.l _ κ.c _ _ s.T.Z κ.σ₀ _ κ.e (fl.C k) (DV.tauEmb D τ) _ (A.cm τ)
    (GlobalTheory.ShFam.Hor.horFn_horOf (Fu := Fu) s.T hσ hr κ.good hx)
  exact Classical.epsilon_spec (GlobalTheory.ShFam.Hor.exists_generates _ _ h1 h2)
end GlobalTheory.ShFam.Hor
