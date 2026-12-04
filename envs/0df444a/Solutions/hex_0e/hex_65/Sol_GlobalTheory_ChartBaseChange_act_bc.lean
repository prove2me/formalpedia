-- Prove2me | solution 1 for GlobalTheory.ChartBaseChange.act_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:53:18.107075+00:00
-- url     : https://prove2.me/submissions/7382a47d-a5ec-4a27-a568-558fce1b5e88

import Mathlib
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_5c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullbackStatement
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupJetsChart
import Theorems.hex_53.hex_4a.Thm_GlobalTheory_ChartBaseChange_subst_sq
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_ChartBaseChange_pb_ext
import Theorems.hex_ad.hex_d5.Thm_GlobalTheory_ChartBaseChange_left_sq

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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartBaseChange
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {V V' : Type} [CommRing V] [CommRing V']
variable (φ : V →+* V') (G : Over (Sp V)) [GrpObj G] (G' : Over (Sp V')) [GrpObj G'] (Fm : G'.left ⟶ G.left)
  (hP : IsGrpPullback G' G (spMap φ) Fm)
variable {d : ℕ} (z : GlobalTheory.PowGerm.JetPts G (Fin 1 × Fin d)) (z' : GlobalTheory.PowGerm.JetPts G' (Fin 1 × Fin d))
  (hz : ∀ m, (z' m).left ≫ Fm = spMap (jetCoef φ (Fin 1 × Fin d) m) ≫ (z m).left)
include hP hz
namespace GlobalTheory.ChartBaseChange
theorem _root_.solution (m : ℕ) (α : G ⟶ G) (α' : G' ⟶ G') (hα : α'.left ≫ Fm = Fm ≫ α.left)
    (F : Fin d → PS V 1 d) (hF : ∀ j, MvPowerSeries.constantCoeff (F j) = 0)
    (F' : Fin d → PS V' 1 d) (hF' : ∀ j, MvPowerSeries.constantCoeff (F' j) = 0)
    (e : ∀ j, F' j = MvPowerSeries.map φ (F j))
    (hl : z m ≫ α =
      Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (F p.2)) ≫ z m) :
    toAlg (z' m) ≫ α' = algOverHom (substJ m F' hF') ≫ toAlg (z' m) := by
  apply pb_ext φ G G' Fm hP
  refine Eq.trans ?_ (left_sq φ G G' Fm z z' hz m _ _ (subst_sq φ 0 m F hF F' hF' e)).symm
  rw [← hl]
  change ((z' m).left ≫ α'.left) ≫ Fm = spMap _ ≫ (z m).left ≫ α.left
  rw [Category.assoc, hα, ← Category.assoc, hz, Category.assoc]
end GlobalTheory.ChartBaseChange
