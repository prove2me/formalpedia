-- Prove2me | solution 1 for GlobalTheory.FinVac.exists_detAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:54.278319+00:00
-- url     : https://prove2.me/submissions/3ba1b4ee-35a6-4b5c-8cd6-2e3737319cd9

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphism
import Definitions.hex_c1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoFinitePlaceTruncationAdeleE
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_f1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplitStatement
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_74.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilVacuumFiniteSelfDualLatticeSplitting
import Theorems.hex_31.hex_b8.Thm_GlobalTheory_FinVac_mul_det_cut
import Theorems.hex_d2.hex_48.Thm_GlobalTheory_FinVac_cut_root
import Theorems.hex_4f.hex_49.Thm_GlobalTheory_FinVac_finUnit_cut
import Theorems.hex_f9.hex_f5.Thm_GlobalTheory_FinVac_char_fixed
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_08.hex_c6.Thm_GlobalTheory_GeoActCompare_TameConj_FinUnit_conj
import Theorems.hex_02.hex_c7.Thm_GlobalTheory_GeoActCompare_TameConj_FinUnit_mul
import Theorems.hex_4d.hex_1f.Thm_GlobalTheory_GeoActCompare_TameConj_cA_cA
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_VacInert_cA_cA
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory.VecInv GlobalTheory.GeoActCompare.TameConj
open GlobalTheory GlobalTheory.FinVac
variable {D : D7}
namespace GlobalTheory.FinVac
theorem _root_.solution (V : HSp D) (hη : ∃ η, IsEtaTilde D η) {χ : (AE D)ˣ →* Circle} {n : ℕ} (hχ : ResEta D χ n)
    {e b : AE D} (he : IsSplitIdem D e) (hb : b * b = b) (heb : e + cA D e = b) {k k₁ : GA D V} {x : (AE D)ˣ}
    (hx : FinUnit x) (hr : IsDetRoot V k x)
    (hk : Formalism.L2.Theta.mt V k₁ = b • Formalism.L2.Theta.mt V k + (1 - b) • (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D))) :
    ∃ u, IsDetAt e V k₁ u ∧ χ u = χ (cut b hb x) := by
  subst heb
  have hc : cA D e * cA D e = cA D e := by rw [← RingHom.map_mul, he.1]
  have hz : FinUnit (cut e he.1 (Units.map (cA D).toMonoidHom x) * cut (cA D e) hc x) :=
    FinUnit_mul (finUnit_cut _ (FinUnit_conj hx)) (finUnit_cut _ hx)
  obtain ⟨h2, h3⟩ := cut_root (cA D) Formalism.L2.Theta.cA_cA he.1 hc he.2.1 hb x (detAt e he.1 V k₁)
    (isDetAt_detAt e he.1 V k₁) (mul_det_cut hb (Formalism.L2.Theta.mt V k) (Formalism.L2.Theta.mt V k₁) hk) hr
  refine ⟨detAt e he.1 V k₁, isDetAt_detAt _ _ _ _, ?_⟩
  rw [h2, MonoidHom.map_mul, char_fixed V hη hχ hz h3, mul_one]
end GlobalTheory.FinVac
