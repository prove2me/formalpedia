-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.chiW_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:32:27.378605+00:00
-- url     : https://prove2.me/submissions/e9a648f1-4547-43c1-818d-10873ef9bef5

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cd.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeModStatement
import Definitions.hex_89.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupMatrixIsomorphismStatement
import Definitions.hex_4f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverseStatement
import Definitions.hex_e1.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProductStatement
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
  Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory.FormTies (levFull)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.GeoActCompare
theorem _root_.solution {T : CoreJ D} (hT : LawsJ T) {j : ℕ} (hj : InR D j) (x : (AE D)ˣ) (hx : cA D (x : AE D) = x) :
    T.chiW j T.σ₀ x = 1 := by
  have h := (hT.muVal j hj T.σ₀ T.toCore.good_σ₀).2 1
  have hroot : ∀ y : (AE D)ˣ, cA D (y : AE D) = y → IsDetRoot (T.V j T.σ₀) 1 y := fun y hy => by
    unfold IsDetRoot
    rw [map_one, Units.val_one, Matrix.det_one, one_mul]
    exact hy.symm
  have e := (h x (hroot x hx)).symm.trans (h 1 (hroot 1 (by rw [Units.val_one, map_one])))
  rw [map_one] at e
  exact Circle.ext e
end GlobalTheory.GeoActCompare
