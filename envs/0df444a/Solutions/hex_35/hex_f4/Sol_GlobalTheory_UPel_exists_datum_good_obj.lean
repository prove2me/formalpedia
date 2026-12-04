-- Prove2me | solution 1 for GlobalTheory.UPel.exists_datum_good_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:45:25.072391+00:00
-- url     : https://prove2.me/submissions/2c30c4fe-abdd-4c41-826c-f018118b4327

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_76.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsCyclotomicExtensionCyclotomicField28
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsComplexCmAbelianObject
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Theorems.hex_a3.hex_95.Thm_GlobalTheory_UPel_exists_good
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_UPel_dim_ofHost
import Theorems.hex_f1.hex_a2.Thm_GlobalTheory_UPel_exists_obj_ofHost
import Theorems.hex_18.hex_81.Thm_GlobalTheory_HostModel_finrank_rat_E21_eq_twelve
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
attribute [instance] _root_.GlobalTheory.UPel.Datum.acg _root_.GlobalTheory.UPel.Datum.mod
variable {F}
variable {S : Scheme.{0}}
attribute [instance] Obj.grp Obj.comm
namespace GlobalTheory.UPel
theorem _root_.solution : ∃ (D : Datum HostModel.E21) (p : ℕ), D.n = 2 ∧ D.dim = 6 ∧ Good HostModel.E21 p 5 ∧
    ∃ o : Obj D p 5 (𝟙 (Sp ℂ) ≫ spMap (D.OEp p).subtype), SmoothOfRelativeDimension 12 o.A.hom ∧
      ∃ x : 𝟙_ (Over (Sp ℂ)) ⟶ o.A, x ≠ 1 := by
  obtain ⟨p, hp⟩ := exists_good HostModel.E21 (N := 5) (by norm_num)
  refine ⟨Datum.ofHost (HostModel.hypDatum HostModel.host), p, rfl, ?_, hp, ?_⟩
  · rw [dim_ofHost, Geo.Tor.Datum.dim, HostModel.finrank_rat_E21_eq_twelve]; rfl
  · have h := exists_obj_ofHost (HostModel.hypDatum HostModel.host) (by norm_num) p 5 (by norm_num)
    rw [HostModel.finrank_rat_E21_eq_twelve] at h
    exact h
end GlobalTheory.UPel
