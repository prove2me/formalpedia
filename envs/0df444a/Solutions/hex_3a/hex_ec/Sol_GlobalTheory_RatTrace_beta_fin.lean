-- Prove2me | solution 1 for GlobalTheory.RatTrace.beta_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:06:52.073278+00:00
-- url     : https://prove2.me/submissions/6deb0504-cb91-4951-b9be-297640c174e2

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_a7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuumStatement
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLattice
import Definitions.hex_90.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegral
import Theorems.hex_ca.hex_79.Thm_GlobalTheory_RatTrace_beta_iota_right
import Theorems.hex_1d.hex_10.Thm_GlobalTheory_RatTrace_beta_iota_left
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_OrientedFormLaws_symplOH_laws
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_90.hex_cc.Thm_GlobalTheory_SplitScalar_symplOH_add_right
import Theorems.hex_6a.hex_f2.Thm_GlobalTheory_VacUnique_finRat_inf
import Theorems.hex_95.hex_66.Thm_GlobalTheory_VacUnique_piW_of_inf
import Theorems.hex_8f.hex_73.Thm_GlobalTheory_VacUnique_piW_ratW
import Theorems.hex_b9.hex_14.Thm_GlobalTheory_VacUnique_ratW_eq
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_WeilVacMove_symplOH_add_right
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatTrace
open GlobalTheory.SplitScalar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.RatTrace
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hσ : Chart θ σ) (x y : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    ψ (symplOH S T (finRat S T x) (finRat S T y)) *
      Complex.exp (-(Real.pi * Complex.I) * (omO S T (infRat S T x) (infRat S T y) : ℝ)) = 1 := by
  obtain ⟨c, hc⟩ := (GlobalTheory.OrientedFormLaws.symplOH_laws D S T).2.2.2.2.2.1 (ratW T S x) ⟨x, rfl⟩ (ratW T S y) ⟨y, rfl⟩
  have h1 : ψ (symplOH S T (ratW T S x) (ratW T S y)) = 1 := by
    rw [hc]; exact hψ.1.2.2.1 c
  have h2 := beta_iota_left hψ hσ (infRat S T x) (ratW T S y)
  have h3 := beta_iota_right hψ hσ (finRat S T x) (infRat S T y)
  rw [piW_of_inf θ (finRat_inf S T x), LinearMap.map_zero, LinearMap.zero_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at h3
  have d1 : symplOH S T (ratW T S x) (ratW T S y) =
      symplOH S T (iotaW σ T S (infRat S T x)) (ratW T S y) + symplOH S T (finRat S T x) (ratW T S y) :=
    (congrArg (fun w => symplOH S T w (ratW T S y)) (ratW_eq hσ S T x)).trans (symplOH_add_left S T _ _ _)
  have d2 : symplOH S T (finRat S T x) (ratW T S y) =
      symplOH S T (finRat S T x) (iotaW σ T S (infRat S T y)) + symplOH S T (finRat S T x) (finRat S T y) :=
    (congrArg (fun w => symplOH S T (finRat S T x) w) (ratW_eq hσ S T y)).trans (symplOH_add_right S T _ _ _)
  rw [d1, d2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h2, h3, one_mul, mul_comm, piW_ratW hσ.inf] at h1
  exact h1
end GlobalTheory.RatTrace
