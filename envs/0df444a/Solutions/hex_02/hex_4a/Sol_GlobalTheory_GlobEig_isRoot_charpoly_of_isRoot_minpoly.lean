-- Prove2me | solution 1 for GlobalTheory.GlobEig.isRoot_charpoly_of_isRoot_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:48:36.073446+00:00
-- url     : https://prove2.me/submissions/c9111e43-c716-4c81-a6e6-2d92ad9f6224

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cf.hex_58.Thm_GlobalTheory_SumScalarVanishing_isRoot_charpoly_of_isRoot_minpoly


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.GlobEig
namespace GlobalTheory.GlobEig
theorem _root_.solution {F C E : Type} [Field F] [Ring C] [Algebra F C]
    [FiniteDimensional F C] [Algebra.IsCentral F C] [IsSimpleRing C] [Field E] (τ : F →+* E) {n : ℕ}
    (hn : 0 < n) (ρ : C →+* Matrix (Fin n) (Fin n) E)
    (hρ : ∀ a, ρ (algebraMap F C a) = Matrix.scalar (Fin n) (τ a))
    (x : C) (μ : E) (hμ : ((minpoly F x).map τ).IsRoot μ) : (ρ x).charpoly.IsRoot μ := by
  first
  | (rename_i h_3 h_4 h_5 h_6 h_7 h_8 h_9; revert F C E h_3 h_4 h_5 h_6 h_7 h_8 h_9 τ n hn ρ hρ x μ hμ; exact @_root_.GlobalTheory.SumScalarVanishing.isRoot_charpoly_of_isRoot_minpoly)
  | exact @_root_.GlobalTheory.SumScalarVanishing.isRoot_charpoly_of_isRoot_minpoly
  | exact _root_.GlobalTheory.SumScalarVanishing.isRoot_charpoly_of_isRoot_minpoly
  | (apply _root_.GlobalTheory.SumScalarVanishing.isRoot_charpoly_of_isRoot_minpoly <;> assumption)
  | (intros; apply _root_.GlobalTheory.SumScalarVanishing.isRoot_charpoly_of_isRoot_minpoly <;> assumption)
  | (intros; apply @_root_.GlobalTheory.SumScalarVanishing.isRoot_charpoly_of_isRoot_minpoly <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.SumScalarVanishing.isRoot_charpoly_of_isRoot_minpoly ..)
end GlobalTheory.GlobEig
