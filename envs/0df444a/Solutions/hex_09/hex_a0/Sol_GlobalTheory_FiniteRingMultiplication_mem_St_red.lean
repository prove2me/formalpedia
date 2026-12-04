-- Prove2me | solution 1 for GlobalTheory.FiniteRingMultiplication.mem_St_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:16:49.270972+00:00
-- url     : https://prove2.me/submissions/0725ea60-a6c2-4e16-9382-c2ae59c2f815

import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameterStatement
import Definitions.hex_51.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquivStatement
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemOfCoeffRealStatement
import Definitions.hex_8b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPolynomialDegreeLeRankStatement
import Definitions.hex_0a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPolynomialCoefficientsEqStatement
import Mathlib
import Definitions.hex_72.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenLevelGroupFiniteAdelic
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormsEqKilledByGroupAlgebraStatement
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeHeckeKilledCorrespondMatchingIsoStatement
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevelsStatement
import Definitions.hex_2f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugateStatement
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqualStatement
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrameStatement
import Definitions.hex_30.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometryStatement
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicIsometryMatchingFramesStatement
import Definitions.hex_5d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMulRight
import Theorems.hex_5b.hex_b9.Thm_GlobalTheory_FiniteRingMultiplication_entry_int
import Theorems.hex_80.hex_f3.Thm_Formalism_DivisionValues_exponent_index_lattice_coe_natCast
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.FiniteRingMultiplication
open Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.FiniteRingMultiplication
theorem _root_.solution {N : ℕ} (β x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (h : ∀ i j, ((β⁻¹ * x * β).val - 1) i j ∈ multN F E N)
    (h' : ∀ i j, ((β⁻¹ * x⁻¹ * β).val - 1) i j ∈ multN F E N) :
    x ∈ St β ∧ ∀ PP : Pl E, (N : 𝓞 E) ∈ PP.asIdeal → redFn β PP x = 1 := by
  set S := Formalism.L2.Herm.intAf F E with hS
  let a : Matrix (Fin n) (Fin n) S := fun i j => ⟨_, entry_int h i j⟩
  let b : Matrix (Fin n) (Fin n) S := fun i j => ⟨_, entry_int h' i j⟩
  have ha : S.subtype.mapMatrix a = (β⁻¹ * x * β).val := rfl
  have hb : S.subtype.mapMatrix b = (β⁻¹ * x⁻¹ * β).val := rfl
  have hinj : Function.Injective (S.subtype.mapMatrix : Matrix (Fin n) (Fin n) S → _) := by
    intro u v huv
    ext i j
    exact congrFun (congrFun huv i) j
  let y : GL (Fin n) S :=
    ⟨a, b, hinj (by rw [map_mul, ha, hb, map_one, ← Units.val_mul, ← Units.val_one]; congr 1; group),
      hinj (by rw [map_mul, ha, hb, map_one, ← Units.val_mul, ← Units.val_one]; congr 1; group)⟩
  have hy : frGL β y = x := by
    have h1 : intGL F E n y = β⁻¹ * x * β := Units.ext rfl
    show β * intGL F E n y * β⁻¹ = x
    rw [h1]; group
  refine ⟨⟨y, hy⟩, fun PP hP => ?_⟩
  rw [← hy, redFn_frGL]
  apply Units.ext
  ext i j
  show resS F PP (a i j) = (1 : Matrix (Fin n) (Fin n) (kP PP)) i j
  obtain ⟨s, hs, e⟩ := h i j
  have h2 : a i j = (N : S) * ⟨s, hs⟩ + (1 : Matrix (Fin n) (Fin n) S) i j := by
    apply Subtype.ext
    have h3 : (((1 : Matrix (Fin n) (Fin n) S) i j : S) : E ⊗[F] Formalism.L2.Herm.Af F) =
        (1 : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
    rw [Subring.coe_add, Subring.coe_mul, Subring.coe_natCast, h3]
    show (β⁻¹ * x * β).val i j = _ * s + _
    rw [← e, Matrix.sub_apply, sub_add_cancel]
  have h4 : (N : kP PP) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk PP.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hP
  rw [h2, map_add, map_mul, map_natCast, h4, zero_mul, zero_add, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _
end GlobalTheory.FiniteRingMultiplication
