-- Prove2me | solution 1 for GlobalTheory.DetEqv.OpenPart.integral_comp_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:31:32.511124+00:00
-- url     : https://prove2.me/submissions/860ccbb2-4ad3-4827-ac72-7ab4e17418a8

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
import Theorems.hex_66.hex_39.Thm_GlobalTheory_SplitWeil_integral_comp_mulVec_eq_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.DetEqv.OpenPart
theorem _root_.solution [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure]
    {m : ℕ} (g : GL (Fin m) k) (f : (Fin m → k) → ℂ) :
    ∫ u, f (u ᵥ* (g : Matrix (Fin m) (Fin m) k)) ∂(Measure.pi fun _ => ν) =
      ((nabs k (GeneralLinearGroup.det g) : ℂ))⁻¹ * ∫ u, f u ∂(Measure.pi fun _ => ν) := by
  have hd : (g : Matrix (Fin m) (Fin m) k)ᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact (GeneralLinearGroup.det g).ne_zero
  have h := integral_comp_mulVec_eq_smul ν (GeneralLinearGroup.mkOfDetNeZero _ hd) f
  have e : GeneralLinearGroup.det (GeneralLinearGroup.mkOfDetNeZero _ hd) = GeneralLinearGroup.det g := by
    ext
    exact det_transpose _
  rw [e, Complex.real_smul, Complex.ofReal_inv] at h
  rw [← h]
  congr 1
  funext u
  congr 1
  exact (mulVec_transpose _ _).symm
end GlobalTheory.DetEqv.OpenPart
