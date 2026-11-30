-- Prove2me | solution 1 for GlobalTheory.FockScalarType.mem_span_raising
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:35:26.062292+00:00
-- url     : https://prove2.me/submissions/f1542d4c-b991-4ca0-918f-9fde85147515

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvector
import Theorems.hex_f8.hex_7b.Thm_GlobalTheory_FockScalarType_injective_of_isFockIP
import Theorems.hex_e0.hex_92.Thm_GlobalTheory_FockScalarType_upOp_mem_charSub
import Theorems.hex_c2.hex_47.Thm_GlobalTheory_FockScalarType_dnOp_mem_charSub
import Theorems.hex_63.hex_34.Thm_GlobalTheory_FockScalarType_eq_zero_of_lowering
import Theorems.hex_da.hex_9e.Thm_GlobalTheory_FockAlg_Model_isFockIsometry_fockEmb
import Theorems.hex_c8.hex_84.Thm_GlobalTheory_FockDeg_fockAct2_eq
import Theorems.hex_41.hex_0f.Thm_GlobalTheory_JointHarm_dnOp_homog
import Theorems.hex_59.hex_83.Thm_GlobalTheory_JointHarm_dnOp_low
import Theorems.hex_f7.hex_aa.Thm_GlobalTheory_JointHarm_exists_orth
import Theorems.hex_5d.hex_98.Thm_GlobalTheory_JointHarm_fockAct2_eq
import Theorems.hex_be.hex_2a.Thm_GlobalTheory_JointHarm_inner_upOp
import Theorems.hex_1f.hex_09.Thm_GlobalTheory_JointHarm_isPC_conjTranspose
import Theorems.hex_f1.hex_c9.Thm_GlobalTheory_JointHarm_lineKroneckerRightMatrix_conjTranspose
import Theorems.hex_d9.hex_02.Thm_GlobalTheory_JointHarm_odd_kron2
import Theorems.hex_f0.hex_49.Thm_GlobalTheory_JointHarm_parts_omAct
import Theorems.hex_e3.hex_9a.Thm_GlobalTheory_JointHarm_upOp_homog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.FockScalarType
variable {p q r s : ℕ}
namespace GlobalTheory.FockScalarType
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℚ) (e e₀ : ℕ) (f g : Pol P Q R S),
    f ∈ homog (Ln P Q R S) e →
    (∀ Y : Mat P Q, IsKC Y → fockAct1 P Q R S Y f = ((x : ℂ) * Y.trace) • f) →
    g ≠ 0 → g ∈ homog (Ln P Q R S) e₀ →
    (∀ Y : Mat P Q, IsKC Y → fockAct1 P Q R S Y g = ((x : ℂ) * Y.trace) • g) →
    e₀ < e →
    f ∈ Submodule.span ℂ {f' | ∃ Z : Mat R S, IsPC Z ∧
      ∃ g' ∈ homog (Ln P Q R S) (e - 2),
        (∀ Y : Mat P Q, IsKC Y → fockAct1 P Q R S Y g' = ((x : ℂ) * Y.trace) • g') ∧
        f' = plusPart (fockAct2 P Q R S Z) g'} := by
  intro p q r s x e e₀ f g hf hfc hg0 hg hgc he
  by_cases h2 : e < 2
  · rw [eq_zero_of_lowering hg0 hg hgc he hf hfc fun Z _ => dnOp_low _ e h2 f hf]
    exact Submodule.zero_mem _
  have hι := GlobalTheory.FockAlg.Model.isFockIsometry_fockEmb (Ln p q r s)
  have hinj := injective_of_isFockIP hι
  set U := Submodule.span ℂ {f' | ∃ Z : Mat r s, IsPC Z ∧
      ∃ g' ∈ homog (Ln p q r s) (e - 2),
        (∀ Y : Mat p q, IsKC Y → fockAct1 p q r s Y g' = ((x : ℂ) * Y.trace) • g') ∧
        f' = plusPart (fockAct2 p q r s Z) g'} with hU
  have hle : U ≤ homog (Ln p q r s) e ⊓ charSub p q r s x := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨Z, hZ, g', h1, h3, rfl⟩
    rw [fockAct2_eq, (parts_omAct (odd_kron2 hZ) g').1]
    refine ⟨?_, upOp_mem_charSub hZ h1 h3⟩
    have := upOp_homog (kron2 p q Z) _ g' h1
    rwa [show e - 2 + 2 = e by omega] at this
  have := Submodule.finiteDimensional_of_le (hle.trans inf_le_left)
  obtain ⟨u, hu, ho⟩ := exists_orth (GlobalTheory.FockAlg.Model.fockEmb (Ln p q r s)) U f
  have hh := Submodule.sub_mem _ hf (hle hu).1
  have hc : f - u ∈ charSub p q r s x := Submodule.sub_mem _ hfc (hle hu).2
  have h0 : f - u = 0 := eq_zero_of_lowering hg0 hg hgc he hh hc fun Z hZ => by
    have hZ' := isPC_conjTranspose hZ
    have h1 := ho _ (Submodule.subset_span ⟨_, hZ', _, dnOp_homog (kron2 p q Z) e _ hh,
      dnOp_mem_charSub hZ hh hc, rfl⟩)
    rw [fockAct2_eq, (parts_omAct (odd_kron2 hZ') _).1, inner_upOp hι (odd_kron2 hZ'),
      ← lineKroneckerRightMatrix_conjTranspose, neg_eq_zero, inner_self_eq_zero] at h1
    exact hinj (h1.trans (map_zero _).symm)
  rw [sub_eq_zero.1 h0]
  exact hu
end GlobalTheory.FockScalarType
