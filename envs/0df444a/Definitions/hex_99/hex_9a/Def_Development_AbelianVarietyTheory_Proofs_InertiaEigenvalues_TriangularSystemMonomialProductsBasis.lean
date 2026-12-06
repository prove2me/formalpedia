-- Prove2me | Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TriangularSystemMonomialProductsBasis
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TriangularSystemMonomialProductsBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:03:26.849966+00:00
-- url     : https://prove2.me/theorems/999ad099-67ce-521b-b746-7d39430f684e
-- title:
--   Triangular System Monomial Products Basis
-- statement:
--   Definitions and structural lemmas for Triangular System Monomial Products Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TriangularSystemMonomialProductsBasis.lean

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
namespace GlobalTheory.TriBasis
noncomputable def revLex : MonomialOrder.{0, 0} ℕ :=
  (MonomialOrder.lex (σ := ℕᵒᵈ) : MonomialOrder ℕᵒᵈ)
variable {σ : Type} {R : Type} [CommRing R]
def Led (m : MonomialOrder.{0, 0} σ) (p : MvPolynomial σ R) (γ : σ →₀ ℕ) : Prop :=
  IsUnit (MvPolynomial.coeff γ p) ∧ m.toSyn (m.degree p) ≤ m.toSyn γ
theorem Led.mul {m : MonomialOrder.{0, 0} σ} {p q : MvPolynomial σ R} {γ δ : σ →₀ ℕ}
    (hp : Led m p γ) (hq : Led m q δ) : Led m (p * q) (γ + δ) := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  refine ⟨?_, ?_⟩
  · rw [MonomialOrder.coeff_mul_of_add_of_degree_le hp2 hq2]
    exact hp1.mul hq1
  · calc m.toSyn (m.degree (p * q)) ≤ m.toSyn (m.degree p + m.degree q) :=
          MonomialOrder.degree_mul_le
      _ = m.toSyn (m.degree p) + m.toSyn (m.degree q) := map_add _ _ _
      _ ≤ m.toSyn γ + m.toSyn δ := add_le_add hp2 hq2
      _ = m.toSyn (γ + δ) := (map_add _ _ _).symm
theorem Led.monomial (m : MonomialOrder.{0, 0} σ) (γ : σ →₀ ℕ) :
    Led m (MvPolynomial.monomial γ (1 : R)) γ := by
  classical
  refine ⟨?_, MonomialOrder.degree_monomial_le _⟩
  rw [MvPolynomial.coeff_monomial, if_pos rfl]
  exact isUnit_one
theorem Led.one (m : MonomialOrder.{0, 0} σ) : Led m (1 : MvPolynomial σ R) 0 := by
  have h := Led.monomial (R := R) m 0
  rwa [← MvPolynomial.C_apply, MvPolynomial.C_1] at h
theorem Led.prod {ι : Type} {m : MonomialOrder.{0, 0} σ} (s : Finset ι)
    {p : ι → MvPolynomial σ R} {γ : ι → σ →₀ ℕ}
    (hp : ∀ i, Led m (p i) (γ i)) : Led m (∏ i ∈ s, p i) (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact Led.one m
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (hp j).mul ih
end GlobalTheory.TriBasis


