-- Prove2me | solution 1 for Formalism.L2.Ker.hwA_slice_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:39:32.069903+00:00
-- url     : https://prove2.me/submissions/4cec0cd5-e933-4d40-bc52-1e11363d6876

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] [CharZero K] {N n : ℕ} (hN : N = n + 1)
namespace Formalism.L2.Ker
theorem _root_.solution (ν : Fin N → ℕ) (ρ : Fin n → ℕ) (m m' : Fin N × Fin N →₀ ℕ)
    (h : hwASlice hN ν ρ m) (h' : hwASlice hN ν ρ m') : m = m' := by
  classical
  have key : ∀ (μ : Fin N × Fin N →₀ ℕ), hwASlice hN ν ρ μ → ∀ a : Fin n, μ (iC hN a, iC hN a) = ρ a := by
    intro μ hμ a
    rw [← hμ.2.1 a, rowDeg, Finset.sum_eq_single (iC hN a)]
    · intro b _ hb
      exact hμ.1 _ _ (lx_iC_ne_iL hN a) (Ne.symm hb)
    · intro hh; exact absurd (Finset.mem_univ _) hh
  have h1 : ∀ a j : Fin N, a ≠ iL hN → m (a, j) = m' (a, j) := by
    intro a j ha
    by_cases haj : a = j
    · obtain ⟨i, rfl⟩ := lx_eq_iC_of_ne hN a ha
      rw [← haj, key m h i, key m' h' i]
    · rw [h.1 a j ha haj, h'.1 a j ha haj]
  ext ⟨a, j⟩
  by_cases ha : a = iL hN
  · subst ha
    have e := h.2.2 j
    have e' := h'.2.2 j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (iL hN))] at e e'
    have : ∑ x ∈ Finset.univ.erase (iL hN), m (x, j) = ∑ x ∈ Finset.univ.erase (iL hN), m' (x, j) :=
      Finset.sum_congr rfl fun x hx => h1 x j (Finset.ne_of_mem_erase hx)
    omega
  · exact h1 a j ha
end Formalism.L2.Ker
