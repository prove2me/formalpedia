-- Prove2me | solution 1 for GlobalTheory.Shares.BasisVals.span_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:09.695536+00:00
-- url     : https://prove2.me/submissions/8fdd4615-7332-4307-a02f-91f54a69464b

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
import Theorems.hex_08.hex_ab.Thm_GlobalTheory_Shares_BasisVals_class_mem_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_04.hex_65.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_reduction_fraction_eq
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.BasisVals
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (R : Rdg X)
  (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ)
namespace GlobalTheory.Shares.BasisVals
theorem _root_.solution (u : WeightFamilies.Wt D j) {n : ℕ} (θ : Fin n → B.Cusp j u) :
    Submodule.span (Kp X la N)
      (Set.range fun i => rho0 X la w u ⟨emb X la N (X.inc u (θ i)), emb_mem_Vw X la N u _⟩) = ⊤ ↔
    ∀ (k : ℕ) (F : B.Cusp j (addL u wL k)), ∃ (m : ℕ) (c : Fin n → Kp X la N), sec X la w 0 ^ (m + 1) *
      (emb X la N (X.inc _ F) - sec X la w 0 ^ k * ∑ i, c i • emb X la N (X.inc u (θ i))) ∈
        Mon X la w u 1 (k + m) := by
  constructor
  · intro h k F
    exact (class_mem_iff X la w u θ k ⟨_, emb_mem_Vw X la N _ F⟩).1 (h ▸ Submodule.mem_top)
  · intro h
    rw [eq_top_iff]
    rintro x -
    obtain ⟨k, ⟨f, hf⟩, rfl⟩ := exists_reduction_fraction_eq X la w u x
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨F, rfl⟩ := hf
      exact (class_mem_iff X la w u θ k ⟨_, emb_mem_Vw X la N _ F⟩).2 (h k F)
    | zero =>
      have : (⟨0, Submodule.zero_mem _⟩ : ↥(Vw X la N (addL u wL k))) = 0 := rfl
      erw [this, map_zero, map_zero]
      exact Submodule.zero_mem _
    | add x y hx hy ix iy =>
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : ↥(Vw X la N (addL u wL k))) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      erw [this, map_add, map_add]
      exact Submodule.add_mem _ ix iy
    | smul a x hx ix =>
      have : (⟨a • x, Submodule.smul_mem _ _ hx⟩ : ↥(Vw X la N (addL u wL k))) = a • ⟨x, hx⟩ := rfl
      erw [this, map_smul, LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ _ ix
end GlobalTheory.Shares.BasisVals
