-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.pow_smul_mem_ord_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:13:28.894918+00:00
-- url     : https://prove2.me/submissions/8892562a-79b7-4bcc-9e35-1fe576c26b31

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_95.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartTranslateStatement
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTorsionPrechartCoverStatement
import Definitions.hex_57.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalOfLocalPrimeStatement
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFunctionsGlueStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_84.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFunctionDenominator
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_4a.hex_50.Thm_GlobalTheory_FieldModel_HasModel_sup
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_HeckeTate_IsUnimod_bij
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_40.hex_65.Thm_GlobalTheory_SS_FrobField_Good_sup
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_df.hex_26.Thm_GlobalTheory_T_exists_finite_torsion_prechart_cover
import Theorems.hex_f3.hex_d0.Thm_GlobalTheory_T_exists_global_of_local_prime
import Theorems.hex_b1.hex_61.Thm_GlobalTheory_T_torsion_functions_glue
import Theorems.hex_8f.hex_d1.Thm_GlobalTheory_T_torsion_prechart_points_separate
import Theorems.hex_b2.hex_56.Thm_GlobalTheory_T_torsion_prechart_translate
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
namespace GlobalTheory.GroupBplus.Aff
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (q : PrimeSpectrum R) (c : PreChart G N q), c.IsGrp → ∀ f : Tors G N K → K, (∀ s : Tors G N K, ∃ a : c.C, ∀ ψ : c.C →ₐ[R] K, ψ a = f (s * torsMap ψ c.j)) → ∃ k : ℕ, c.r ^ k • f ∈ ord G N K := by
  intro R K _ _ _ _ _ _ _ _ G _ _ hG N hN q c hc f hf
  obtain ⟨Idx, hIdx, q', c', hcov⟩ := GlobalTheory.T.exists_finite_torsion_prechart_cover R K G hG N hN
  have hfin : ∀ i, Finite ((c' i).C →ₐ[R] K) := fun i => (GlobalTheory.T.torsion_prechart_points_separate R K G hG N hN (q' i) (c' i)).1

  have hT : Finite (Tors G N K) := by
    have hsub : (Set.univ : Set (Tors G N K)) ⊆ ⋃ i, Set.range (fun ψ : (c' i).C →ₐ[R] K => torsMap ψ (c' i).j) := by
      intro z _
      obtain ⟨i, hi⟩ := hcov K z
      obtain ⟨ψ, -, hψ⟩ := ((c' i).bij K).surjOn hi
      exact Set.mem_iUnion.2 ⟨i, ψ, hψ⟩
    have : (⋃ i, Set.range (fun ψ : (c' i).C →ₐ[R] K => torsMap ψ (c' i).j)).Finite :=
      Set.finite_iUnion fun i => Set.finite_range _
    exact Set.finite_univ_iff.1 (this.subset hsub)

  have hloc : ∀ (s : Tors G N K) (i : Idx), ∃ (k : ℕ) (a : (c' i).C), ∀ ψ : (c' i).C →ₐ[R] K,
      ψ a = ψ (algebraMap R (c' i).C c.r) ^ k * f (s * torsMap ψ (c' i).j) := by
    intro s i
    haveI := hfin i
    exact GlobalTheory.T.exists_global_of_local_prime R K (c' i).C (algebraMap R (c' i).C c.r) (fun ψ => f (s * torsMap ψ (c' i).j))
      (fun P _ hP => GlobalTheory.T.torsion_prechart_translate R K G hG N hN q c hc f hf (q' i) (c' i) s P hP)
  choose kf af haf using hloc
  haveI := hT
  haveI : Fintype (Tors G N K × Idx) := Fintype.ofFinite _
  refine ⟨Finset.univ.sup (fun p : Tors G N K × Idx => kf p.1 p.2), fun s => ?_⟩
  set k := Finset.univ.sup (fun p : Tors G N K × Idx => kf p.1 p.2)
  have hk : ∀ i, kf s i ≤ k := fun i =>
    Finset.le_sup (f := fun p : Tors G N K × Idx => kf p.1 p.2) (Finset.mem_univ (s, i))
  obtain ⟨σ, hσ, hσg⟩ := GlobalTheory.T.torsion_functions_glue R K G hG N hN Idx q' c' hcov (fun x => algebraMap R K c.r ^ k * f (s * x))
    (fun i => ⟨algebraMap R (c' i).C c.r ^ (k - kf s i) * af s i, fun ψ => by
      rw [map_mul, map_pow, haf, AlgHom.commutes, ← _root_.mul_assoc, ← _root_.pow_add, Nat.sub_add_cancel (hk i)]⟩)
  refine ⟨σ, hσ, fun x => ?_⟩
  rw [hσg x, Pi.smul_apply, Algebra.smul_def, map_pow]
end GlobalTheory.GroupBplus.Aff
