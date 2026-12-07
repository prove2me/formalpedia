-- Prove2me | solution 1 for GlobalTheory.HSShort.Supp.finite_and_inOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:15:55.538261+00:00
-- url     : https://prove2.me/submissions/b535e9b1-88f0-451e-a6a0-be706aa9cc3e

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_ba.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormZeroSetExtensionFieldIffCommonConeZeroStatement
import Definitions.hex_28.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsetOfForallPtMem
import Definitions.hex_fc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqIsoSpecComp
import Definitions.hex_3e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSectionFiniteInOpenOffBadForm
import Theorems.hex_8f.hex_2c.Thm_GlobalTheory_HSShort_Supp_finite_of_finite_pts
import Theorems.hex_c1.hex_bf.Thm_GlobalTheory_HSShort_Supp_exists_finite_lines
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_77.hex_49.Thm_GlobalTheory_Adelic_LinSys_BasePointFree_coords_ne_zero
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_Adelic_LinSys_baseHom_ptOver
import Theorems.hex_96.hex_13.Thm_GlobalTheory_Adelic_LinSys_mem_subPts_cut_baseChange_iff
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_Adelic_LinSys_mem_subPts_iff
import Theorems.hex_8e.hex_08.Thm_GlobalTheory_Adelic_LinSys_toBase_bijective
import Theorems.hex_c8.hex_52.Thm_GlobalTheory_Adelic_subset_of_forall_pt_mem
import Theorems.hex_8b.hex_74.Thm_GlobalTheory_HSChoice_EtaleSection_eval_spec
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_55.hex_59.Thm_GlobalTheory_T_chowForm_zeroSet_extensionField_iff_common_cone_zero
import Theorems.hex_56.hex_6a.Thm_P2M_GlobalTheory_Adelic_LinSys_eval__coords_eq_zero_70e9d15766ff
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort
noncomputable section
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.Supp
namespace GlobalTheory.HSShort.Supp
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (T : Tuple F), T.IsGeometric → ∀ (δ : ℕ) (f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F), IsChowForm T.imageIdeal T.D δ f → ∀ (g : MvPolynomial (Fin T.N) F), (∀ (K : Type) [Field K] [Algebra F K] (x : T.Pt K), ptOf x.1 ∈ T.bd → aeval (T.coords x.1) g = 0) → (∀ (K : Type) [Field K] [Algebra F K] (y : Fin T.N → K), {x : T.Pt K | aeval (T.coords x.1) g ≠ 0 ∧ ∃ c : K, T.coords x.1 = c • y}.Finite) → ∀ (E : Type) [Field E] [Algebra F E] (s : Fin T.D → Fin T.N → E), spec (fun i j => algebraMap E (AlgebraicClosure E) (s i j)) f ≠ 0 → (∀ x ∈ T.geomPts E (T.linSection E s), aeval (T.coords (LinSys.toBase x : T.Pt (AlgebraicClosure E)).1) g ≠ 0) → ((T.linSection E s).support : Set (T.toLinSys.baseChange E).Y).Finite ∧ T.InOpen E (T.linSection E s) := by
  intro F _ _ T hT δ f hf g hbd hfin E _ _ s hG hg
  have hv : (T.toLinSys.baseChange E).IsVariety := hT.alg.variety.baseChange E
  refine ⟨finite_of_finite_pts _ hv (AlgebraicClosure E) _ (T.linSection E s).support.isClosed ?_, ?_⟩
  · obtain ⟨R, hR, hl⟩ := exists_finite_lines hG
    refine ((hR.biUnion fun y _ => hfin (AlgebraicClosure E) y).preimage
      (T.toLinSys.toBase_bijective E (AlgebraicClosure E)).1.injOn).subset fun x hx => ?_
    have hm : x ∈ T.geomPts E (T.linSection E s) := (LinSys.mem_subPts_iff _ _ x).2 hx
    have hy := hT.alg.bpf.coords_ne_zero (LinSys.toBase x : T.Pt (AlgebraicClosure E)).1
    obtain ⟨r, hr, hc⟩ := hl _ hy fun ξ hξ => by
      rw [EtaleSection.eval_spec]
      refine (GlobalTheory.T.chowForm_zeroSet_extensionField_iff_common_cone_zero F T.D T.N δ _ f hf).1 _ _ ξ _ hy (fun p hp => ?_)
        ((T.toLinSys.mem_subPts_cut_baseChange_iff E s x).1 hm) hξ
      have := T.toLinSys.eval₂_coords_eq_zero (LinSys.toBase x : T.Pt (AlgebraicClosure E)).1 hp
      rwa [LinSys.baseHom_ptOver] at this
    exact Set.mem_biUnion hr ⟨hg x hm, hc⟩
  · exact subset_of_forall_pt_mem E _ hv (AlgebraicClosure E) _ (T.linSection E s).support.isClosed
      (T.toLinSys.bcFst E ⁻¹' (T.U : Set T.Y)) (T.U.isOpen.preimage (T.toLinSys.bcFst E).continuous)
      fun x hx hb => hg x ((LinSys.mem_subPts_iff _ _ x).2 hx)
        (hbd (AlgebraicClosure E) (LinSys.toBase x) hb)
end GlobalTheory.HSShort.Supp
