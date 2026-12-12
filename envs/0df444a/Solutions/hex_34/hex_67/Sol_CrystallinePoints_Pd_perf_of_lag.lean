-- Prove2me | solution 1 for CrystallinePoints.Pd.perf_of_lag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:03:02.665056+00:00
-- url     : https://prove2.me/submissions/7d127127-7ceb-497b-8ba2-17ebaf10d789

import Mathlib
import Definitions.hex_f9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernEqSumCupInvariantForms
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_d9.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_FinrankOfRankAtStalk
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_7f.hex_5b.Thm_GlobalTheory_FrameCmp_Ind_of_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_c4.hex_8b.Thm_GlobalTheory_LevDesc_IsReduction_mem_ker
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_31.hex_2b.Thm_GlobalTheory_SymmetricSemicharacter_neg_eq
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open CrystallinePoints CrystallinePoints.Pd
open GlobalTheory.PolForm
namespace CrystallinePoints.Pd
theorem _root_.solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : Submodule K V) (g : ℕ) (hV : Module.finrank K V = 2 * g) (hF : Module.finrank K F = g)
    (ψ : LinearMap.BilinForm K V) (alt : ψ.IsAlt) (iso : ∀ x ∈ F, ∀ y ∈ F, ψ x y = 0)
    (rad : ∀ x, (∀ f ∈ F, ψ f x = 0) → x ∈ F) : LinearMap.IsPerfPair ψ := by
  let T : V →ₗ[K] Module.Dual K F := (ψ ∘ₗ F.subtype).flip
  have hker : LinearMap.ker T = F := by
    ext x
    exact ⟨fun h ↦ rad x fun f hf ↦ LinearMap.congr_fun (LinearMap.mem_ker.1 h) ⟨f, hf⟩,
      fun h ↦ LinearMap.mem_ker.2 (LinearMap.ext fun f ↦ iso f.1 f.2 x h)⟩
  have hr : LinearMap.range T = ⊤ := by
    have := LinearMap.finrank_range_add_finrank_ker T
    rw [hker, hF, hV] at this
    apply Submodule.eq_top_of_finrank_eq
    rw [Subspace.dual_finrank_eq, hF]
    omega
  have inj : ∀ f, (∀ x, ψ f x = 0) → f = 0 := fun f h ↦ by
    have hf : f ∈ F := rad f fun y _ ↦ by rw [← alt.neg_eq, h, neg_zero]
    have : (⟨f, hf⟩ : F) = 0 := (Module.forall_dual_apply_eq_zero_iff K _).1 fun l ↦ by
      obtain ⟨x, rfl⟩ := LinearMap.range_eq_top.1 hr l
      exact h x
    exact congrArg Subtype.val this
  refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun f hf ↦ inj f fun x ↦ ?_)
    ((injective_iff_map_eq_zero _).2 fun f hf ↦ inj f fun x ↦ ?_)
  · rw [hf]; rfl
  · have := LinearMap.congr_fun hf x
    rw [← alt.neg_eq]
    exact neg_eq_zero.2 this
end CrystallinePoints.Pd
