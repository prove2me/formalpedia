-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.md_comp_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:22:40.336057+00:00
-- url     : https://prove2.me/submissions/d41aca62-1e4f-4f2f-9177-7f1f93840370

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Theorems.hex_24.hex_6b.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_val_comp
import Theorems.hex_cc.hex_39.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_lam_comp
import Theorems.hex_e4.hex_d3.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_wh_rename
import Theorems.hex_55.hex_fd.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_pol_iff
import Theorems.hex_94.hex_2c.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_geR_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_28.hex_6f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_eq_sum_multidegree_components
import Theorems.hex_02.hex_38.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_homogeneous_component_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (m : ℤ) (th : ℤ → ℝ) (D : Fin (Mj F j) → ℕ) {ζ : MvPolynomial (Fin (Mj F j) × Fin (r + K)) O}
    (hζ : ζ ∈ Submodule.span O (GenM (O := O) (K := K) F j m th)) :
    weightedHomogeneousComponent letterWeight D ζ ∈ Submodule.span O (MGenM (O := O) (K := K) F j m th D) := by
  induction hζ using Submodule.span_induction with
  | mem x h =>
    obtain ⟨A, G, Mx, hW, hC, hR, rfl⟩ := h
    obtain ⟨IA, hIA⟩ : ∃ IA : Finset (Fin (Mj F j) → ℕ), A = ∑ d ∈ IA, multidegreeComponent d A := ⟨_, eq_sum_multidegree_components A⟩
    obtain ⟨IG, hIG, hIGm⟩ : ∃ IG : Finset (Fin (Mj F j) → ℕ), G = ∑ d ∈ IG, multidegreeComponent d G ∧
        ∀ d ∈ IG, ∃ m0 ∈ G.support, (fun i => multideg m0 i) = d :=
      ⟨_, eq_sum_multidegree_components G, fun d hd => by
        exact (@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _).1 hd⟩
    have e : rename (plVar (K := K)) A * rename (tanVar (r := r)) G =
        ∑ d' ∈ IA, ∑ d'' ∈ IG,
            rename (plVar (K := K)) (multidegreeComponent d' A) * rename (tanVar (r := r)) (multidegreeComponent d'' G) := by
      rw [← Finset.sum_mul_sum, ← map_sum, ← map_sum, ← hIA, ← hIG]
    rw [e, map_sum]
    refine Submodule.sum_mem _ fun d' _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun d'' hd'' => ?_
    have h1 : IsWeightedHomogeneous letterWeight (rename (plVar (K := K)) (multidegreeComponent d' A)) d' :=
      md_wh_rename (plVar (K := K)) letterWeight ((md_pol_iff _ _).1 (homogeneous_component_mem d' A))
    have h2 : IsWeightedHomogeneous letterWeight (rename (tanVar (r := r)) (multidegreeComponent d'' G)) d'' :=
      md_wh_rename (tanVar (r := r)) letterWeight ((md_pol_iff _ _).1 (homogeneous_component_mem d'' G))
    have hwh := h1.mul h2
    by_cases hD : D = d' + d''
    · subst hD
      rw [hwh.weightedHomogeneousComponent_same]
      refine Submodule.subset_span ⟨d', d'', multidegreeComponent d' A, multidegreeComponent d'' G, Mx, homogeneous_component_mem _ _, homogeneous_component_mem _ _,
        fun i => rfl, ?_, ?_, ?_, rfl⟩
      · intro i hi
        obtain ⟨m0, hm0, rfl⟩ := hIGm d'' hd''
        show multideg m0 i = 0
        unfold multideg
        refine Finset.sum_eq_zero fun c _ => ?_
        by_contra hne
        exact hW (i, c) ((mem_vars_iff_mem_support _).2 ⟨m0, hm0, Finsupp.mem_support_iff.2 hne⟩) hi
      · intro i hi
        refine ⟨fun hE => ⟨le_trans (md_lam_comp _ _ _ _) ((hC i hi).1 hE).1,
          le_trans ((hC i hi).1 hE).2 (md_val_comp _ _ _ _)⟩,
          fun hE => ⟨le_trans (md_lam_comp _ _ _ _) ((hC i hi).2 hE).1,
          le_trans ((hC i hi).2 hE).2 (md_val_comp _ _ _ _)⟩⟩
      · intro i hi
        exact md_geR_mono (md_val_comp _ _ _ _) (hR i hi)
    · rw [hwh.weightedHomogeneousComponent_ne D hD]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
end Formalism.MainNotions.G.symbolGeneratorData
