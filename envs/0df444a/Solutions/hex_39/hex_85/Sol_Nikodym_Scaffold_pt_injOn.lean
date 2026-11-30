-- Prove2me | solution 1 for Nikodym.Scaffold.pt_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:58:18.727765+00:00
-- url     : https://prove2.me/submissions/410d6691-e07e-4863-a666-cd92b47d6138

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_c3.hex_e0.Thm_Nikodym_Scaffold_pt_castSucc
import Theorems.hex_59.hex_b5.Thm_Nikodym_Scaffold_pt_last
import Theorems.hex_d8.hex_b1.Thm_Nikodym_Scaffold_dir_castSucc
import Theorems.hex_06.hex_04.Thm_Nikodym_Scaffold_dir_last
import Theorems.hex_b9.hex_83.Thm_Nikodym_Scaffold_ptFamily_castSucc
import Theorems.hex_12.hex_2b.Thm_Nikodym_Scaffold_ptFamily_last
import Theorems.hex_4d.hex_63.Thm_Nikodym_Scaffold_injOn_A
import Theorems.hex_33.hex_fb.Thm_Nikodym_Scaffold_eq_of_map_base_eq
import Theorems.hex_be.hex_7e.Thm_Nikodym_Params_D_one
import Theorems.hex_bf.hex_02.Thm_Nikodym_Params_D_zero
import Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
import Theorems.hex_cd.hex_fc.Thm_Nikodym_Scaffold_D_cons_zero
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
import Theorems.hex_88.hex_a6.Thm_Nikodym_Scaffold_radix_apply
attribute [local simp] Nikodym.Params.D_one
attribute [local simp] Nikodym.Params.D_zero
attribute [local simp] Nikodym.Scaffold.D_cons_succ
attribute [local simp] Nikodym.Scaffold.D_cons_zero
attribute [local simp] Nikodym.Scaffold.D_zero
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.radix_apply


attribute [local simp] Nikodym.Scaffold.pt_castSucc
attribute [local simp] Nikodym.Scaffold.pt_last
attribute [local simp] Nikodym.Scaffold.dir_castSucc
attribute [local simp] Nikodym.Scaffold.dir_last
attribute [local simp] Nikodym.Scaffold.ptFamily_castSucc
attribute [local simp] Nikodym.Scaffold.ptFamily_last

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    (hγ : γ = 1 / 10) {A : Finset R} (hA : A ⊆ S.boxFinset (γ * Params.M n q))
    {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ) :
    Set.InjOn (fun p : (Fin k → R) × (Fin k → R) ↦ pt φ n q k p.1 p.2)
      ((Fintype.piFinset fun _ : Fin k ↦ A : Finset (Fin k → R)) ×ˢ (B : Set (Fin k → R))) := by
  rintro ⟨a, w⟩ ⟨ha, hw⟩ ⟨a', w'⟩ ⟨ha', hw'⟩ h
  simp only [Finset.mem_coe, Fintype.mem_piFinset] at ha hw ha' hw'
  simp only at h
  refine Prod.ext ?_ ?_
  · funext i
    have hi := congrFun h (Fin.castSucc i)
    rw [pt_castSucc, pt_castSucc] at hi
    exact S.injOn_A hn hn1 hqF hq1 hγ hA (ha i) (ha' i) hi
  · have hl := congrFun h (Fin.last k)
    rw [pt_last, pt_last] at hl
    exact S.eq_of_map_base_eq hn hn1 hqF hq1 hρ (hB hw) (hB hw') hl
end Nikodym.Scaffold
