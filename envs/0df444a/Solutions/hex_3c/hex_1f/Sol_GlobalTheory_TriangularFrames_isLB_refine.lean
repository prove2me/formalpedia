-- Prove2me | solution 1 for GlobalTheory.TriangularFrames.isLB_refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:45:34.087476+00:00
-- url     : https://prove2.me/submissions/4a24fb13-ea30-4ab6-9eda-fada7c0ccf68

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCohSubDegEqSum
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.VB
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod fun_ext_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.TriangularFrames
variable {C : Scheme.{0}} {F : C.Modules} {J : Type} {T : J → C.Opens} {κ : J → Type}
  [∀ j, Fintype (κ j)] {v : ∀ j, κ j → Γ(F, T j)} {α : Type}
variable [Fintype α] {rk : α → ℕ} {e : ∀ j, α ↪ κ j}
variable {g : α → ∀ j j', Γ(C, T j ⊓ T j')}
namespace GlobalTheory.TriangularFrames
theorem _root_.solution (hT : ⨆ j, T j = ⊤) {M : LB C} (hM : M.IsLB) (idx : J → M.ι)
    (hle : ∀ j, T j ≤ M.U (idx j)) : (refine M idx hle).IsLB where
  cover := hT
  g_self j := by
    have hg : ((refine M idx hle).g j j).val =
        resG C (inf_le_inf (hle j) (hle j)) (M.g (idx j) (idx j)).val :=
      GlobalTheory.LB.val_res _ _
    have h0 := hM.g_self (idx j)
    rw [Units.ext_iff, GlobalTheory.LB.val_res, Units.val_one] at h0
    apply Units.ext
    rw [GlobalTheory.LB.val_res, hg]
    have h1 := congrArg (resG C (hle j)) h0
    rw [resG_resG, map_one] at h1
    exact (resG_resG _ _ _).trans h1
  cocycle i j k := by
    have hg : ∀ i j : J, ((refine M idx hle).g i j).val =
        resG C (inf_le_inf (hle i) (hle j)) (M.g (idx i) (idx j)).val :=
      fun i j => GlobalTheory.LB.val_res _ _
    have h0 := hM.cocycle (idx i) (idx j) (idx k)
    rw [Units.ext_iff, Units.val_mul, GlobalTheory.LB.val_res, GlobalTheory.LB.val_res, GlobalTheory.LB.val_res] at h0
    apply Units.ext
    rw [Units.val_mul, GlobalTheory.LB.val_res, GlobalTheory.LB.val_res, GlobalTheory.LB.val_res, hg i j, hg j k, hg i k]
    have h1 := congrArg (resG C (inf_le_inf (inf_le_inf (hle i) (hle j)) (hle k))) h0
    rw [map_mul, resG_resG, resG_resG, resG_resG] at h1
    exact (congrArg₂ (· * ·) (resG_resG _ _ _) (resG_resG _ _ _)).trans
      (h1.trans (resG_resG _ _ _).symm)
end GlobalTheory.TriangularFrames
