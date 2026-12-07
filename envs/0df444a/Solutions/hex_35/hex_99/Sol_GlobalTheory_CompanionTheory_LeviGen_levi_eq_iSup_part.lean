-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.levi_eq_iSup_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:47.748095+00:00
-- url     : https://prove2.me/submissions/2a218822-7e71-4f7e-8c7e-2c485c98359b

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_20.hex_60.Thm_GlobalTheory_CompanionTheory_LeviGen_sum_ind_block
import Theorems.hex_8a.hex_ec.Thm_GlobalTheory_CompanionTheory_LeviGen_mulVec_col
import Theorems.hex_f1.hex_78.Thm_GlobalTheory_CompanionTheory_LeviGen_adFrame
import Theorems.hex_e3.hex_f0.Thm_GlobalTheory_CompanionTheory_LeviGen_isComm_upTo
import Theorems.hex_39.hex_5c.Thm_GlobalTheory_CompanionTheory_LeviGen_exists_uPart
import Theorems.hex_d6.hex_94.Thm_GlobalTheory_CompanionTheory_LeviGen_exists_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_7b.Thm_GlobalTheory_CompanionTheory_LeviGen_IsComm_comm_prj
import Theorems.hex_5a.hex_c4.Thm_GlobalTheory_CompanionTheory_LeviGen_ind_mul_self
import Theorems.hex_36.hex_f8.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_add
import Theorems.hex_b9.hex_e8.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_one_left
import Theorems.hex_3d.hex_92.Thm_GlobalTheory_CompanionTheory_LeviGen_prj_mul_prj
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ)
    (X Y : Matrix (Fin n) (Fin r) E), GlobalTheory.SiegelSet.IsWittFrame σ J X Y → ∀ T : Finset (Fin r),
    levi σ J X Y T = ⨆ i, part σ J X Y T i := by
  intro F E _ _ _ _ _ σ h n J hJ r X Y hW T
  obtain ⟨fxx, fyy, fxy, fyx, fJ⟩ := adFrame h hJ hW
  refine le_antisymm (fun g hg => ?_) (iSup_le fun i => ?_)
  · obtain ⟨mT, hmT, emT⟩ := exists_sum h hJ hW hg (subset_refl T)
    obtain ⟨mW, hmW, emW⟩ := exists_uPart h hJ hW hg
    rw [sum_ind_block] at emT
    set P := prj (sigR (AF F) σ) (adMat F J) (adMat F X) (adMat F Y) (ind (upTo T)) with hPdef
    have hP : P * P = P := by rw [hPdef, prj_mul_prj fxx fyy fxy fyx, ind_mul_self]
    have hc : (matHom _ σ J g).1 * P = P * (matHom _ σ J g).1 := (isComm_upTo h hJ hW hg subset_rfl).comm_prj
    have h0 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, hP, Matrix.one_mul, sub_self]
    have e : (matHom _ σ J (mW * mT)).1 = (matHom _ σ J g).1 := by
      rw [map_mul, Units.val_mul, emW, emT, onPart_add h0 hc, sub_add_cancel, onPart_one_left]
    have : mW * mT = g := Subtype.ext (Units.ext e)
    rw [← this]
    exact mul_mem (Subgroup.mem_iSup_of_mem none hmW) hmT
  · cases i with
    | none =>
      intro m hm
      have key : ∀ (C : Matrix (Fin n) (Fin r) E) (k : Fin r), k ∈ T →
          (∀ y ∈ colSpan F C (upTo T), (matHom _ σ J m).1 *ᵥ y = y) → m ∈ frameStab σ J (initCols C k) ⊤ := by
        intro C k hk hC
        refine ⟨1, Subgroup.mem_top _, ?_⟩
        rw [Units.val_one, Matrix.mul_one]
        refine Matrix.transpose_injective (funext fun j => ?_)
        rw [← mulVec_col]
        exact hC _ (Submodule.subset_span ⟨Fin.castLE k.2 j, ⟨k, hk, Fin.le_iff_val_le_val.2 (Nat.lt_succ_iff.1 j.2)⟩, rfl⟩)
      refine Subgroup.mem_iInf.2 fun k => Subgroup.mem_iInf.2 fun hk => Subgroup.mem_inf.2
        ⟨key X k hk fun y hy => hm y (Submodule.mem_sup_left hy),
          key Y k hk fun y hy => hm y (Submodule.mem_sup_right hy)⟩
    | some k => exact inf_le_left
end GlobalTheory.CompanionTheory.LeviGen
