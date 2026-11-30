-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_exists_div_b61b1510ced9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:23:01.245052+00:00
-- url     : https://prove2.me/submissions/de58e9a3-5466-4729-b9ef-503c647fd855

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
import Theorems.hex_09.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_act_mk_02fe0a55bc09
import Theorems.hex_fa.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mk_05442431f1a1
import Theorems.hex_ad.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_smulS_779635a34a0c
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_80.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_mul_cbf4b44d761d
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}
variable (T : Submonoid (MRingOver S ι))
variable {T}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
theorem _root_.solution (hW : W ≤ Module.annihilator (MRingOver S ι) M) {𝓜 : (K → ℤ) → Submodule S M}
    (h𝓜 : KH.IsMGraded S ι 𝓜) {d n : K → ℤ} (I : ∀ k, Finset (ι k)) (P N : MRingOver S ι)
    (hP : P ∈ KH.cellMon S I) (hN : N ∈ KH.cellMon S I) (hPh : IsMultiHomog P fun k => (n k).toNat)
    (hNh : IsMultiHomog N fun k => (-n k).toNat) {x : LocalizedModule (KH.cellMon S I) M}
    (hx : x ∈ KH.locPart ι 𝓜 (KH.cellMon S I) (d + n)) :
    ∃ y ∈ KH.locPart ι 𝓜 (KH.cellMon S I) d,
      locMul _ hW (LocalizedModule.mk (Ideal.Quotient.mk W P) ⟨N, hN⟩) y = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, s, e, hs, hm, rfl⟩ := hx
    refine ⟨LocalizedModule.mk (N • m) (⟨P, hP⟩ * s), Submodule.subset_span ⟨N • m, ⟨P, hP⟩ * s,
      (fun k => (n k).toNat) + e, by simpa using GenTwistGenerated.isMultiHomog_mul hPh hs, ?_, rfl⟩, ?_⟩
    · have := h𝓜.2 _ _ N m hNh hm
      convert this using 2
      funext k
      have := Int.toNat_sub_toNat_neg (n k)
      simp only [Pi.add_apply, Nat.cast_add]
      omega
    · rw [locMul_mk, act_mk]
      refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul, smul_smul]
      congr 1
      ring
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨y₁, hy₁, e₁⟩ := h₁
    obtain ⟨y₂, hy₂, e₂⟩ := h₂
    exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [map_add, e₁, e₂]⟩
  | smul c x _ h =>
    obtain ⟨y, hy, e⟩ := h
    exact ⟨c • y, Submodule.smul_mem _ c hy, by rw [(locMul_smulS _ hW c _ y).2, e]⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
