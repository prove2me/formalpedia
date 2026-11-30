-- Prove2me | solution 1 for GlobalTheory.SplitScalar.sum_reps_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:23:48.554264+00:00
-- url     : https://prove2.me/submissions/7cb3d431-c0b9-40a5-917b-89604645e69c

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
import Theorems.hex_88.hex_de.Thm_GlobalTheory_SplitScalar_isHalf_add
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_SplitScalar_isHalf_sub
import Theorems.hex_68.hex_3e.Thm_GlobalTheory_SplitScalar_half_orth
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_31.hex_f6.Thm_GlobalTheory_SplitScalar_heisO_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.SplitScalar
theorem _root_.solution {Λ Λ' : AddSubgroup (WO S T)} {e : AE D} (he : IsSplitIdem D e) {R : Finset (WO S T)}
    (hR : ∀ u ∈ R, u ∈ Λ' ∧ IsHalf e u) (hR' : ∀ u ∈ Λ', IsHalf e u → ∃! v, v ∈ R ∧ u - v ∈ Λ)
    {G : WO S T → ℂ} (hG : ∀ d ∈ Λ, d ∈ Λ' → IsHalf e d → heisO ψ S T d G = G) {a : WO S T} (ha : a ∈ Λ')
    (hae : IsHalf e a) :
    heisO ψ S T a (∑ u ∈ R, heisO ψ S T u G) = ∑ u ∈ R, heisO ψ S T u G := by
  have ex : ∀ u ∈ R, ∃! v, v ∈ R ∧ a + u - v ∈ Λ := fun u hu =>
    hR' _ (add_mem ha (hR u hu).1) (isHalf_add hae (hR u hu).2)
  choose σ hσ hσu using ex
  rw [heisO_sum]
  have hinj : ∀ u₁ h₁ u₂ h₂, σ u₁ h₁ = σ u₂ h₂ → u₁ = u₂ := by
    intro u₁ h₁ u₂ h₂ h
    refine (hR' u₁ (hR u₁ h₁).1 (hR u₁ h₁).2).unique ⟨h₁, by rw [sub_self]; exact zero_mem _⟩ ⟨h₂, ?_⟩
    have := sub_mem (hσ u₁ h₁).2 (hσ u₂ h₂).2
    rwa [h, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] at this
  refine Finset.sum_bij σ (fun u hu => (hσ u hu).1) hinj
    (fun v hv => ?_) fun u hu => ?_
  · obtain ⟨u, hu, h⟩ := Finset.surj_on_of_inj_on_of_card_le σ (fun u hu => (hσ u hu).1)
      (fun u₁ u₂ h₁ h₂ => hinj u₁ h₁ u₂ h₂) le_rfl v hv
    exact ⟨u, hu, h.symm⟩
  · have hv := hR _ (hσ u hu).1
    have hd : IsHalf e (a + u - σ u hu) := isHalf_sub (isHalf_add hae (hR u hu).2) hv.2
    rw [← heisO_add_of_orth ψ S T (half_orth he hae (hR u hu).2)]
    conv_rhs => rw [← hG _ (hσ u hu).2 (sub_mem (add_mem ha (hR u hu).1) hv.1) hd]
    rw [← heisO_add_of_orth ψ S T (half_orth he hv.2 hd), add_sub_cancel]
end GlobalTheory.SplitScalar
