-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_mplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:06:13.40101+00:00
-- url     : https://prove2.me/submissions/44a5fb5a-e1f1-42af-a720-914ce8ffc846

import Mathlib
import Definitions.hex_2e.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixMapLoc
import Definitions.hex_25.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GeneratorMemLocalLatticeBackward
import Theorems.hex_a6.hex_d7.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_generator_mem_local_lattice_forward
import Theorems.hex_63.hex_5b.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_generator_mem_local_lattice_backward
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_0a.hex_7b.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_fO_apply
import Theorems.hex_8a.hex_cb.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_Mfix_map
import Theorems.hex_4e.hex_5e.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_le_locP
import Theorems.hex_24.hex_63.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_mplus_eq
import Theorems.hex_fa.hex_91.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_le
import Theorems.hex_8d.hex_67.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_mono
import Theorems.hex_07.hex_47.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_gmap_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V} {g : ℕ} {F : LFlag S r T} {x y : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}
  {ξ ξ' : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (hFl : IsLift Λ F) (hFc : IsFixedConv Λ g F)
    (hxl : IsLift Λ x) (hxc : IsFixedConv Λ g x) (hyc : IsFixedConv Λ g y) (hn : n ∈ NLam Λ F)
    (hm : m ∈ NLam Λ x) (hfr : ∀ a, frame y a = n (m (frame x a))) (hξ : AdmWit Λ g F x ξ)
    (hξ' : AdmWit Λ g F y ξ') (hP : (g : 𝓞 E) ∈ P.asIdeal) :
    (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F y ξ') =
      Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Formalism.HermitianLatticesTheory.gmap n (Mplus Λ g F x ξ))) := by
  haveI := P.isPrime
  have hMfix_sub : ∀ v ∈ gpMfix Λ F, v ∈ Formalism.HermitianLatticesTheory.gmap n (Mplus Λ g F x ξ) := by
    intro v hv
    rw [mem_gmap_iff, gp_mplus_eq]
    exact Submodule.mem_sup_left (gp_Mfix_map hFl (nlam_inv hn) v hv)
  apply le_antisymm
  · refine locP_le _ ?_
    rw [gp_mplus_eq]
    refine sup_le (fun v hv => gp_le_locP _ _ (hMfix_sub v hv)) (Submodule.span_le.2 ?_)
    rintro _ ⟨b, rfl⟩
    refine locP_mono _ (sup_le (fun v hv => hMfix_sub v hv) (Submodule.span_le.2 ?_))
      (generator_mem_local_lattice_forward P hFl hFc hxl hxc hn hm hfr hξ hξ' hP b)
    rintro _ ⟨a, rfl⟩
    show n (gpGen g F x ξ a) ∈ Formalism.HermitianLatticesTheory.gmap n (Mplus Λ g F x ξ)
    rw [mem_gmap_iff, LinearEquiv.symm_apply_apply, gp_mplus_eq]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, rfl⟩)
  · refine locP_le _ ?_
    intro v hv
    rw [mem_gmap_iff] at hv
    have key : Mplus Λ g F x ξ ≤ (Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F y ξ')).comap (fO n) := by
      rw [gp_mplus_eq (F' := x)]
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · intro w hw
        rw [Submodule.mem_comap, fO_apply, gp_mplus_eq]
        exact gp_le_locP _ _ (Submodule.mem_sup_left (gp_Mfix_map hFl hn w hw))
      · rintro _ ⟨b, rfl⟩
        show n (gpGen g F x ξ b) ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F y ξ')
        rw [gp_mplus_eq]
        exact generator_mem_local_lattice_backward P hFl hFc hxl hxc hyc hn hm hfr hξ hξ' hP b
    have h1 := key hv
    rw [Submodule.mem_comap, fO_apply, LinearEquiv.apply_symm_apply] at h1
    exact h1
end PI.TermAttrConst.UnitaryGroupMassFormula
