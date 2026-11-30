-- Prove2me | solution 1 for GroundTheory.Global.FirstInequality.finrank_eq_one_of_eventually_splitsCompletely_of_isGalois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:52.349121+00:00
-- url     : https://prove2.me/submissions/85e4506b-248e-4767-b218-b3f06eb82757

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Theorems.hex_4c.hex_af.Thm_GroundTheory_Global_eventually_splitsCompletely_of_tower
import Theorems.hex_0a.hex_8c.Thm_GroundTheory_Global_FirstInequality_finrank_eq_one_of_eventually_splitsCompletely
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Module AdeleBaseChange
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
namespace FirstInequality
theorem _root_.solution
    (hFI : FirstInequality.{u})
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, SplitsCompletely L v) :
    finrank K L = 1 := by
  by_contra hne
  have hnt : Nontrivial Gal(L/K) := by
    rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank]
    have := finrank_pos (R := K) (M := L)
    omega
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(L/K))
  let H := Subgroup.zpowers σ
  have : IsCyclic Gal(L/IntermediateField.fixedField H) := by
    have e : H ≃* Gal(L/IntermediateField.fixedField H) :=
      (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField H).symm).trans
        (IntermediateField.fixingSubgroupEquiv _)
    have : IsCyclic H := Subgroup.isCyclic_zpowers σ
    exact isCyclic_of_surjective e.toMonoidHom e.surjective
  have h1 := hFI.finrank_eq_one_of_eventually_splitsCompletely
    (eventually_splitsCompletely_of_tower K (K' := IntermediateField.fixedField H) h)
  rw [IntermediateField.finrank_fixedField_eq_card, Subgroup.card_eq_one] at h1
  exact hσ (Subgroup.mem_bot.1 (h1 ▸ Subgroup.mem_zpowers σ))
end FirstInequality
end GroundTheory.Global
