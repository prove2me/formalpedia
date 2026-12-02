-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.wd_cobdry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:57:28.300485+00:00
-- url     : https://prove2.me/submissions/b2b72fea-f46f-40ed-a40b-77d825f1ed10

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Definitions.hex_c4.hex_ac.Def_Development_EtaleCohomology_TateTwists_CupflipWdPf
import Definitions.hex_bb.hex_8e.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPfCochain
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_8f.hex_c8.Def_Development_EtaleCohomology_KummerTheory_CupAWCut
import Theorems.hex_de.hex_1d.Thm_LateralTheory_KummerTheory_AW_leibniz
import Theorems.hex_ed.hex_d5.Thm_LateralTheory_KummerTheory_AW_aw_cochain
import Theorems.hex_97.hex_d8.Thm_LateralTheory_EtaleFoundations_isAW_zero_left
import Theorems.hex_a4.hex_8a.Thm_LateralTheory_EtaleFoundations_isAW_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R] {E : Spc} {I J K : Cx R} {n m k : ℤ} {U : Scheme.{0}}
variable (μ : Pair I J K) (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m)
namespace LateralTheory.KummerTheory.AW
theorem _root_.solution : LateralTheory.EtaleFoundations.cupflip_wd_cobdry := by
  rintro R _ I J K μ E n m k hk α β γ h (⟨n', hn, η, hη⟩ | ⟨m', hm, η, hη⟩)
  · subst hn
    obtain rfl : k = n' + m + 1 := by omega
    obtain ⟨θ, hθ⟩ := aw_cochain R μ E rfl η β.1
    refine ⟨n' + m, rfl, θ, ?_⟩
    rw [leibniz R μ rfl η β.1 θ γ.1 0 hθ (by rw [hη]; exact h)
      (by rw [Cocycle.δ_eq_zero]; exact LateralTheory.EtaleFoundations.isAW_zero_right μ _ _), smul_zero, add_zero]
  · subst hm
    obtain rfl : k = n + m' + 1 := by omega
    obtain ⟨θ, hθ⟩ := aw_cochain R μ E rfl α.1 η
    refine ⟨n + m', rfl, n.negOnePow • θ, ?_⟩
    rw [δ_units_smul, leibniz R μ rfl α.1 η θ 0 γ.1 hθ
      (by rw [Cocycle.δ_eq_zero]; exact LateralTheory.EtaleFoundations.isAW_zero_left μ _ _) (by rw [hη]; exact h), zero_add, smul_smul,
      Int.units_mul_self, one_smul]
end LateralTheory.KummerTheory.AW
