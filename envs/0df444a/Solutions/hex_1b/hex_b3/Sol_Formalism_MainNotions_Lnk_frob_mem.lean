-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.frob_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:36:57.927085+00:00
-- url     : https://prove2.me/submissions/2bcd9d97-185c-46ae-95e0-9b7835dce788

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_36.hex_b9.Thm_Formalism_HC_HostAx_galE_bijective
import Theorems.hex_eb.hex_03.Thm_Formalism_MainNotions_LnkBr_exists_prime_over
import Theorems.hex_35.hex_b6.Thm_Formalism_MainNotions_LnkBr_fieldFacts
import Theorems.hex_f8.hex_20.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_exists_prime_over
import Theorems.hex_2d.hex_43.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_fieldFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br NumberField
  IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (p : ℕ) (hp : p.Prime) : frob D p ∈ G.frobSet D p := by
  obtain ⟨P, hP, hL⟩ := exists_prime_over D p hp
  obtain ⟨σ0, hσ0⟩ := (D.host.galE_bijective).2 ((tE D).symm ((AD D).frob p))
  have hex : ∃ σ : D.host.E ≃ₐ[ℚ] D.host.E, ∃ P : Ideal (𝓞 D.host.E),
      P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧ IsArithFrobAt ℤ σ P :=
    ⟨σ0, P, hP, hL, ((fieldFacts D p hp P hP hL σ0).2).2 (by
      rw [hσ0, Equiv.apply_symm_apply, sub_self]; exact AddSubgroup.zero_mem _)⟩
  unfold frob
  rw [dif_pos hex]
  obtain ⟨P', hP', hL', hF⟩ := hex.choose_spec
  exact ⟨P', hP', hL', hex.choose, hF, rfl⟩
end Formalism.MainNotions.Lnk
