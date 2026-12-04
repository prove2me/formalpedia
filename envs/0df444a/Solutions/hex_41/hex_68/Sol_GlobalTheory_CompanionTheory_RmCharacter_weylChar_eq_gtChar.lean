-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RmCharacter.weylChar_eq_gtChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:09:25.434809+00:00
-- url     : https://prove2.me/submissions/ec55b8a2-7a4d-4462-9779-951f58794f45

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_cd.hex_d0.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_AntitoneOfMemInterl
import Definitions.hex_c6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualWeylModuleInvRationalPointEqConjCharAt
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylCharEqGtChar
import Theorems.hex_62.hex_3c.Thm_GlobalTheory_CompanionTheory_RmCharacter_gtChar_zero
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_CompanionTheory_RmCharacter_wden_ne_zero
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_CompanionTheory_RmCharacter_alt_num
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_CompanionTheory_RmCharacter_alt_den
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_ad.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_gtChar_zero
import Theorems.hex_09.hex_55.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_weylGT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmCharacter
open ReciprocityTheory.ChartRestriction.TR.Weyl PositivityTheory.RgBcC
namespace GlobalTheory.CompanionTheory.RmCharacter
theorem _root_.solution {n : ℕ} (lam : Fin n → ℤ) (hlam : Antitone lam) (t : Fin n → ℂ) (h0 : ∀ a, t a ≠ 0)
    (ht : Function.Injective t) : weylChar lam t = gtChar n lam t := by
  have hnum := weylGT ℂ n lam hlam t h0
  have hden := weylGT ℂ n (0 : Fin n → ℤ) (fun _ _ _ => le_rfl) t h0
  rw [gtChar_zero, mul_one, alt_den] at hden
  rw [alt_num] at hnum
  rw [weylChar, ← hnum, ← hden, mul_div_cancel_left₀ _ (wden_ne_zero ht)]
end GlobalTheory.CompanionTheory.RmCharacter
