-- Prove2me | solution 1 for GlobalTheory.CompanLoc.compan_le_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:04:40.761752+00:00
-- url     : https://prove2.me/submissions/a6dd8273-829d-4bda-a91a-8572fc52deee

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
import Theorems.hex_78.hex_3b.Thm_GlobalTheory_CompanLoc_locS_mono
import Theorems.hex_12.hex_68.Thm_GlobalTheory_CompanLoc_span_dual_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F
noncomputable section
open GlobalTheory GlobalTheory.CompanLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.CompanLoc
theorem _root_.solution {R : Ranks} {F : Type} [Field F] [NumberField F] [Algebra F E] (sp : Spaces R F E) {N : ℕ}
    (J : Matrix (Fin N) (Fin N) E) (a : 𝓞 E) (Q : Ideal (𝓞 E)) (Λ Λ₁ : Submodule (𝓞 E) (Fin N → E)) (hfg : Λ₁.FG)
    (h : Λ ≤ Formalism.HermitianLatticesTheory.loc (K := E) Q Λ₁) (h₁ : Λ₁ ≤ Formalism.HermitianLatticesTheory.loc (K := E) Q Λ) :
    compan (sp := sp) J a Λ ≤ Formalism.HermitianLatticesTheory.loc (K := E) Q (compan (sp := sp) J a Λ₁) := by
  have hσ : (sp.cm.sig : E →+* E) = starRingEnd E := RingHom.ext fun _ => rfl
  unfold compan
  rw [hσ]
  apply sup_le
  · exact h.trans (locS_mono _ le_sup_left)
  · rw [Submodule.smul_le]
    intro r hr n hn
    obtain ⟨s, hs, hsn⟩ := span_dual_le J Q Λ Λ₁ hfg h₁ hn
    refine ⟨s, hs, ?_⟩
    rw [smul_comm]
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul hr hsn)
end GlobalTheory.CompanLoc
