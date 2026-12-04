-- Prove2me | solution 1 for GlobalTheory.WeylGL.dosetInd_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:57:55.122238+00:00
-- url     : https://prove2.me/submissions/266eb9b8-4347-453b-b854-5895cae22686

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsMulMinusculeTopTermStatement
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Theorems.hex_38.hex_a9.Thm_GlobalTheory_WeylGL_dosetInd_of_mem
import Theorems.hex_59.hex_54.Thm_GlobalTheory_WeylGL_dosetInd_of_not
import Theorems.hex_a2.hex_8f.Thm_Formalism_UG_P_dosetInd_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.WeylGL
variable {G : Type} [Group G] {K : Subgroup G}
namespace GlobalTheory.WeylGL
theorem _root_.solution {g x : G} (h : ∃ a ∈ K, ∃ b ∈ K, x = a * g * b) : dosetInd ℂ K x = dosetInd ℂ K g := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  funext y
  by_cases hy : ∃ c ∈ K, ∃ d ∈ K, y = c * g * d
  · rw [dosetInd_of_mem hy, dosetInd_of_mem]
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨c * a⁻¹, K.mul_mem hc (K.inv_mem ha), b⁻¹ * d, K.mul_mem (K.inv_mem hb) hd, by group⟩
  · rw [dosetInd_of_not hy, dosetInd_of_not]
    rintro ⟨c, hc, d, hd, rfl⟩
    exact hy ⟨c * a, K.mul_mem hc ha, b * d, K.mul_mem hb hd, by group⟩
end GlobalTheory.WeylGL
