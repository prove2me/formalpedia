-- Prove2me | solution 1 for GlobalTheory.TypeOrthogonality.rt_mem_fixN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:07:52.589469+00:00
-- url     : https://prove2.me/submissions/cb6f4b09-21b7-4f7d-90fe-77365ebcfaf3

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Theorems.hex_88.hex_f4.Thm_GlobalTheory_TypeOrthogonality_cong_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate NumberField Formalism.L2 ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.TypeOrthogonality
theorem _root_.solution {N : ℕ} {f : GAf L n → W} (hf : f ∈ fixN L n W N) {κ : GAf L n}
    (hκ : κ ∈ Umax L n) : NG.rt L n κ f ∈ fixN L n W N := by
  intro l hl g
  have := hf _ (cong_conj hκ hl) (g * κ)
  show f (g * l * κ) = f (g * κ)
  rw [← this]; congr 1; group
end GlobalTheory.TypeOrthogonality
