-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisJ.jPar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:04:47.554539+00:00
-- url     : https://prove2.me/submissions/0b0f6396-1479-4eeb-b853-05e1eda60821

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_8e.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemStabLine
import Theorems.hex_48.hex_40.Thm_GlobalTheory_CompanionTheory_EisJ_blocks
import Theorems.hex_40.hex_86.Thm_GlobalTheory_CompanionTheory_EisJ_comap_uQ
import Theorems.hex_4a.hex_b0.Thm_GlobalTheory_CompanionTheory_EisJ_compl_inr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisJ
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {A : Ad E R} {ν : 𝔸[F] →+* R} {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ℤˣ}
theorem solution : JPar := by
  intro F E R _ _ _ _ _ _ _ _ _ _ A ε ν r δ α ω ι _ _ i j _ hB hi hJ
  exact ⟨by rw [compl_inr hi], comap_uQ hJ hB.inj hi, fun x hx => blocks hJ hi x hx⟩
