-- Prove2me | solution 1 for GlobalTheory.MinorWeight.Filt.mul_left
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:48.044083+00:00
-- url     : https://prove2.me/submissions/283049d9-a535-4f69-8bac-f59d963f04d9

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
import Theorems.hex_8a.hex_60.Thm_GlobalTheory_MinorWeight_Filt_bot
import Theorems.hex_d1.hex_1f.Thm_GlobalTheory_MinorWeight_Filt_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight
variable {D : D7} {m n : ℕ}
theorem solution {τ : D.what₂.Tau} {N : ℕ} (P : MvPolynomial (FVar D m n) ℂ) {Q : MvPolynomial (FVar D m n) ℂ}
    (h' : Filt τ N Q) : Filt τ N (P * Q) := by
  simpa using (Filt.bot τ P).mul h'
