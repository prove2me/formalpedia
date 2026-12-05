-- Prove2me | solution 1 for GlobalTheory.IsoCompl.orth_of_T_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:40:34.811398+00:00
-- url     : https://prove2.me/submissions/4cfff513-4c4a-4d28-835f-bfde57a85790

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_0f.hex_0e.Thm_GlobalTheory_IsoCompl_hO_emb
import Theorems.hex_6c.hex_ba.Thm_GlobalTheory_MixModel_symplO_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
open GlobalTheory.MixModel
variable {D : D7} (V W : HSp D) {a b : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E)
  (Q : Matrix (Fin b) (Fin V.rank) D.host.E)
theorem solution (x : WO V W) (h : (Pᴴ * W.gram).map (incA D) * x * (V.gram⁻¹ * Qᴴ).map (incA D) = 0)
    (y : Mx D a b) : symplO V W x (GlobalTheory.IsoMean.emb V W P Q y) = 0 := by
  rw [symplO_eq, hO_emb, h, Matrix.mul_zero, Matrix.trace_zero, mul_zero, map_zero]
