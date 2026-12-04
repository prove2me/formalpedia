-- Prove2me | solution 1 for GlobalTheory.UnipLevi.map_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:06:59.289487+00:00
-- url     : https://prove2.me/submissions/00dbf74f-25f0-4807-9ed4-ca532a9feec4

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_57.hex_99.Thm_GlobalTheory_UnipLevi_cT_map_incA
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
namespace GlobalTheory.UnipLevi
theorem _root_.solution {D : D7} {a b d : ℕ} (P : Matrix (Fin a) (Fin b) D.host.E) (G : Matrix (Fin a) (Fin a) D.host.E)
    (Q : Matrix (Fin a) (Fin d) D.host.E) :
    HMul.hMul (HMul.hMul (cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig) (P.map (incA D)))
      (G.map (incA D))) (Q.map (incA D)) =
      (cT (D.sp.cm.sig : D.host.E →+* D.host.E) P * G * Q).map (incA D) := by
  rw [cT_map_incA, ← Matrix.map_mul, ← Matrix.map_mul]
end GlobalTheory.UnipLevi
