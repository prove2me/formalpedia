-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.rowAct_rowAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:36:18.094668+00:00
-- url     : https://prove2.me/submissions/de1380d2-c533-48d2-9d2e-3b5420fe7cc7

import Definitions.hex_f4.hex_ad.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_InterpolationHolds
import Definitions.hex_1f.hex_05.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FockRSmulLeft
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.MainNotions.G
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution {R : Type} [CommRing R] {k n : ℕ} (g h : Matrix (Fin k) (Fin k) R) (F : MvPolynomial (Fin k × Fin n) R) :
    rowAct R g (rowAct R h F) = rowAct R (h * g) F :=
  congrArg (fun φ : MvPolynomial (Fin k × Fin n) R →ₐ[R] MvPolynomial (Fin k × Fin n) R => φ F) (rowActMul R k n g h)
end Formalism.L2.PairingIndexBounds.Ent
