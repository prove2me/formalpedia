-- Prove2me | solution 1 for P2M_Formalism_IndefR_Cx_EigenprojectionMatrices_toLin__sub_pow_31b870d3965b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:24:30.346524+00:00
-- url     : https://prove2.me/submissions/42539a59-9637-4a80-823b-a586fec86fa5

import Mathlib
import Definitions.hex_a0.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutE
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting
open Formalism.IndefR.Cx.EigenprojectionMatrices
variable {K : Type} [Field K] {I : Type} {N' : ℕ}
namespace Formalism.IndefR.Cx.EigenprojectionMatrices
theorem _root_.solution (M : Matrix (Fin N') (Fin N') K) (c : K) (m : ℕ) (u : Fin N' → K) :
    ((Matrix.toLin' M - c • (1 : Module.End K (Fin N' → K))) ^ m) u = ((M - c • 1) ^ m) *ᵥ u := by
  have h1 : Matrix.toLin' M - c • (1 : Module.End K (Fin N' → K)) = Matrix.toLinAlgEquiv' (M - c • 1) := by
    rw [map_sub, map_smul, map_one]; rfl
  rw [h1, ← map_pow]; rfl
end Formalism.IndefR.Cx.EigenprojectionMatrices
