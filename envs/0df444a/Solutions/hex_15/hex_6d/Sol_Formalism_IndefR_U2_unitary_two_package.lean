-- Prove2me | solution 1 for Formalism.IndefR.U2.unitary_two_package
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:14:38.747739+00:00
-- url     : https://prove2.me/submissions/5b36a62e-02e7-4ec3-8d1d-540bbfebb894

import Mathlib
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Definitions.hex_aa.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_Decomp
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat
import Definitions.hex_f9.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_UnitaryTwoPackage
import Theorems.hex_0d.hex_10.Thm_Formalism_IndefR_U2_u2
import Theorems.hex_42.hex_be.Thm_Formalism_IndefR_Rat_ratZOfTests


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
namespace Formalism.IndefR.U2
theorem _root_.solution : @UnitaryTwoPackageStatement K _ _ _ G _ _ Pl0 I0 Ty T m := by
  intro A3 X s P0 ψ0 P1 ψ1 Dc Sp Zsc hW gW hOk hKR hKL hJR hJL hRow hLift hOkH hHT hGU hGE hLev hParts hOnto
  exact u2 A3 X s P0 ψ0 P1 ψ1 Dc Sp Zsc hW gW hOk hKL hJL
    (Formalism.IndefR.Rat.ratZOfTests X (cvOf3 A3 P0 ψ0 P1 ψ1) hKR hKL hJR hJL hRow hLift)
    hOkH hHT hGU hGE hLev hParts hOnto
end Formalism.IndefR.U2
