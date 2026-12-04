-- Prove2me | solution 1 for Formalism.IndefR.U2.u2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:57:52.47915+00:00
-- url     : https://prove2.me/submissions/5fc77d3d-b0d4-48ab-a292-d04afbe0c926

import Mathlib
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Definitions.hex_aa.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_Decomp
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat
import Definitions.hex_f9.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_UnitaryTwoPackage
import Theorems.hex_97.hex_f1.Thm_Formalism_IndefR_U2_decompOfNormal
import Theorems.hex_33.hex_11.Thm_Formalism_IndefR_U2_eig0Of
import Theorems.hex_f4.hex_18.Thm_Formalism_IndefR_U2_eigCOf
import Theorems.hex_0c.hex_35.Thm_Formalism_IndefR_U2_typ0Of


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
theorem _root_.solution : @UnitaryTwoStatement K _ _ _ G _ _ Pl0 I0 Ty T m := by
  intro A3 X s P0 ψ0 P1 ψ1 Dc Sp Zsc hW gW hOk hKL hJL hRZ hOkH hHT hGU hGE hLev hParts hOnto
  have hEigC := eigCOf A3 X s P0 ψ0 P1 ψ1 Dc Sp Zsc hW gW decompOfNormal hOk hKL hJL hRZ hOkH hHT hGU hGE
    hLev hOnto
  exact ⟨eig0Of A3 X s P0 ψ0 P1 ψ1 hW decompOfNormal hOk hKL hJL hOkH hEigC,
    typ0Of A3 X P0 ψ0 P1 ψ1 hW hHT hParts⟩
end Formalism.IndefR.U2
