-- Prove2me | Definitions.hex_24.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_PrincipalCongruenceMemLevel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:35:21.977297+00:00
-- url     : https://prove2.me/theorems/2421404f-a30c-50ad-a972-149bf8f2d667
-- title:
--   Principal Congruence Mem Level
-- statement:
--   Definitions and structural lemmas for Principal Congruence Mem Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/PrincipalCongruenceMemLevel.lean

import Mathlib
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_6b.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatStmt
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
namespace Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
section Fin
abbrev iE : X.B.I.E →+* X.B.I.E ⊗[X.B.I.F] Af X.B.I.F := Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)
def BA : Matrix (Fin X.B.I.n) (Kap X) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) := (Bm X).map (iE X)
def BA' : Matrix (Kap X) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) := (Bm' X).map (iE X)
end Fin
section Kg
end Kg
section Div
end Div
section Gam
def Gam : Set X.B.I.Ginf :=
  {s | ∃ γ ∈ X.B.I.GFset, γ.1 = s ∧ γ.1 ∈ X.NinfU u ∧ γ.2 ∈ X.NfinU u ∧ γ.2 ∈ X.B.I.Kg X.B.g}
end Gam
section Descent
def Sset (ρ : ℝ) : Set X.B.I.Ginf :=
  Set.univ.pi fun v => (fun g : Formalism.REAL.UJ (X.B.I.ε v) => uMat g) ⁻¹'
    ((fun Z : Matrix (Kap X) (Kap X) ℂ => Bv X v * cay (N0 D) Z * Bv' X v) ''
      (Set.univ.pi fun _ : Kap X => Set.univ.pi fun _ : Kap X => Metric.closedBall (0 : ℂ) ρ :
        Set (Matrix (Kap X) (Kap X) ℂ)))
end Descent
section Main
end Main
end Formalism.L2.SG.Pf.UnipB


