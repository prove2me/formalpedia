-- Prove2me | Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:45:37.176641+00:00
-- url     : https://prove2.me/theorems/b7ddf5a4-b84b-4363-9c9e-647d733550fe
-- title:
--   Wu Decay Pf
-- statement:
--   Definitions and structural lemmas for Wu Decay Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
namespace Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
abbrev muS (u : D.what₂.Word) : Measure X.B.I.Ginf := ((X.muN u).prod (X.muH u)).map (fun p => p.1 * p.2)
abbrev mX : X.B.I.Ginf → ℂ := Formalism.L2.SG.ProjRows.mInf X.B.I X.B.σ X.B.w
abbrev coefV (v : InfinitePlace X.B.I.F) : Formalism.REAL.UJ (X.B.I.ε v) → ℂ :=
  fun g => ⟪X.B.w v, X.B.σ v (uMat g) (X.B.w v)⟫_ℂ
def WuDom (u : D.what₂.Word) : Prop :=
  ∃ (C : ℝ≥0∞) (x0 : X.B.I.Ginf), C ≠ ⊤ ∧
    ∀ x, ‖X.Wu u x‖ₑ ≤ C * ∫⁻ s, ‖mX X (x0⁻¹ * (s * x))‖ₑ ∂(muS X u)
def MuSOn (u : D.what₂.Word) : Prop := ∀ᵐ s ∂(muS X u), s ∈ X.SinfU u
def CoefWeighted : Prop :=
  ∀ v, ∫⁻ g, ‖coefV X v g‖ₑ * ENNReal.ofReal (opn (uMat g) ^ N1 X) ∂(Formalism.REAL.muG (X.B.I.ε v)) < ⊤
def MatrixCoefficientIntegrability : Prop := ∀ v, Integrable (coefV X v) (Formalism.REAL.muG (X.B.I.ε v))
def gW (v : InfinitePlace X.B.I.F) (g : Formalism.REAL.UJ (X.B.I.ε v)) : ℝ :=
  ‖coefV X v g‖ * opn (uMat g) ^ N1 X
end Formalism.L2.SG.WuDecayPf


