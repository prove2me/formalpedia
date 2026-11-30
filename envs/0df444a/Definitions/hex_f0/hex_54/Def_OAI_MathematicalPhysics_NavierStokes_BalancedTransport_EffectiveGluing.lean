-- Prove2me | Definitions.hex_f0.hex_54.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveGluing
-- name    : OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveGluing
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T04:04:27.339434+00:00
-- url     : https://prove2.me/theorems/f054751c-9d51-4f4f-9f9c-bb4f8eae9218
-- title:
--   Elementary pieces of an effective velocity family
-- statement:
--   This is part of the construction of smooth forced incompressible Navier–Stokes flows on $\mathbb R^3$ whose fluid particles simulate a Turing machine: a fixed particle enters a fixed box exactly when the machine halts. A field is a function $v(t,x)$ of time $t\in\mathbb R$ and position $x\in\mathbb R^3$, and a velocity is a field with values in $\mathbb R^3$.
--
--   1. **Rational floor and phase.** For rational $q\ge0$, the floor $\lfloor q\rfloor$ is computed from numerator and denominator. The phase of $q$ is $q$ if $q<1$ and $q-\lfloor q\rfloor$ otherwise.
--   2. **Rational arguments.** The rational vector $(t,x,p)\in\mathbb Q^{4+d}$.
--   3. **Elementary pieces.** Fix two parametrized velocities: a loading part $L(p)$ and a template $V(p)$. Fix also rational parameters $\kappa(n)\in\mathbb Q^d$ indexed by codes $n$. A family $F$ of velocities, one for each machine $M$ and input $w$, is built from these pieces when, for every $t\ge0$ and with $p=\kappa(\mathrm{code}(M,w))$:
--      - if $t<1$, $F(M,w)$ agrees with $L(p)$ on a neighbourhood of $t$;
--      - if $t\ge1$, $F(M,w)$ agrees near $t$ with the shifted template $s\mapsto V(p)(s-\lfloor t\rfloor)$.
--   4. **Grid radius.** $C+1+\sum_i|\mathrm{num}(x_i)|$ for a rational point $x$ and a bound $C$.
--
--   Gluing results show that such families are effective when $L$, $V$ and $\kappa$ are.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/EffectiveGluing.lean

-- Generated from openai/math@1581d4c lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/EffectiveGluing.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the BalancedThreeStack mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity
import Definitions.hex_7d.hex_ed.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RhoAlgorithms
import Definitions.hex_ed.hex_de.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveLog
import Definitions.hex_b8.hex_1b.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericPrograms
import Definitions.hex_6b.hex_20.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ComputabilityRules
import Definitions.hex_17.hex_b0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MachineRecursion
import Definitions.hex_23.hex_96.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FiniteSimulator
import Definitions.hex_46.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_UniversalInput
import Definitions.hex_50.hex_45.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericBounds
import Definitions.hex_62.hex_61.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericEvaluation
import Definitions.hex_97.hex_cc.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericDifferentiation
import Definitions.hex_1c.hex_4c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericScopes
import Definitions.hex_be.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericJets
import Definitions.hex_bf.hex_d5.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericAlgebra
import Definitions.hex_54.hex_c7.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Elementary
import Definitions.hex_71.hex_72.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergyCurve
import Definitions.hex_48.hex_07.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Sobolev
import Definitions.hex_da.hex_26.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergySlice
import Definitions.hex_8e.hex_5c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Loading
import Definitions.hex_9a.hex_0d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Periodic
import Definitions.hex_51.hex_4a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Motion
import Definitions.hex_ca.hex_79.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Parking
import Definitions.hex_24.hex_5d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Deformation
import Definitions.hex_0a.hex_7e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryMotion
import Definitions.hex_71.hex_1f.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryCalculus
import Definitions.hex_71.hex_02.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderSimulation
import Definitions.hex_b9.hex_84.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MachineHalting
import Definitions.hex_89.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Bridge
import Definitions.hex_e4.hex_b0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MotionField
import Definitions.hex_7f.hex_c4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompiledGeometry
import Definitions.hex_f3.hex_bd.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryJets

-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

noncomputable section
namespace BalancedTransport.Effectivity
open BalancedTransport.Geometry Set Filter
open scoped Topology

def rationalNatFloor (q : ℚ) : ℕ := q.num.toNat / q.den

def rationalPhase (q : ℚ) : ℚ := if q < 1 then q else q - rationalNatFloor q

def fieldRationalArgs {d : ℕ} (p : Fin d → ℚ) (t : ℚ) (x : Fin 3 → ℚ) :
    Fin (4+d) → ℚ := Fin.addCases (Fin.cases t x) p

def ElementaryPieces {d : ℕ} (L V : (Fin d → ℝ) → Velocity)
    (κ : ℕ → Fin d → ℚ) (F : Family Velocity) : Prop :=
  ∀ M w t, 0 ≤ t →
    if t < 1 then
      F M w =ᶠ[𝓝 t] L (fun i => (κ (inputCode M w) i : ℝ))
    else F M w =ᶠ[𝓝 t]
      (fun s => V (fun i => (κ (inputCode M w) i : ℝ)) (s - (⌊t⌋ : ℤ)))

def gridRadius (C : ℕ) (x : Fin 3 → ℚ) : ℕ := C + 1 + ∑ i, (x i).num.natAbs

end BalancedTransport.Effectivity
end

end OAI


