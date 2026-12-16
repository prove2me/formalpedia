-- Prove2me | Definitions.hex_44.hex_ee.Def_Chemotaxis_Paper3_IntervalDomainPersistenceMinimalPhysicalMass
-- name    : Chemotaxis_Paper3_IntervalDomainPersistenceMinimalPhysicalMass
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:49:52.797148+00:00
-- url     : https://prove2.me/theorems/44ee92dd-ec1e-55c0-bf66-170e9d9b4b16
-- title:
--   Persistence with Prescribed Positive-Time Mass
-- statement:
--   The persistence statement is formulated on a bounded domain under the restrictions
--   $$
--   a=b=0,\qquad m=1,\qquad \beta\ge1,\qquad 0<\chi_0<\min\{B_\beta/2,\sqrt{B_\beta}\},
--   $$
--   where $B_\beta$ denotes the sensitivity threshold appearing in the statement. Under these restrictions the statement quantifies first over every $u_*>0$ and then over the population and signal profiles $u,v$. The prescribed mass refers to the positive-time orbit rather than to the stored profile at time zero. The accompanying constants on the Neumann unit interval include a critical sensitivity evaluated at the equilibrium pair $u_*$ and $v_*=(\nu/\mu)u_*^\gamma$, an orbit-independent upper bound, and a quantitative resolvent mass gap. The excerpt does not give the full persistence implication or all the constant formulas.
--
--   The formulation identifies which mass enters the persistence hypothesis and supplies the interval constants used to quantify the bounds.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceMinimalPhysicalMass.lean, lines 24-63, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_65.hex_2e.Def_Chemotaxis_Paper3_IntervalDomainMinimalSignalFloor
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- Corrected form of Paper 3, Theorem 2.1(4): the prescribed mass belongs to
the positive-time orbit rather than to the freely stored zero-time slice. -/
def Theorem_2_1_part4_physicalMass
    (D : BoundedDomainData) (p : CM2Params) (C : Paper3Constants D p) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    0 < p.χ₀ →
      p.χ₀ < min (chiBeta p / 2) (Real.sqrt (chiBeta p)) →
        ∀ uStar > 0, ∀ u v : ℝ → D.Point → ℝ,
          PositiveGlobalBoundedSolution D p u v →
          HasEquilibriumMassOnPositiveTimes D u uStar →
            minimalVLowerFormula C.gaussianLowerConst p.γ uStar
                (C.eventualMinimalUBound uStar) ≤
              liminfInfValue D v
/-- Concrete constants whose two Part-4 fields are exactly the proved
orbit-independent upper bound and the quantitative resolver mass gap. -/
def intervalDomainMPhysicalPart4Constants
    (p : CM2Params) : Paper3Constants intervalDomainM p where
  chiCritical := fun uStar =>
    paperCriticalSensitivity unitIntervalNeumannSpectrum p uStar
      (p.ν / p.μ * uStar ^ p.γ)
  chiStrong1 := fun uStar =>
    chiStrong1Formula p uStar (p.ν / p.μ * uStar ^ p.γ)
  chiStrong2 := fun uStar => chiStrong2Formula p uStar
  chiStrong3 := fun uStar =>
    chiStrong3Formula p 0 uStar (p.ν / p.μ * uStar ^ p.γ)
  chiStrong4 := fun uStar => chiStrong4Formula p 0 uStar
  chiMinimal1 := fun uStar =>
    chiMinimal1Formula p 1 uStar
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2
  chiMinimal2 := fun uStar =>
    chiMinimal2Formula p
      (intervalDomainMinimalEventualBoxConstants p uStar).1
      (intervalDomainMinimalEventualBoxConstants p uStar).2
  eventualMinimalUBound := fun uStar =>
    (intervalDomainMinimalEventualBoxConstants p uStar).1
  gaussianLowerConst := unitIntervalResolverMassGapConstant p * p.ν
  gaussianLowerConst_pos :=
    mul_pos (unitIntervalResolverMassGapConstant_pos p) p.hν
end
end Chemotaxis.Paper3
end


