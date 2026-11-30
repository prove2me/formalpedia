-- Prove2me | Definitions.hex_44.hex_84.Def_BianchiIX_Dynamics_ProjectiveState
-- name    : BianchiIX_Dynamics_ProjectiveState
-- status  : Definition
-- author  : @trppppp
-- created : 2026-11-04T21:03:59.72987+00:00
-- url     : https://prove2.me/theorems/44841585-bc02-4223-b493-2874dae4c84f
-- title:
--   Projective states and the two coordinate maps
-- statement:
--   For real variables $p,s,a,b,c$, set
--   $$K=a^2+b^2+c^2-2(ab+bc+ca),\qquad S=p^2+s^2,\qquad C=S+K.$$
--   The shear components and wall rates are
--   $$P=Kp-2a^2+b^2+c^2+ab-2bc+ac,$$
--   $$Q=Ks+\sqrt{3}(-b^2+c^2+ab-ac),$$
--   $$r_1=-S+2p,\qquad r_2=-S-p+\sqrt{3}s,\qquad r_3=-S-p-\sqrt{3}s.$$
--   These functions define the normalized vacuum Bianchi IX vector field
--   $(P,Q,r_1a,r_2b,r_3c)$.
--   For $y=(m,u,v,w)\in\mathbb R^4$, define
--   $$K(u,v,w)=u^2+v^2+w^2-2(uv+vw+wu),\qquad \kappa=u(v+w-u),$$
--   $$F_m=-v^2+w^2+u(v-w)-m\kappa,\qquad
--   F_u=\tfrac12(1-m^2-(v-w)^2+u^2)u,$$
--   $$F_v=(m-1-\kappa)v,\qquad F_w=(-m-1-\kappa)w,\qquad
--   F=(F_m,F_u,F_v,F_w),$$
--   and $E(m,v)=(m-1)^2+v^2$.
--
--   For $x=(p,s,a,b,c)$, put
--   $$\psi(p,z)=\frac{\sqrt3\,z}{1+p},\qquad
--   \Pi(x)=(\psi(p,s),\psi(p,a),\psi(p,b),\psi(p,c)).$$
--   For $y=(m,u,v,w)$, set $D(y)=3+m^2+K(u,v,w)$ and
--   $$\Xi_A(y)=\left(A-1,\frac{Am}{\sqrt3},\frac{Au}{\sqrt3},
--   \frac{Av}{\sqrt3},\frac{Aw}{\sqrt3}\right),\qquad
--   \Xi(y)=\Xi_{6/D(y)}(y).$$
--   Write $N(x)=(P,Q,r_1a,r_2b,r_3c)$ for the normalized vector field
--   and $\mathcal C(x)=C(p,s,a,b,c)$ for its constraint.
--
--   The normalized and projective state spaces are $\mathbb R^5$ and $\mathbb R^4$
--   with their finite-product norms. The maps $\Pi,\Xi,D,F$ act on these state spaces.
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Dynamics/ProjectiveState.lean

import Definitions.hex_46.hex_2a.Def_BianchiIX_Dynamics_Normalized
import Definitions.hex_42.hex_57.Def_BianchiIX_Algebra_Projective
import Definitions.hex_e4.hex_2c.Def_BianchiIX_Algebra_Coordinates
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace BianchiIX

abbrev ProjectiveState := Fin 4 → ℝ

def toProjectiveState (x : NormalizedState) : ProjectiveState :=
  ![projectiveCoord (x 0) (x 1), projectiveCoord (x 0) (x 2),
    projectiveCoord (x 0) (x 3), projectiveCoord (x 0) (x 4)]

def projectiveStateDenom (y : ProjectiveState) : ℝ :=
  projectiveDenom (y 0) (y 1) (y 2) (y 3)

def fromProjectiveState (y : ProjectiveState) : NormalizedState :=
  let A := 6 / projectiveStateDenom y
  ![A - 1, A * y 0 / Real.sqrt 3, A * y 1 / Real.sqrt 3,
    A * y 2 / Real.sqrt 3, A * y 3 / Real.sqrt 3]

def projectiveField (y : ProjectiveState) : ProjectiveState :=
  ![phaseVelocity (y 0) (y 1) (y 2) (y 3),
    strongVelocity (y 0) (y 1) (y 2) (y 3),
    activeVelocity (y 0) (y 1) (y 2) (y 3),
    weakVelocity (y 0) (y 1) (y 2) (y 3)]



















end BianchiIX


