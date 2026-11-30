-- Prove2me | Definitions.hex_d8.hex_41.Def_BianchiIX_Dynamics_Events
-- name    : BianchiIX_Dynamics_Events
-- status  : Definition
-- author  : @trppppp
-- created : 2026-11-04T22:16:50.779131+00:00
-- url     : https://prove2.me/theorems/d841a9fe-8954-4bbd-8a6c-4436916b4825
-- title:
--   The event rate and the time and endpoint differentials
-- statement:
--   For real variables $p,s,a,b,c$, set
--   $$K=a^2+b^2+c^2-2(ab+bc+ca),\qquad S=p^2+s^2,\qquad C=S+K.$$
--   The shear components and wall rates are
--   $$P=Kp-2a^2+b^2+c^2+ab-2bc+ac,$$
--   $$Q=Ks+\sqrt{3}(-b^2+c^2+ab-ac),$$
--   $$r_1=-S+2p,\qquad r_2=-S-p+\sqrt{3}s,\qquad r_3=-S-p-\sqrt{3}s.$$
--   These functions define the normalized vacuum Bianchi IX vector field
--   $(P,Q,r_1a,r_2b,r_3c)$.
--
--   Let $X=\mathbb R^5$ with coordinates $x=(p,s,a,b,c)$ and the sup norm. Write
--   $$F(x)=(P,Q,r_1a,r_2b,r_3c),\qquad \mathcal C(x)=C(p,s,a,b,c),$$
--   and let $W=\{(p,s,a,b,c)\in X:a>0,\ b>0,\ c>0\}$.
--
--   Write $N_1(x)=a$, $N_2(x)=b$, and $N_3(x)=c$. For initial data $(x_0,t_0)$,
--   let $I_{\max}(x_0,t_0)$ be the union of all open convex domains of solutions
--   with these initial data, and let $\alpha_{x_0,t_0}$ be their compatible curve.
--   A solution $S$ has such a domain $I_S$, a curve $\alpha_S$, and
--   $\alpha_S(t_0)=x_0$.
--
--   Let $\mathcal L(X,X)$ be the continuous linear operators on $X$ and set
--   $$A(x)=dF_x,\qquad \widetilde F(x,J)=(F(x),A(x)\circ J).$$
--
--   For a fixed initial time $t_0$, put
--   $$\mathcal D_{t_0}=\{(x,t):t\in I_{\max}(x,t_0)\},\qquad
--   \Phi_{t_0}(x,t)=\alpha_{x,t_0}(t),\qquad
--   J_{x,t_0}(t)=d_x\Phi_{t_0}(x,t).$$
--
--   For $g:X\to\mathbb R$ and $p=\Phi_{t_0}(x,t)$, define
--   $$\rho=dg_p(F(p)),\qquad L=-\rho^{-1}\,dg_p\circ J_{x,t_0}(t),$$
--   $$H(v)=J_{x,t_0}(t)v+L(v)F(p).$$
--   The reciprocal in these total definitions has $0^{-1}=0$.
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Dynamics/Events.lean

import Definitions.hex_46.hex_2a.Def_BianchiIX_Dynamics_Normalized
import Definitions.hex_30.hex_8e.Def_BianchiIX_Dynamics_MaximalFlow
import Definitions.hex_e7.hex_1f.Def_BianchiIX_Dynamics_Linearization
import Definitions.hex_86.hex_d4.Def_BianchiIX_Dynamics_FlowDifferential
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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section

namespace BianchiIX

open Set Filter Metric
open scoped Topology

def normalizedEventRate (g : NormalizedState → ℝ) (x : NormalizedState) (t₀ t : ℝ) : ℝ :=
  fderiv ℝ g (normalizedMaxCurve x t₀ t) (normalizedField (normalizedMaxCurve x t₀ t))

def normalizedEventTimeDifferential (g : NormalizedState → ℝ) (x : NormalizedState) (t₀ t : ℝ) :
    NormalizedState →L[ℝ] ℝ :=
  -(normalizedEventRate g x t₀ t)⁻¹ •
    (fderiv ℝ g (normalizedMaxCurve x t₀ t)).comp (normalizedFlowDifferential x t₀ t)

def normalizedEventDifferential (g : NormalizedState → ℝ) (x : NormalizedState) (t₀ t : ℝ) :
    NormalizedVariation :=
  normalizedFlowDifferential x t₀ t +
    (normalizedEventTimeDifferential g x t₀ t).smulRight (normalizedField (normalizedMaxCurve x t₀ t))









end BianchiIX


