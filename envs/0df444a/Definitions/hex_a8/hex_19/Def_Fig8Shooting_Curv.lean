-- Prove2me | Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv
-- name    : Fig8Shooting_Curv
-- status  : Definition
-- author  : @xuanji
-- created : 2026-12-12T15:55:34.965318+00:00
-- url     : https://prove2.me/theorems/a819e868-a1d3-5e48-be0f-afffe03049eb
-- title:
--   Curvature checks for the figure-eight lobe (kernel-evaluable)
-- statement:
--   Two Boolean checks on an a-priori box `B` of the interval shooting checker `Fig8Shooting_Checker` (a box for positions $q_k$ and velocities $v_k$, $k = 0, 1, 2$, of the three bodies over one time step).
--
--   `chkCurvBase B` holds when, using the interval enclosures $\mathrm{acc}_k(B)$ of the Newtonian accelerations, the interval enclosures of the curvature cross products satisfy
--   $$\operatorname{Im}(\bar v_1\, a_1) < 0, \qquad \operatorname{Im}(\bar v_2\, a_2) > 0,$$
--   and the velocity directions satisfy $\operatorname{Re} v_0 > 0$, $\operatorname{Re} v_1 < 0$, $\operatorname{Im} v_2 < 0$ throughout the box. `chkCurvFar B` additionally requires $\operatorname{Im}(\bar v_0\, a_0) < 0$.
--
--   These are the box-level conditions used to show that the right lobe of the figure-eight has curvature of constant sign and a tangent direction that never points straight up, which gives convexity of the lobes. The definitions carry no claims by themselves.
-- source:
--   Own computer-assisted proof of the convexity of the figure-eight lobes (Fujiwara, T. & Montgomery, R., "Convexity of the figure eight solution to the three-body problem", Pacific J. Math. 219 (2005) 271-283, https://arxiv.org/abs/math/0405014); computer-assisted approach in the spirit of Kapela--Zgliczyński, Nonlinearity 16 (2003) 1899-1918

import Definitions.hex_25.hex_33.Def_Fig8Shooting_Checker

/-! Curvature and tangent-direction checks on a-priori boxes for the figure-eight lobe (kernel-evaluable). -/


namespace Fig8C

/-- curvature / tangent-direction checks on an a-priori box -/
def chkCurvBase (B : St) : Bool :=
  decide ((imcI B.v1 (acc1 B)).hi < 0) && decide (0 < (imcI B.v2 (acc2 B)).lo) &&
    decide (0 < B.v0.x.lo) && decide (B.v1.x.hi < 0) && decide (B.v2.y.hi < 0)
def chkCurvFar (B : St) : Bool := chkCurvBase B && decide ((imcI B.v0 (acc0 B)).hi < 0)

end Fig8C


