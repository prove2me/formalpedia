-- Prove2me | Definitions.hex_b1.hex_fe.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIccProfile
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIccProfile
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:10:27.139618+00:00
-- url     : https://prove2.me/theorems/b1feab5c-064d-587b-83f0-388b5876e193
-- title:
--   Endpoint-clamped weighted perturbation profile
-- statement:
--   Let $T,r,\eta\geq 0$ and $R,c,h\in\mathbb R$. For the extended trajectory $u$ and a bounded uniformly continuous reference profile $W$, define $f_a(y)=u(a,y+ca)-W(y)$ and let $w_{\eta,R}$ be the cap weight. With $Q_{\eta,h}$ denoting the conjugated spatial difference quotient, the clamped profile is
--   $$
--   P(s,x)=\sqrt{w_{\eta,R}(x)}\,Q_{\eta,h}f_{a(s)}(x),\qquad a(s)=\min\{r,\max\{0,s\}\}.
--   $$
--   An auxiliary fact gives square integrability of $P(s,\cdot)$ for every real $s$ if $w_{\eta,R}|Q_{\eta,h}f_a|^2$ is integrable for every $a\in[0,r]$. Given square integrability at every real time, the bundle defines the corresponding $L^2(\mathbb R)$ profile.
--
--   The clamping extends data from the closed time window to a single Hilbert-space history on $\mathbb R$ without changing either endpoint slice.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQIccProfile.lean, lines 18-92, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_88.hex_5c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2History
import Definitions.hex_e7.hex_0e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQProfile
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
def capWeightedCoMovingRawDQBUCHistoryIcc
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (s : ℝ) : WholeLineBUC :=
  capWeightedCoMovingRawDQBUCHistory hT eta R c h heta Traj W
    (Set.projIcc 0 r hr s)
@[simp] theorem capWeightedCoMovingRawDQBUCHistoryIcc_of_mem
    {T r s : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hs : s ∈ Set.Icc (0 : ℝ) r) :
    capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W s =
      capWeightedCoMovingRawDQBUCHistory
        hT eta R c h heta Traj W s := by
  simp only [capWeightedCoMovingRawDQBUCHistoryIcc]
  rw [Set.projIcc_of_mem hr hs]
theorem capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x : ℝ =>
      capWeight eta R x *
        |rawSpatialDifferenceQuotient eta h (fun y =>
          (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) - W.1 y) x| ^ 2)
      volume) :
    ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W s).1 x ^ 2) volume := by
  intro s
  let q : ℝ := Set.projIcc 0 r hr s
  have hq : q ∈ Set.Icc (0 : ℝ) r := by
    simpa only [q] using (Set.projIcc 0 r hr s).property
  refine (hraw q hq).congr (ae_of_all _ fun x => ?_)
  rw [show capWeightedCoMovingRawDQBUCHistoryIcc
      hT hr eta R c h heta Traj W s =
        capWeightedCoMovingRawDQBUCHistory
          hT eta R c h heta Traj W q by rfl]
  change capWeight eta R x *
      |rawSpatialDifferenceQuotient eta h (fun y =>
        (wholeLineBUCTrajectoryExtend hT Traj q).1 (y + c * q) - W.1 y) x| ^ 2 =
    (capWeightedCoMovingRawDQBUCHistory
      hT eta R c h heta Traj W q).1 x ^ 2
  rw [capWeightedCoMovingRawDQBUCHistory_apply]
  unfold capWeightedCoMovingRawDQScalar
  exact (capWeightSqrt_mul_sq_eq eta R x _).symm
/-- Canonical `L²` history obtained from the finite-window raw cap data. -/
def capWeightedCoMovingRawDQL2ProfileIcc
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 ≤ r)
    (eta R c h : ℝ) (heta : 0 ≤ eta)
    (Traj : WholeLineBUCTrajectory T) (W : WholeLineBUC)
    (hraw2 : ∀ s, Integrable (fun x : ℝ =>
      (capWeightedCoMovingRawDQBUCHistoryIcc
        hT hr eta R c h heta Traj W s).1 x ^ 2) volume) :
    ℝ → WholeLineRealL2 :=
  wholeLineRealL2Section
    (fun s x => (capWeightedCoMovingRawDQBUCHistoryIcc
      hT hr eta R c h heta Traj W s).1 x)
    (fun s => (capWeightedCoMovingRawDQBUCHistoryIcc
      hT hr eta R c h heta Traj W s).1.continuous.aestronglyMeasurable)
    hraw2
end Chemotaxis.Paper1
end
end


