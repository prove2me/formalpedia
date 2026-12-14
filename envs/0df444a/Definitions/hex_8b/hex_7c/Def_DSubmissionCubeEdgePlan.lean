-- Prove2me | Definitions.hex_8b.hex_7c.Def_DSubmissionCubeEdgePlan
-- name    : DSubmissionCubeEdgePlan
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:50:29.900886+00:00
-- url     : https://prove2.me/theorems/8b7c721f-b940-5912-b69e-717b91c2e9ad
-- title:
--   D module Submission.Cube.EdgePlan
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_d7.hex_a8.Def_DSubmissionMultiscaleBoundaryValue
import Definitions.hex_5d.hex_87.Def_DSubmissionMultiscaleFreeValue2
import Definitions.hex_f4.hex_9f.Def_DSubmissionAdaptiveNativeExplicitChartReadRAM
import Definitions.hex_7e.hex_cc.Def_DSubmissionAdaptiveNativeLinearCoverFamilyRAM
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_2a.hex_e3.Def_DSubmissionMultiscaleEndpointPlain
import Definitions.hex_01.hex_e5.Def_DSubmissionMultiscaleCosetLetters
import Definitions.hex_0a.hex_e8.Def_DSubmissionMultiscaleFreeSides2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false

/-! # The plan and the stage values of one cube edge

One cube edge `X → X ∖ {j}` (or `X → X ∪ {j}`) adds `Q_j` times the row of `X` to the
row of the other vertex. Every row is a one-row bank (`W` labels × `1` × `V`), so the
query-independent parts are those of the multiscale boundary plan at
`src = dst = 0` (`(2t).choose 0 = 1`): root chirp, ingress tree, free endpoint
descriptors, free directory, egress tree and final chirp. Only the query parts get edge
versions with one-query tapes:
* free mixing of key `σ`: the mix plan `((ell, V), 1), spectrum, [(oneRank, routes_j)]`,
  where `routes_j` are the `j`-th routes of `freePlan` and the rank tape `[1]` reads
  source row `0` into destination row `0`;
* charged: the groups of `chargedPrepared` with the one-entry query tape
  `[cq1 Ms j]` (rank `[1]`) and no identity ranks (the empty tape).

Value functions of the three stage programs (all pure; the RAM programs and their
bills are stage D):
* `prepV U = (U, [A_σ])`, `A_σ` the free source-endpoint image of the ingress leaves;
* `mixV j (U, [A_σ]) = (C, [B_σ])`, `C` the charged prepared image of query `j` on `U`,
  `B_σ` the one-query mixing image of `A_σ`;
* `addV`: cellwise sum of both parts;
* `finishV (C, [B_σ])`: destination endpoints, accumulation into the egress leaves,
  egress tree, final chirp, plus `C`;
* `finV row acc = row + finishV acc`. -/

namespace Cube.Edge
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty OAI.PowerSaving.Binary Finset
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data Rectangular)
open Multiscale Multiscale.Shape
noncomputable section

variable {S : Shape} (B : S.Banks) (m f t : ℕ) (hL : Odd S.L)

/-! ## The plan -/

/-- The one-based rank tape of an edge: destination row `0` reads source row `0`. -/
def oneRank : Tape ℕ := Tape.tab 1 fun _ => 1

/-- The `k`-th realized key. -/
def keyAt (k : ℕ) : S.Key := (S.keyList B).getD k ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- Number of realized keys. -/
def nKeys : ℕ := (S.keyList B).length

/-- The source routes of query `j` in the rectangle of `σ` (the `j`-th entry of the
`freePlan` source route tape). -/
def srcRoutes (σ : S.Key) (j : Fin m) : FreeQueryMixingRAM.Routes.T :=
  Tape.tab (2 ^ S.ell σ) fun k =>
    (S.srcRouteOf m f (S.srcHalvesOf B σ (S.srcLabel B σ (unpackLocal (S.ell σ) k))) j).tape

/-- The destination routes of query `j` in the rectangle of `σ`. -/
def dstRoutes (σ : S.Key) (j : Fin m) : FreeQueryMixingRAM.Routes.T :=
  Tape.tab (2 ^ S.ell σ) fun k =>
    (S.dstRouteOf m f (S.dstHalvesOf B σ (S.dstLabel B σ (unpackLocal (S.ell σ) k))) j).tape

/-- The one-query tape of query `j`. -/
def edgeQueries (σ : S.Key) (j : Fin m) : Tape FreeQueryMixingRAM.Query.T :=
  Tape.tab 1 fun _ => (oneRank, srcRoutes B m f σ j, dstRoutes B m f σ j)

/-- The mask spectrum of the rectangle of `σ` (that of `freePlan`). -/
def spectrum (σ : S.Key) : Tape ℂ :=
  Tape.tab (2 ^ S.ell σ) fun k =>
    AdaptiveDFT.AdaptiveLinearCover.walsh (S.maskOf B σ) (unpackLocal (S.ell σ) k) / (2 ^ S.ell σ : ℂ)

/-- The edge mix plan of key `σ` and query `j`. -/
def mixPlan (σ : S.Key) (j : Fin m) : FreeRectangleBoundaryRAM.MixPlan.T :=
  (((S.ell σ, 2 ^ (f * (2 * (m + S.auxDim)))), (2 * t).choose 0), spectrum B σ, edgeQueries B m f σ j)

/-- The one-query charged query of a group. -/
def cq1 (Ms : List S.Label) (j : Fin m) : AdaptiveDFT.ChargedRectangleQueriesRAM.Query.T :=
  ((activeFlags (S := S) j, f * (2 * (m + S.auxDim))), oneRank,
    Tape.tab Ms.length fun l => (S.labelCode (Ms.getD l (S.labelOf 0)),
      (S.srcChartInv m f hL (Ms.getD l (S.labelOf 0)) j).tape))

/-- The one-query charged plan of a group. -/
def chargedPlan1 (g : Finset (Fin S.L) × S.Label) (j : Fin m) :
    AdaptiveDFT.ChargedRectangleBoundaryRAM.Plan.T :=
  let Ms := S.members g
  AdaptiveDFT.ChargedRectangleBoundaryRAM.plan Ms.length ((2 * t).choose 0)
    (2 ^ (f * (2 * (m + S.auxDim))))
    (((ChargedMask.coeff S.r S.p₀ g.1 : ℚ) : ℂ) / (2 : ℂ) ^ ((S.auxDim + 1) * f))
    (Tape.tab 1 fun _ => Tape.tab Ms.length fun l => (dstChart (f := f) hL (Ms.getD l (S.labelOf 0)) j).tape)
    (Tape.tab 1 fun _ => cq1 m f hL Ms j)

/-- The charged prepared plan of query `j`: no identity ranks. -/
def chargedPrepared1 (j : Fin m) : AdaptiveDFT.PreparedGradeBoundaryRAM.Plan.T :=
  (((2 * t).choose 0, 2 ^ (f * (2 * (m + S.auxDim)))),
    (Tape.tab 0 fun _ => 0, S.chargedDirectory,
      Tape.tab (S.chargedGroups).length fun k =>
        (0, chargedPlan1 m f t hL ((S.chargedGroups).getD k (∅, fun _ => 0)) j,
          AdaptiveDFT.FreeRectangleBoundaryRAM.Plan.blank)))

/-- The plan of all edges: the boundary plan at `(0, 0)`, the mix plans indexed by
query then key, and the charged prepared plans indexed by query. -/
abbrev Plan := p Multiscale.BoundaryRAM.Plan
  (p (a (a FreeRectangleBoundaryRAM.MixPlan)) (a PreparedGradeBoundaryRAM.Plan))

def plan : Plan.T :=
  (S.boundaryPlan B m f t 0 0 hL,
    (Tape.tab m fun j => Tape.tab (nKeys B) fun k =>
      if hj : j < m then mixPlan B m f t (keyAt B k) ⟨j, hj⟩ else FreeRectangleBoundaryRAM.MixPlan.blank,
     Tape.tab m fun j =>
      if hj : j < m then chargedPrepared1 m f t hL ⟨j, hj⟩ else PreparedGradeBoundaryRAM.Plan.blank))

/-! ## Stage values -/

abbrev Cache := p (Bank .left) (a (Bank .left))
abbrev Acc := p (Bank .left) (a (Bank .left))

variable (h : Handler ChildPort)

/-- The ingress leaves of a row. -/
def leaves (U : Data) : Data := Multiscale.BoundaryRAM.leaves h (S.boundaryPlan B m f t 0 0 hL) U

/-- The free source-endpoint image of key `σ` (`FreeRectangleBoundaryRAM.prepared`). -/
def srcImage (σ : S.Key) (X : Data) : Data :=
  FreeRectangleBoundaryRAM.prepared h (m + S.auxDim) m (S.hsOf σ) f ((2 * t).choose 0)
    ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).1.2 X

/-- The source side of a row. -/
def prepV (U : Data) : Cache.T :=
  (U, Tape.tab (nKeys B) fun k => srcImage B m f t h (keyAt B k) (leaves B m f t hL h U))

/-- The one-query free mixing of key `σ`. -/
def mixFree (σ : S.Key) (j : Fin m) (A : Data) : Data :=
  FreeQueryMixingRAM.image (S.ell σ) (2 ^ (f * (2 * (m + S.auxDim)))) ((2 * t).choose 0)
    (spectrum B σ) (edgeQueries B m f σ j) A

/-- The charged image of query `j`. -/
def chargedOut (j : Fin m) (U : Data) : Data :=
  let P := chargedPrepared1 m f t hL j
  PreparedGradeBoundaryRAM.image h P.1.1 P.1.2 P.2.1 P.2.2.1 P.2.2.2 U

/-- The contribution of query `j` from a cache. -/
def mixV (j : Fin m) (c : Cache.T) : Acc.T :=
  (chargedOut m f t hL h j c.1,
    Tape.tab (nKeys B) fun k => mixFree B m f t (keyAt B k) j (c.2.look k (Tape.empty _)))

/-- Cellwise sum of two accumulators. -/
def addV (u v : Acc.T) : Acc.T :=
  (MiddleGradeInjectionRAM.addBank 1 u.1 v.1,
    Tape.tab u.2.len fun k => MiddleGradeInjectionRAM.addBank 1 (u.2.look k (Tape.empty _))
      (v.2.look k (Tape.empty _)))

/-- The free destination-endpoint image of key `σ`. -/
def dstImage (σ : S.Key) (Y : Data) : Data :=
  FreeRectangleEndpointsRAM.image true h (m + S.auxDim) m (S.hdOf σ) f ((2 * t).choose 0)
    ((2 : ℂ) ^ ((S.auxDim + 1) * f))⁻¹ (S.freePlan B m f t 0 0 σ).2.2.2 Y

/-- The destination endpoint images accumulated into the egress leaves. -/
def leafBank (Bs : Tape Data) : Data :=
  RectangleBankAccumulationRAM.output ((2 * t).choose 0) (2 ^ (f * (2 * (m + S.auxDim))))
    (S.freeDirectory B) (Tape.tab (nKeys B) fun k => dstImage B m f t h (keyAt B k) (Bs.look k (Tape.empty _)))
    Multiscale.BoundaryRAM.emptyVal

/-- The egress banks from an arbitrary leaf bank (the recursion of `BoundaryRAM.egressAt`). -/
def egressFrom (plan : Multiscale.BoundaryRAM.Plan.T) (X0 : Data) : ℕ → Data
  | 0 => X0
  | i+1 => (Multiscale.BoundaryRAM.foldBill (Multiscale.BoundaryRAM.egressLevel plan i).2
      (Multiscale.BoundaryRAM.levelBill h (Multiscale.BoundaryRAM.egressLevel plan i).1
        (egressFrom plan X0 i)).val).val

/-- The free destination side: egress from the accumulated leaves, then the final chirp. -/
def freeFinish (Bs : Tape Data) : Data :=
  let plan := S.boundaryPlan B m f t 0 0 hL
  (Multiscale.BoundaryRAM.phaseBill h plan.1.2.2.2
    (egressFrom h plan (leafBank B m f t h Bs) plan.1.2.2.1.len)).val

/-- The destination side of an accumulator (free part plus the pending charged row). -/
def finishV (u : Acc.T) : Data := MiddleGradeInjectionRAM.addBank 1 (freeFinish B m f t hL h u.2) u.1

/-- The finished destination row. -/
def finV (row : Data) (u : Acc.T) : Data := MiddleGradeInjectionRAM.addBank 1 row (finishV B m f t hL h u)

/-! ## Plan lookups (for the stage programs) -/

theorem plan_mix (j : Fin m) (k : ℕ) (hk : k < nKeys B) :
    (((plan B m f t hL).2.1.look j.val (Tape.empty _)).look k FreeRectangleBoundaryRAM.MixPlan.blank) =
      mixPlan B m f t (keyAt B k) j := by
  simp only [plan, Tape.look_tab, j.isLt, hk, dite_true, ite_true]

theorem plan_charged (j : Fin m) :
    (plan B m f t hL).2.2.look j.val PreparedGradeBoundaryRAM.Plan.blank = chargedPrepared1 m f t hL j := by
  simp only [plan, Tape.look_tab, j.isLt, dite_true, ite_true]

/-- The free pieces of the boundary plan at `(0, 0)` hold the endpoint plans of the keys. -/
theorem plan_piece (k : ℕ) (hk : k < nKeys B) :
    (S.boundaryPlan B m f t 0 0 hL).1.2.1.2.2.2.look k PreparedGradeBoundaryRAM.Rect.blank =
      (1, ChargedRectangleBoundaryRAM.Plan.blank, S.freePlan B m f t 0 0 (keyAt B k)) := by
  show (Tape.tab (S.keyList B).length fun k =>
    (1, ChargedRectangleBoundaryRAM.Plan.blank, S.freePlan B m f t 0 0 (keyAt B k))).look k _ = _
  rw [Tape.look_tab, if_pos (show k < (S.keyList B).length from hk)]

/-- The mixing value is the image of the mix plan. -/
theorem mixFree_plan (σ : S.Key) (j : Fin m) (A : Data) :
    mixFree B m f t σ j A =
      let P := mixPlan B m f t σ j
      FreeQueryMixingRAM.image P.1.1.1 P.1.1.2 P.1.2 P.2.1 P.2.2 A := rfl

end
end Cube.Edge


