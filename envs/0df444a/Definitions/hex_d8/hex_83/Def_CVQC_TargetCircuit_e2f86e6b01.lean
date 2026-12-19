-- Prove2me | Definitions.hex_d8.hex_83.Def_CVQC_TargetCircuit_e2f86e6b01
-- name    : CVQC_TargetCircuit_e2f86e6b01
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:44:08.190555+00:00
-- url     : https://prove2.me/theorems/d8837306-59d2-54a9-aa55-10de3d4425be
-- title:
--   Target Original CCZ Shared Geometry
-- statement:
--   - **Target Original CCZ Shared Geometry.** The original live CCZ tree places depend on the disclosed preparation wires. Distinct authenticated pad words can occupy them.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetOriginalCCZSharedGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalCCZSharedGeometry.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalCCZSharedGeometry.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_55.hex_6a.Def_CVQC_TargetCircuit_2fc56cd748
import Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513



set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode
open Distillation TriorthogonalCCZ CCZInjection CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

variable {v depth ambient lam : ℕ} {C : TargetCircuit}

/-- The original live CCZ tree places depend on the disclosed
preparation wires. Distinct authenticated pad words can occupy them. -/
theorem originalCCZRootPlaces_eq (L M : TargetAcceptedLayout v depth ambient lam C)
    (R T : NativeCCZRun v depth ambient)
    (hJobsR : R.jobs = protocolPreparationJobs lam C)
    (hJobsT : T.jobs = protocolPreparationJobs lam C)
    (hRosterR : L.roster = R.roster) (hRosterT : M.roster = T.roster) (hPlace : L.place = M.place)
    (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length) :
    (R.rootAt ⟨i,hi⟩).layout.place = (T.rootAt ⟨i,hj⟩).layout.place := by
  let P := R.rootAt ⟨i,hi⟩
  let Q := T.rootAt ⟨i,hj⟩
  have hList : R.jobs = T.jobs := hJobsR.trans hJobsT.symm
  have hPos : P.before.length = Q.before.length := by
    rw [P.prefixLength,Q.prefixLength]
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
      ((congrArg (fun jobs => (cczRootJobIndices jobs)[i]?) hList).trans (List.getElem?_eq_getElem hj)))
  have agree {before after before' after' : List PreparationTreeKind}
      (X : CCZGlobalPreparationLayout v depth ambient before after) (Y : CCZGlobalPreparationLayout v depth ambient before' after')
      (eX : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
      (eY : protocolPreparationJobs lam C = cczGlobalJobs depth before' after')
      (hBefore : before.length = before'.length) (hX : X.roster = L.roster) (hY : Y.roster = M.roster) :
      X.place = Y.place := by
    obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq (eX.symm.trans eY) hBefore
    let X' := L.originalCCZBlock eX
    let Y' := M.originalCCZBlock eY
    have hx : X.roster = X'.roster := hX.trans (L.originalCCZBlock_roster eX).symm
    have hy : Y.roster = Y'.roster := hY.trans (M.originalCCZBlock_roster eY).symm
    have hp : X'.place = Y'.place := by
      apply Function.Embedding.ext
      intro a
      exact (L.originalCCZBlock_place eX a).trans
        ((congrArg (fun e : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient =>
          e (eX.symm ▸ cczTreePreparedAddress v depth before after a)) hPlace).trans (M.originalCCZBlock_place eY a).symm)
    exact (X.place_eq_of_roster X' hx).trans (hp.trans (Y.place_eq_of_roster Y' hy).symm)
  exact agree P.layout Q.layout (hJobsR.symm.trans P.jobsEq) (hJobsT.symm.trans Q.jobsEq) hPos
    (P.rosterEq.trans hRosterR.symm) (Q.rosterEq.trans hRosterT.symm)

/-- Original CCZ suffix geometry is common for fixed disclosed
placement, original trap permutation and original selection order.
Private pad rows remain arbitrary. -/
theorem originalCCZSuffixGeometry_eq (L M : TargetAcceptedLayout v depth ambient lam C)
    (R T : NativeCCZRun v depth ambient)
    (hJobsR : R.jobs = protocolPreparationJobs lam C) (hJobsT : T.jobs = protocolPreparationJobs lam C)
    (hPermR : L.perm = flatTrapPermutation R.π) (hPermT : M.perm = flatTrapPermutation T.π)
    (hRosterR : L.roster = R.roster) (hRosterT : M.roster = T.roster)
    (hPlace : L.place = M.place) (hPerm : L.perm = M.perm) (hOrder : R.orders = T.orders) :
    R.SuffixGeometryEq T := by
  have hPiFlat := hPermR.symm.trans (hPerm.trans hPermT)
  have hPi : R.π = T.π := by
    apply Equiv.ext
    intro p
    have he := congrArg (fun q : Equiv.Perm (Fin (3*7^v)) => PreparationTreeKind.reportPerm v q p) hPiFlat
    simpa only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply] using he
  exact NativeCCZRun.SuffixGeometryEq.of_fullOrder (hJobsR.trans hJobsT.symm) hPi hOrder
    (L.originalCCZRootPlaces_eq M R T hJobsR hJobsT hRosterR hRosterT hPlace)

end

end QSampVerif.TargetAcceptedLayout


