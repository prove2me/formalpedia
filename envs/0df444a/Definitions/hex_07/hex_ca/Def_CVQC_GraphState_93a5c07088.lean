-- Prove2me | Definitions.hex_07.hex_ca.Def_CVQC_GraphState_93a5c07088
-- name    : CVQC_GraphState_93a5c07088
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:56:09.569849+00:00
-- url     : https://prove2.me/theorems/07cab4c3-cc89-560b-8678-01c990b6e27b
-- title:
--   MBQC Original Roster Factor Geometry
-- statement:
--   - **MBQC Original Roster Factor Geometry.** Move a local column and its charge along the common live chart.
--   - **Original Ranked Graph Geometry Compose.** The common original ciphertext basis is independent of which private ranked roster serves as the intermediate chart.
--   - **MBQC Original Roster Recorded Factor Geometry.** One recorded original clock transports the clear factor of this copy using only its own mode on addressed clocks and its exact public reply.
--   - **MBQC Original Fourier Trap Read.** A detected flip on an untouched original trap annihilates every admitted refinement of the same physical Fourier record.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalRosterFactorGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterFactorGeometry.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphGeometryCompose](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphGeometryCompose.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterRecordedFactorGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterRecordedFactorGeometry.lean), [Lem_QSampVerif_NativeMBQCOriginalFourierTrapRead](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalFourierTrapRead.lean), [Lem_QSampVerif_NativeMBQCOriginalSeedGraphGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSeedGraphGuard.lean), [Lem_QSampVerif_NativeMBQCOriginalSeedPadReplacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSeedPadReplacement.lean), [Lem_QSampVerif_NativeMBQCOriginalSeedSelectedSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSeedSelectedSupport.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterFactorGeometry.lean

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

import Definitions.hex_67.hex_31.Def_CVQC_GraphState_05825276ee
import Definitions.hex_ce.hex_ab.Def_CVQC_GraphState_078557653b
import Definitions.hex_ba.hex_83.Def_CVQC_GraphState_c74891f816
import Definitions.hex_a7.hex_83.Def_CVQC_GraphState_7d4b252c36
import Definitions.hex_6e.hex_91.Def_CVQC_GraphState_5ef79d6287


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterFactorGeometry


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate1_C (p : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds p) := mbqcOriginalEdgeCopy p hk
private abbrev cvqcPrivate1_clock (p : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes p) k).2
private abbrev cvqcPrivate1_Local (p : List MBQCCopyPlan) (i : Fin p.length) (r : ℕ) :=
  MBQCOriginalLiveVertex p[i].shape.rows p[i].shape.columns ((brickworkEdges p[i].shape.rows p[i].shape.columns).take r)
private abbrev cvqcPrivate1_W {n k : ℕ} {p : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut p S k s) := NativeMeasuredWord D.width

/-- Move a local column and its charge along the common live chart. -/
def mbqcOriginalRosterGeometryFactor {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length)
    (v : MBQCOriginalCopyFactor p k i) : MBQCOriginalCopyFactor q k (mbqcOriginalRosterGeometryCopies h i) :=
  let E := mbqcOriginalRosterGeometryVertex h k i
  ⟨v.clear ∘ (Equiv.arrowCongr E (Equiv.refl Bool)).symm,v.charge ∘ E.symm⟩

theorem mbqcOriginalRosterGeometryFactor_eq {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length)
    (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k (mbqcOriginalRosterGeometryCopies h i)) :
    let E := mbqcOriginalRosterGeometryVertex h k i
    mbqcOriginalRosterGeometryFactor h k i v = w ↔
      v.clear = w.clear ∘ Equiv.arrowCongr E (Equiv.refl Bool) ∧ v.charge = w.charge ∘ E := by
  intro E
  let B := Equiv.arrowCongr E (Equiv.refl Bool)
  constructor
  · intro he
    constructor
    · funext x
      exact (congrArg v.clear (B.symm_apply_apply x)).symm.trans
        (congrFun (congrArg MBQCOriginalCopyFactor.clear he) (B x))
    · funext x
      exact (congrArg v.charge (E.symm_apply_apply x)).symm.trans
        (congrFun (congrArg MBQCOriginalCopyFactor.charge he) (E x))
  · rintro ⟨hClear,hCharge⟩
    obtain ⟨ψ,χ⟩ := w
    change MBQCOriginalCopyFactor.mk _ _ = _
    apply congrArg₂ MBQCOriginalCopyFactor.mk
    · funext x
      exact (congrFun hClear (B.symm x)).trans (congrArg ψ (B.apply_symm_apply x))
    · funext x
      exact (congrFun hCharge (E.symm x)).trans (congrArg χ (E.apply_symm_apply x))

theorem mbqcOriginalRosterGeometryFactor_at_eq {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length) (j : Fin q.length)
    (e : mbqcOriginalRosterGeometryCopies h i = j) (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k j) :
    let E := (mbqcOriginalRosterGeometryVertex h k i).trans (Equiv.cast (congrArg (MBQCOriginalRosterVertex q k) e))
    cast (congrArg (MBQCOriginalCopyFactor q k) e) (mbqcOriginalRosterGeometryFactor h k i v) = w ↔
      v.clear = w.clear ∘ Equiv.arrowCongr E (Equiv.refl Bool) ∧ v.charge = w.charge ∘ E := by
  subst j
  exact mbqcOriginalRosterGeometryFactor_eq h k i v w

private def cvqcPrivate1_focusBefore (p : List MBQCCopyPlan) {k : ℕ} (hp : k < mbqcPlanEdgeRounds p) :
    MBQCOriginalRosterVertex p k (cvqcPrivate1_C p hp) ≃ cvqcPrivate1_Local p (cvqcPrivate1_C p hp) (cvqcPrivate1_clock p k) :=
  Equiv.cast (congrArg (cvqcPrivate1_Local p (cvqcPrivate1_C p hp)) (mbqcOriginalCopyProgress_current p hp).1)

private def cvqcPrivate1_focusAfter (p : List MBQCCopyPlan) {k : ℕ} (hp : k < mbqcPlanEdgeRounds p) :
    MBQCOriginalRosterVertex p (k+1) (cvqcPrivate1_C p hp) ≃ cvqcPrivate1_Local p (cvqcPrivate1_C p hp) (cvqcPrivate1_clock p k+1) :=
  Equiv.cast (congrArg (cvqcPrivate1_Local p (cvqcPrivate1_C p hp)) (mbqcOriginalCopyProgress_current p hp).2)

def mbqcOriginalRosterAddressedVertex {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    {k : ℕ} (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (t : ℕ) :
    MBQCOriginalRosterVertex p t (cvqcPrivate1_C p hp) ≃ MBQCOriginalRosterVertex q t (cvqcPrivate1_C q hq) :=
  (mbqcOriginalRosterGeometryVertex h t (cvqcPrivate1_C p hp)).trans
    (Equiv.cast (congrArg (MBQCOriginalRosterVertex q t) (mbqcOriginalRosterGeometry_edgeCopy h hp hq)))

private theorem cvqcPrivate1_cast_chain {A B C D : Type} (e : A = B) (f : B = C) (g : C = D) (h : A = D) :
    (Equiv.cast e).trans ((Equiv.cast f).trans (Equiv.cast g)) = Equiv.cast h := by
  subst B C D
  rfl

private theorem cvqcPrivate1_activeVertex_before {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) :
    let dim := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
    let E := mbqcOriginalCopyLiveGeometry (congrArg Prod.fst dim) (congrArg Prod.snd dim)
      (mbqcOriginalRosterEdgeClock_geometry h (k := k))
    (cvqcPrivate1_focusBefore p hp).trans (E.trans (cvqcPrivate1_focusBefore q hq).symm) = mbqcOriginalRosterAddressedVertex h hp hq k := by
  intro dim E
  simp only [cvqcPrivate1_focusBefore,E,mbqcOriginalCopyLiveGeometry,mbqcOriginalRosterAddressedVertex,mbqcOriginalRosterGeometryVertex,
    ← Equiv.cast_symm,← Equiv.cast_trans]
  exact cvqcPrivate1_cast_chain _ _ _ _

private theorem cvqcPrivate1_activeVertex_after {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) :
    let dim := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
    let E := mbqcOriginalCopyLiveGeometry (congrArg Prod.fst dim) (congrArg Prod.snd dim)
      (congrArg Nat.succ (mbqcOriginalRosterEdgeClock_geometry h (k := k)))
    (cvqcPrivate1_focusAfter p hp).trans (E.trans (cvqcPrivate1_focusAfter q hq).symm) = mbqcOriginalRosterAddressedVertex h hp hq (k+1) := by
  intro dim E
  simp only [cvqcPrivate1_focusAfter,E,mbqcOriginalCopyLiveGeometry,mbqcOriginalRosterAddressedVertex,mbqcOriginalRosterGeometryVertex,
    ← Equiv.cast_symm,← Equiv.cast_trans]
  exact cvqcPrivate1_cast_chain _ _ _ _

/-- The active copy clear column and source charge are transported by
the public local edge chart on the same mode and decoded value. -/
theorem mbqcOriginalRosterActiveFactor_geometry {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (cap : ℕ)
    (mp : Fin p.length → ℕ → ℕ → MBQCHorizontalMode) (mq : Fin q.length → ℕ → ℕ → MBQCHorizontalMode)
    (hMode : mp (cvqcPrivate1_C p hp) = mq (cvqcPrivate1_C q hq)) (s : RoundStep n) (raw : Qubits s.outW.length)
    (v : MBQCOriginalCopyFactor p k (cvqcPrivate1_C p hp)) (w : MBQCOriginalCopyFactor q k (cvqcPrivate1_C q hq)) :
    let val := mbqcOriginalRosterAddressedVertex h hp hq k
    let val' := mbqcOriginalRosterAddressedVertex h hp hq (k+1)
    let before := Equiv.arrowCongr val (Equiv.refl Bool)
    let after := Equiv.arrowCongr val' (Equiv.refl Bool)
    v.clear = w.clear ∘ before → v.charge = w.charge ∘ val →
    let L := mbqcOriginalRosterCutAt p S hp cap mp s
    let angle := mbqcOriginalRosterEdgeAngle_geometry (S := S) h hp hq cap mp mq s
    let word := mbqcOriginalRosterEdgeWord_geometry (S := S) h hp hq cap mp mq s
    ∀ (a : L.Angle) (pauli : cvqcPrivate1_W L × cvqcPrivate1_W L) (d : cvqcPrivate1_W L) (bit : Bool),
    let V := mbqcOriginalRosterActiveFactor p hp cap mp s raw a pauli d bit v
    let Z := mbqcOriginalRosterActiveFactor q hq cap mq s raw (angle a) (word pauli.1,word pauli.2) (word d) bit w
    V.clear = Z.clear ∘ after ∧ V.charge = Z.charge ∘ val' := by
  intro val val' before after hClear hCharge L angle word a pauli d bit V Z
  let dim := mbqcOriginalRosterEdgeDimensions_geometry h hp hq
  let hr := congrArg Prod.fst dim
  let hc := congrArg Prod.snd dim
  let ht := mbqcOriginalRosterEdgeClock_geometry h (k := k)
  let E := mbqcOriginalCopyLiveGeometry hr hc ht
  let E' := mbqcOriginalCopyLiveGeometry hr hc (congrArg Nat.succ ht)
  let i := cvqcPrivate1_C p hp
  let j := cvqcPrivate1_C q hq
  let U : MBQCOriginalCopyCoherentSide n p[i].shape.rows p[i].shape.columns Unit (cvqcPrivate1_clock p k) :=
    ⟨0,fun x => v.clear (x.1 ∘ cvqcPrivate1_focusBefore p hp),v.charge ∘ (cvqcPrivate1_focusBefore p hp).symm⟩
  let T : MBQCOriginalCopyCoherentSide n q[j].shape.rows q[j].shape.columns Unit (cvqcPrivate1_clock q k) :=
    ⟨0,fun x => w.clear (x.1 ∘ cvqcPrivate1_focusBefore q hq),w.charge ∘ (cvqcPrivate1_focusBefore q hq).symm⟩
  let e := (Equiv.arrowCongr E (Equiv.refl Bool)).prodCongr (Equiv.refl Unit)
  have chartIn : (cvqcPrivate1_focusBefore p hp).trans (E.trans (cvqcPrivate1_focusBefore q hq).symm) = val :=
    cvqcPrivate1_activeVertex_before h hp hq
  have chartOut : (cvqcPrivate1_focusAfter p hp).trans (E'.trans (cvqcPrivate1_focusAfter q hq).symm) = val' :=
    cvqcPrivate1_activeVertex_after h hp hq
  have hU : U.clear = T.clear ∘ e := by
    funext ⟨x,⟨⟩⟩
    refine (congrFun hClear (x ∘ cvqcPrivate1_focusBefore p hp)).trans ?_
    apply congrArg w.clear
    funext y
    change x (cvqcPrivate1_focusBefore p hp (val.symm y)) = _
    rw [← chartIn]
    change x (cvqcPrivate1_focusBefore p hp ((cvqcPrivate1_focusBefore p hp).symm (E.symm (cvqcPrivate1_focusBefore q hq y)))) = _
    exact congrArg x ((cvqcPrivate1_focusBefore p hp).apply_symm_apply _)
  have hC : U.charge = T.charge ∘ E := by
    funext x
    refine (congrFun hCharge ((cvqcPrivate1_focusBefore p hp).symm x)).trans (congrArg w.charge ?_)
    rw [← chartIn]
    change (cvqcPrivate1_focusBefore q hq).symm (E (cvqcPrivate1_focusBefore p hp ((cvqcPrivate1_focusBefore p hp).symm x))) = _
    rw [(cvqcPrivate1_focusBefore p hp).apply_symm_apply]
  let A := mbqcOriginalCopyAngles p[i].shape.rows p[i].shape.columns (cvqcPrivate1_clock p k) 1 (a,())
  let B := mbqcOriginalCopyAngles q[j].shape.rows q[j].shape.columns (cvqcPrivate1_clock q k) 1 (angle a,())
  let U' := mbqcOriginalCopyCoherentAdvance U cap s raw (mp i) A pauli d bit
  let T' := mbqcOriginalCopyCoherentAdvance T cap s raw (mq j) B (word pauli.1,word pauli.2) (word d) bit
  have hMode' : mp i = mq j := hMode
  have hClear' : U'.clear = T'.clear ∘ ((Equiv.arrowCongr E' (Equiv.refl Bool)).prodCongr (Equiv.refl Unit)) := by
    unfold U' T'
    rw [← hMode']
    exact mbqcOriginalCopyCoherentAdvance_clear_geometry hr hc ht (mbqcOriginalEdgeCopy_at p hp) U T cap s raw (mp i) a pauli d bit hU hC
  have hCharge' : U'.charge = T'.charge ∘ E' :=
    (mbqcOriginalCopyCoherentAdvance_geometry hr hc ht (mbqcOriginalEdgeCopy_at p hp) (Equiv.refl Unit) U T
      cap s raw (mp i) (mq j) a pauli d (word d) bit (by ext; rfl) hC).2
  constructor
  · funext x
    change U'.clear (x ∘ (cvqcPrivate1_focusAfter p hp).symm,()) = T'.clear ((after x) ∘ (cvqcPrivate1_focusAfter q hq).symm,())
    refine (congrFun hClear' (x ∘ (cvqcPrivate1_focusAfter p hp).symm,())).trans ?_
    apply congrArg T'.clear
    apply Prod.ext
    · funext y
      change x ((cvqcPrivate1_focusAfter p hp).symm (E'.symm y)) = x (val'.symm ((cvqcPrivate1_focusAfter q hq).symm y))
      rw [← chartOut]
      change x ((cvqcPrivate1_focusAfter p hp).symm (E'.symm y)) =
        x ((cvqcPrivate1_focusAfter p hp).symm (E'.symm (cvqcPrivate1_focusAfter q hq ((cvqcPrivate1_focusAfter q hq).symm y))))
      exact congrArg (fun v => x ((cvqcPrivate1_focusAfter p hp).symm (E'.symm v)))
        ((cvqcPrivate1_focusAfter q hq).apply_symm_apply y).symm
    · rfl
  · funext x
    change U'.charge (cvqcPrivate1_focusAfter p hp x) = T'.charge (cvqcPrivate1_focusAfter q hq (val' x))
    refine (congrFun hCharge' (cvqcPrivate1_focusAfter p hp x)).trans (congrArg T'.charge ?_)
    rw [← chartOut]
    change E' (cvqcPrivate1_focusAfter p hp x) = cvqcPrivate1_focusAfter q hq ((cvqcPrivate1_focusAfter q hq).symm (E' (cvqcPrivate1_focusAfter p hp x)))
    exact ((cvqcPrivate1_focusAfter q hq).apply_symm_apply _).symm

/-- At an idle clock the original live vertices and both fields of the
local clear factor commute with the common roster transport. -/
theorem mbqcOriginalRosterIdleFactor_geometry {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q)
    (i : Fin p.length) (hi : i ≠ cvqcPrivate1_C p hp) (hj : mbqcOriginalRosterGeometryCopies h i ≠ cvqcPrivate1_C q hq)
    (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k (mbqcOriginalRosterGeometryCopies h i)) :
    let E := mbqcOriginalRosterGeometryVertex h k i
    let E' := mbqcOriginalRosterGeometryVertex h (k+1) i
    v.clear = w.clear ∘ Equiv.arrowCongr E (Equiv.refl Bool) → v.charge = w.charge ∘ E →
    let V := mbqcOriginalRosterIdleFactor p hp i hi v
    let Z := mbqcOriginalRosterIdleFactor q hq (mbqcOriginalRosterGeometryCopies h i) hj w
    V.clear = Z.clear ∘ Equiv.arrowCongr E' (Equiv.refl Bool) ∧ V.charge = Z.charge ∘ E' := by
  intro E E' hClear hCharge V Z
  let j := mbqcOriginalRosterGeometryCopies h i
  let P := Equiv.cast (congrArg (cvqcPrivate1_Local p i) (mbqcOriginalCopyProgress_away p hp i hi))
  let Q := Equiv.cast (congrArg (cvqcPrivate1_Local q j) (mbqcOriginalCopyProgress_away q hq j hj))
  have hSquare : P.trans E = E'.trans Q := by
    simp only [P,Q,E,E',mbqcOriginalRosterGeometryVertex,← Equiv.cast_trans]
  constructor
  · funext x
    change v.clear (x ∘ P.symm) = w.clear ((x ∘ E'.symm) ∘ Q.symm)
    refine (congrFun hClear (x ∘ P.symm)).trans (congrArg w.clear ?_)
    funext y
    exact congrArg x (congrArg (fun e => e.symm y) hSquare)
  · funext x
    change v.charge (P x) = w.charge (Q (E' x))
    exact (congrFun hCharge (P x)).trans (congrArg w.charge (congrArg (fun e => e x) hSquare))

private theorem cvqcPrivate1_terminalGauge_fin_reindex {m n : ℕ} (h : m = n)
    (f : Fin m → MBQCOriginalKeyCharacter) (g : Fin n → MBQCOriginalKeyCharacter)
    (ψ : (Fin m → Bool) → ℂ) (φ : (Fin n → Bool) → ℂ) :
    let row := finCongr h
    let word := Equiv.arrowCongr row (Equiv.refl Bool)
    f = g ∘ row → ψ = φ ∘ word →
    mbqcOriginalTerminalCopyGauge f *ᵥ ψ = (mbqcOriginalTerminalCopyGauge g *ᵥ φ) ∘ word := by
  subst n
  intro row word hf hψ
  have hfg : f = g := hf
  have hψφ : ψ = φ := hψ
  exact congrArg₂ (fun charge clear => mbqcOriginalTerminalCopyGauge charge *ᵥ clear) hfg hψφ

/-- The terminal gauge of one original copy uses the same physical
row word after transporting its final clear field and source charge. -/
theorem mbqcOriginalRosterTerminalCopyFactor_geometry {p q : List MBQCCopyPlan} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanEdgeRounds p ≤ k) (hq : mbqcPlanEdgeRounds q ≤ k)
    (i : Fin p.length) (hpCol : 0 < p[i].shape.columns)
    (hqCol : 0 < q[mbqcOriginalRosterGeometryCopies h i].shape.columns)
    (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k (mbqcOriginalRosterGeometryCopies h i))
    (hFactor : mbqcOriginalRosterGeometryFactor h k i v = w) :
    let row := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    mbqcOriginalRosterTerminalCopyFactor p hp i hpCol v =
      mbqcOriginalRosterTerminalCopyFactor q hq (mbqcOriginalRosterGeometryCopies h i) hqCol w ∘
        Equiv.arrowCongr row (Equiv.refl Bool) := by
  intro row
  let j := mbqcOriginalRosterGeometryCopies h i
  let E := mbqcOriginalRosterGeometryVertex h k i
  let P := mbqcOriginalRosterTerminalVertex p hp i hpCol
  let Q := mbqcOriginalRosterTerminalVertex q hq j hqCol
  have rows (x : MBQCOriginalRosterVertex p k i) : Q (E x) = row (P x) :=
    mbqcOriginalRosterGeometryTerminalVertex h hp hq i hpCol hqCol x
  obtain ⟨hc,hf⟩ := (mbqcOriginalRosterGeometryFactor_eq h k i v w).mp hFactor
  refine cvqcPrivate1_terminalGauge_fin_reindex (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))
    (v.charge ∘ P.symm) (w.charge ∘ Q.symm) (fun z => v.clear (z ∘ P)) (fun z => w.clear (z ∘ Q)) ?_ ?_
  · funext x
    refine (congrFun hf (P.symm x)).trans (congrArg w.charge (Q.injective ?_))
    exact (rows (P.symm x)).trans ((congrArg row (P.apply_symm_apply x)).trans (Q.apply_symm_apply _).symm)
  · funext z
    refine (congrFun hc (z ∘ P)).trans (congrArg w.clear ?_)
    funext x
    change z (P (E.symm x)) = z (row.symm (Q x))
    apply congrArg z
    apply row.injective
    exact ((rows (E.symm x)).symm.trans (congrArg Q (E.apply_symm_apply x))).trans (row.apply_symm_apply _).symm

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphGeometryCompose


set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 9000

namespace QSampVerif

open scoped Classical

noncomputable section

universe u

private theorem cvqcPrivate2_cast_apply_trans {A B C : Type u} (h : A = B) (k : B = C) (l : A = C) (x : A) :
    Equiv.cast k (Equiv.cast h x) = Equiv.cast l x := by
  subst B C
  rfl

private theorem cvqcPrivate2_finitePiCast_trans {a b c : ℕ} (h : a = b) (k : b = c)
    (X : Fin a → Type u) (Y : Fin b → Type u) (Z : Fin c → Type u)
    (f : ∀ i, X i ≃ Y (finCongr h i)) (g : ∀ i, Y i ≃ Z (finCongr k i))
    (w : ∀ i, X i ≃ Z (finCongr (h.trans k) i))
    (hf : ∀ i, ∃ e : X i = Y (finCongr h i), f i = Equiv.cast e)
    (hg : ∀ i, ∃ e : Y i = Z (finCongr k i), g i = Equiv.cast e)
    (hw : ∀ i, ∃ e : X i = Z (finCongr (h.trans k) i), w i = Equiv.cast e) :
    ((finCongr h).piCongr f).trans ((finCongr k).piCongr g) = (finCongr (h.trans k)).piCongr w := by
  subst b c
  apply Equiv.ext
  intro u
  funext i
  change g i (f i (u i)) = w i (u i)
  obtain ⟨h₁,he₁⟩ := hf i
  obtain ⟨h₂,he₂⟩ := hg i
  obtain ⟨h₃,he₃⟩ := hw i
  rw [he₁,he₂,he₃]
  exact cvqcPrivate2_cast_apply_trans h₁ h₂ h₃ (u i)

/-- The common original ciphertext basis is independent of which
private ranked roster serves as the intermediate chart. -/
theorem mbqcOriginalRosterGeometryBasis_trans {p q r : List MBQCCopyPlan} (S : Type*) (clock : ℕ)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (k : q.map MBQCCopyPlan.dimensions = r.map MBQCCopyPlan.dimensions) :
    (mbqcOriginalRosterGeometryBasis h S clock).trans (mbqcOriginalRosterGeometryBasis k S clock) =
      mbqcOriginalRosterGeometryBasis (h.trans k) S clock := by
  let W (p : List MBQCCopyPlan) (i : Fin p.length) := MBQCOriginalRosterVertex p clock i → Bool
  let f := (mbqcOriginalRosterGeometryCopies h).piCongr (mbqcOriginalRosterGeometryWord h clock)
  let g := (mbqcOriginalRosterGeometryCopies k).piCongr (mbqcOriginalRosterGeometryWord k clock)
  let w := (mbqcOriginalRosterGeometryCopies (h.trans k)).piCongr (mbqcOriginalRosterGeometryWord (h.trans k) clock)
  have hc : f.trans g = w := by
    let hLen := congrArg List.length h
    let kLen := congrArg List.length k
    change ((finCongr (by simpa only [List.length_map] using hLen : p.length = q.length)).piCongr
      (W := W p) (Z := W q) (mbqcOriginalRosterGeometryWord h clock)).trans
      ((finCongr (by simpa only [List.length_map] using kLen : q.length = r.length)).piCongr
        (W := W q) (Z := W r) (mbqcOriginalRosterGeometryWord k clock)) = w
    apply cvqcPrivate2_finitePiCast_trans _ _ (W p) (W q) (W r)
    all_goals intro i; unfold mbqcOriginalRosterGeometryWord; exact ⟨_,rfl⟩
  apply Equiv.ext
  intro x
  exact Prod.ext (congrFun (congrArg DFunLike.coe hc) x.1) rfl

private theorem cvqcPrivate2_castArrow {A B X : Type u} (h : A = B) :
    (Equiv.cast h).arrowCongr (Equiv.refl X) = Equiv.cast (congrArg (fun A => A → X) h) := by
  subst B
  rfl

/-- The actual source frequency tags compose on the same public
original live vertex chart as the ciphertext. -/
theorem mbqcOriginalRosterGeometryCharacters_trans {p q r : List MBQCCopyPlan} (clock : ℕ)
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (k : q.map MBQCCopyPlan.dimensions = r.map MBQCCopyPlan.dimensions) :
    (mbqcOriginalRosterGeometryCharacters h clock).trans (mbqcOriginalRosterGeometryCharacters k clock) =
      mbqcOriginalRosterGeometryCharacters (h.trans k) clock := by
  let W (p : List MBQCCopyPlan) (i : Fin p.length) := MBQCOriginalRosterVertex p clock i → MBQCOriginalKeyCharacter
  unfold mbqcOriginalRosterGeometryCharacters mbqcOriginalRosterGeometryCopies
  apply cvqcPrivate2_finitePiCast_trans _ _ (W p) (W q) (W r)
  all_goals intro i; unfold mbqcOriginalRosterGeometryVertex; exact ⟨_,cvqcPrivate2_castArrow _⟩

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRecordedFactorGeometry


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate3_I (p : List MBQCCopyPlan) := Fin p.length
private abbrev cvqcPrivate3_W {n k : ℕ} {p : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut p S k s) := NativeMeasuredWord D.width

private theorem cvqcPrivate3_recordedFactor_atActive {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (p : List MBQCCopyPlan) (hp : k < mbqcPlanEdgeRounds p) (cap : ℕ) (mp : cvqcPrivate3_I p → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts p S cap mp step j).Angle)
    (pauli : ∀ j, cvqcPrivate3_W (mbqcOriginalRosterCuts p S cap mp step j) × cvqcPrivate3_W (mbqcOriginalRosterCuts p S cap mp step j))
    (bit : ℕ → Bool) :
    let i := mbqcOriginalEdgeCopy p hp
    let D := mbqcOriginalRosterCuts p S cap mp step k
    let L := mbqcOriginalRosterCutAt p S hp cap mp (step k)
    let hCut : D = L := mbqcOriginalRosterCuts_eq_cutAt p hp cap mp step
    let hWord : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p)
        (fun j => (mbqcOriginalRosterCuts p S cap mp step j).width) k i = cvqcPrivate3_W D :=
      if_pos (mbqcOriginalGraphRecordOwner_of_lt p hp)
    ∀ (v : MBQCOriginalCopyFactor p k i)
      (d : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p)
        (fun j => (mbqcOriginalRosterCuts p S cap mp step j).width) k i),
      mbqcOriginalRecordedFactorAdvance p cap mp step raw angle pauli bit k i v d =
        mbqcOriginalRosterActiveFactor p hp cap mp (step k) (raw k)
          (cast (congrArg MBQCOriginalRosterCut.Angle hCut) (angle k))
          (cast (congrArg cvqcPrivate3_W hCut) (pauli k).1,cast (congrArg cvqcPrivate3_W hCut) (pauli k).2)
          (cast (congrArg cvqcPrivate3_W hCut) (cast hWord d)) (bit k) v := by
  intro i D L hCut hWord v d
  unfold mbqcOriginalRecordedFactorAdvance
  simp only [dif_pos hp]
  rw [dif_pos (show i = mbqcOriginalEdgeCopy p hp from rfl)]
  rfl

private theorem cvqcPrivate3_cast_pair {A B A' B' : Type} (e : A = B) (f : A' = B')
    (a : A) (b : A') (h : HEq a b) : HEq (cast e a) (cast f b) := by
  subst B B'
  exact h

/-- One recorded original clock transports the clear factor of this copy
using only its own mode on addressed clocks and its exact public reply. -/
theorem mbqcOriginalRecordedFactorAdvance_geometry {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q)
    (cap : ℕ) (mp : cvqcPrivate3_I p → ℕ → ℕ → MBQCHorizontalMode) (mq : cvqcPrivate3_I q → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (i : cvqcPrivate3_I p) (j : cvqcPrivate3_I q) (index : mbqcOriginalRosterGeometryCopies h i = j)
    (hMode : mp i = mq j) (bit : ℕ → Bool) :
    let L := mbqcOriginalRosterCuts p S cap mp step
    let R := mbqcOriginalRosterCuts q S cap mq step
    ∀ (a : ∀ t, (L t).Angle) (a' : ∀ t, (R t).Angle)
      (pauli : ∀ t, cvqcPrivate3_W (L t) × cvqcPrivate3_W (L t)) (pauli' : ∀ t, cvqcPrivate3_W (R t) × cvqcPrivate3_W (R t))
      (d : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p) (fun t => (L t).width) k i)
      (d' : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner q) (fun t => (R t).width) k j),
    HEq (a k) (a' k) → HEq (pauli k).1 (pauli' k).1 → HEq (pauli k).2 (pauli' k).2 → HEq d d' →
    ∀ (v : MBQCOriginalCopyFactor p k i) (w : MBQCOriginalCopyFactor q k j),
    cast (congrArg (MBQCOriginalCopyFactor q k) index) (mbqcOriginalRosterGeometryFactor h k i v) = w →
    cast (congrArg (MBQCOriginalCopyFactor q (k+1)) index)
      (mbqcOriginalRosterGeometryFactor h (k+1) i (mbqcOriginalRecordedFactorAdvance p cap mp step raw a pauli bit k i v d)) =
      mbqcOriginalRecordedFactorAdvance q cap mq step raw a' pauli' bit k j w d' := by
  intro L R a a' pauli pauli' d d' ha hq₁ hq₂ hd v w hStart
  by_cases hi : i = mbqcOriginalEdgeCopy p hp
  · subst i
    have hj : j = mbqcOriginalEdgeCopy q hq :=
      index.symm.trans (mbqcOriginalRosterGeometry_edgeCopy h hp hq)
    subst hj
    rw [cvqcPrivate3_recordedFactor_atActive p hp,cvqcPrivate3_recordedFactor_atActive q hq]
    let L₀ := mbqcOriginalRosterCutAt p S hp cap mp (step k)
    let R₀ := mbqcOriginalRosterCutAt q S hq cap mq (step k)
    let lp : L k = L₀ := mbqcOriginalRosterCuts_eq_cutAt p hp cap mp step
    let rq : R k = R₀ := mbqcOriginalRosterCuts_eq_cutAt q hq cap mq step
    let ea := mbqcOriginalRosterEdgeAngle_geometry (S := S) h hp hq cap mp mq (step k)
    let ew := mbqcOriginalRosterEdgeWord_geometry (S := S) h hp hq cap mp mq (step k)
    let leftOwned : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p) (fun t => (L t).width) k
        (mbqcOriginalEdgeCopy p hp) = cvqcPrivate3_W (L k) := if_pos (mbqcOriginalGraphRecordOwner_of_lt p hp)
    let rightOwned : MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner q) (fun t => (R t).width) k
        (mbqcOriginalEdgeCopy q hq) = cvqcPrivate3_W (R k) := if_pos (mbqcOriginalGraphRecordOwner_of_lt q hq)
    have aa : ea (cast (congrArg MBQCOriginalRosterCut.Angle lp) (a k)) =
        cast (congrArg MBQCOriginalRosterCut.Angle rq) (a' k) :=
      (Equiv.cast_eq_iff_heq _).2 (cvqcPrivate3_cast_pair _ _ _ _ ha)
    have pp₁ : ew (cast (congrArg cvqcPrivate3_W lp) (pauli k).1) = cast (congrArg cvqcPrivate3_W rq) (pauli' k).1 :=
      (Equiv.cast_eq_iff_heq _).2 (cvqcPrivate3_cast_pair _ _ _ _ hq₁)
    have pp₂ : ew (cast (congrArg cvqcPrivate3_W lp) (pauli k).2) = cast (congrArg cvqcPrivate3_W rq) (pauli' k).2 :=
      (Equiv.cast_eq_iff_heq _).2 (cvqcPrivate3_cast_pair _ _ _ _ hq₂)
    have dd : ew (cast (congrArg cvqcPrivate3_W lp) (cast leftOwned d)) = cast (congrArg cvqcPrivate3_W rq) (cast rightOwned d') :=
      (Equiv.cast_eq_iff_heq _).2 (cvqcPrivate3_cast_pair _ _ _ _ (cvqcPrivate3_cast_pair leftOwned rightOwned d d' hd))
    let e := mbqcOriginalRosterGeometry_edgeCopy h hp hq
    rw [← aa,← pp₁,← pp₂,← dd]
    have input := (mbqcOriginalRosterGeometryFactor_at_eq h k _ _ e v w).mp hStart
    refine (mbqcOriginalRosterGeometryFactor_at_eq h (k+1) _ _ e _ _).mpr ?_
    exact mbqcOriginalRosterActiveFactor_geometry h hp hq cap mp mq hMode (step k) (raw k) v w
      input.1 input.2 _ _ _ _
  · have hj : j ≠ mbqcOriginalEdgeCopy q hq :=
      fun hj => hi ((mbqcOriginalRosterGeometryCopies h).injective
        (index.trans (hj.trans (mbqcOriginalRosterGeometry_edgeCopy h hp hq).symm)))
    subst j
    simp only [mbqcOriginalRecordedFactorAdvance,dif_pos hp,dif_pos hq,dif_neg hi,dif_neg hj]
    have input := (mbqcOriginalRosterGeometryFactor_eq h k i v w).mp hStart
    exact (mbqcOriginalRosterGeometryFactor_eq h (k+1) i _ _).mpr
      (mbqcOriginalRosterIdleFactor_geometry h hp hq i hi hj v w input.1 input.2)

/-- The unchecked clear column at the actual terminal row bank is
local to its copy's initial state, instructions and decoded replies. -/
theorem mbqcOriginalRosterRecordedTerminalUnchecked_geometry {n count : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {p q : List MBQCCopyPlan} (geo : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : count = mbqcPlanEdgeRounds p) (hq : count = mbqcPlanEdgeRounds q)
    (cap : ℕ) (mp : cvqcPrivate3_I p → ℕ → ℕ → MBQCHorizontalMode) (mq : cvqcPrivate3_I q → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (i : cvqcPrivate3_I p) (hMode : mp i = mq (mbqcOriginalRosterGeometryCopies geo i))
    (hpCol : 0 < p[i].shape.columns) (hqCol : 0 < q[mbqcOriginalRosterGeometryCopies geo i].shape.columns)
    (bit : ℕ → Bool) :
    let L := mbqcOriginalRosterCuts p S cap mp step
    let R := mbqcOriginalRosterCuts q S cap mq step
    let m := fun t => (L t).width
    let m' := fun t => (R t).width
    let hWidth := mbqcOriginalRosterCuts_widthGeometry (S := S) geo cap mp mq step
    let hP : ∀ t, 0 ≤ t → t < 0+count → ∃ a, mbqcOriginalGraphRecordOwner p t = some a :=
      fun t _ h => ⟨mbqcOriginalEdgeCopy p (hp ▸ (Nat.zero_add count ▸ h)),
        mbqcOriginalGraphRecordOwner_of_lt p (hp ▸ (Nat.zero_add count ▸ h))⟩
    let hQ : ∀ t, 0 ≤ t → t < 0+count → ∃ a, mbqcOriginalGraphRecordOwner q t = some a :=
      fun t _ h => ⟨mbqcOriginalEdgeCopy q (hq ▸ (Nat.zero_add count ▸ h)),
        mbqcOriginalGraphRecordOwner_of_lt q (hq ▸ (Nat.zero_add count ▸ h))⟩
    ∀ (a : ∀ t, (L t).Angle) (a' : ∀ t, (R t).Angle)
      (pauli : ∀ t, cvqcPrivate3_W (L t) × cvqcPrivate3_W (L t)) (pauli' : ∀ t, cvqcPrivate3_W (R t) × cvqcPrivate3_W (R t))
      (d : MBQCOriginalDecodedWords m 0 count),
    (∀ t < count, HEq (a t) (a' t) ∧ HEq (pauli t).1 (pauli' t).1 ∧ HEq (pauli t).2 (pauli' t).2) →
    ∀ (v : MBQCOriginalCopyFactor p 0 i) (w : MBQCOriginalCopyFactor q 0 (mbqcOriginalRosterGeometryCopies geo i)),
    mbqcOriginalRosterGeometryFactor geo 0 i v = w →
    let j := mbqcOriginalRosterGeometryCopies geo i
    let d' := d.transport (fun t => cast (congrArg NativeMeasuredWord (hWidth t))) 0 count
    let V := mbqcOriginalAddressedRecordRun (mbqcOriginalGraphRecordOwner p) m
      (mbqcOriginalRecordedFactorAdvance p cap mp step raw a pauli bit) i 0 count
      (mbqcOriginalAddressedRecords (mbqcOriginalGraphRecordOwner p) m 0 count hP d i) v
    let Z := mbqcOriginalAddressedRecordRun (mbqcOriginalGraphRecordOwner q) m'
      (mbqcOriginalRecordedFactorAdvance q cap mq step raw a' pauli' bit) j 0 count
      (mbqcOriginalAddressedRecords (mbqcOriginalGraphRecordOwner q) m' 0 count hQ d' j) w
    let row := finCongr (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions geo i))
    mbqcOriginalRosterTerminalCopyFactor p (by simpa only [physicalReadPathEnd_eq_add,Nat.zero_add,hp] using
      (le_rfl : mbqcPlanEdgeRounds p ≤ mbqcPlanEdgeRounds p)) i hpCol V =
      mbqcOriginalRosterTerminalCopyFactor q (by simpa only [physicalReadPathEnd_eq_add,Nat.zero_add,hq] using
        (le_rfl : mbqcPlanEdgeRounds q ≤ mbqcPlanEdgeRounds q)) j hqCol Z ∘
        Equiv.arrowCongr row (Equiv.refl Bool) := by
  intro L R m m' hWidth hP hQ a a' pauli pauli' d hPublic v w hStart j d' V Z row
  let owner := mbqcOriginalGraphRecordOwner p
  let owner' := mbqcOriginalGraphRecordOwner q
  let on := mbqcOriginalGraphRecordOwner_geometry_iff geo
  let letter (t : ℕ) : MBQCOriginalAddressedWord owner m t i → MBQCOriginalAddressedWord owner' m' t j :=
    cast (mbqcOriginalAddressedWord_geometry (m := m) (m' := m') (on t i) (hWidth t))
  let state (t : ℕ) := mbqcOriginalRosterGeometryFactor geo t i
  let next := mbqcOriginalRecordedFactorAdvance p cap mp step raw a pauli bit
  let next' := mbqcOriginalRecordedFactorAdvance q cap mq step raw a' pauli' bit
  have hStep t (_ : 0 ≤ t) (ht : t < 0+count)
      (v₀ : MBQCOriginalCopyFactor p t i) (r : MBQCOriginalAddressedWord owner m t i) :
      state (t+1) (next t i v₀ r) = next' t j (state t v₀) (letter t r) := by
    have ht' : t < count := by simpa only [Nat.zero_add] using ht
    obtain ⟨ha,h₁,h₂⟩ := hPublic t ht'
    exact mbqcOriginalRecordedFactorAdvance_geometry geo (hp ▸ ht') (hq ▸ ht') cap mp mq step raw i j rfl
      hMode bit a a' pauli pauli' r (letter t r) ha h₁ h₂ (cast_heq _ _).symm v₀ (state t v₀) rfl
  have run := mbqcOriginalAddressedRecordRun_transport owner owner' m m' next next' i j letter state
    0 count hStep (mbqcOriginalAddressedRecords owner m 0 count hP d i) v
  have hRecords := mbqcOriginalAddressedRecords_geometry owner owner' m m' i j (fun t => on t i) hWidth
    0 count hP hQ d
  have hRun : state _ V = Z := by
    exact run.trans (congrArg₂ (mbqcOriginalAddressedRecordRun owner' m' next' j 0 count) hRecords hStart)
  exact mbqcOriginalRosterTerminalCopyFactor_geometry geo _ _ i hpCol hqCol V Z hRun

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalFourierTrapRead


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection HNTest
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate4_I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev cvqcPrivate4_W := NativeMeasuredWord

/-- A detected flip on an untouched original trap annihilates every
admitted refinement of the same physical Fourier record. -/
theorem mbqcOriginalRosterFourierTerminal_trapZero {n K e z : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K) (marks : Finset (Fin K))
    (eq : Fin e ↪ (Σ i : cvqcPrivate4_I plans, MBQCOriginalRosterVertex plans 0 i))
    (co : Fin z ↪ (Σ i : cvqcPrivate4_I plans, MBQCOriginalRosterVertex plans 0 i))
    (hEq : ∀ j, let a := eq j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (hCo : ∀ j, let a := co j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (X : ((Fin e → ZMod 8) × (Fin z → ZMod 2)) → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (frequency : (Fin e → ZMod 8) × (Fin z → ZMod 2))
    (η : S → ℂ) (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (q : ∀ j, cvqcPrivate4_W (mbqcOriginalRosterGraphWidth plans j) × cvqcPrivate4_W (mbqcOriginalRosterGraphWidth plans j))
    (i : cvqcPrivate4_I plans) (color : Bool) (hColor : plans[i].shape.trapColor = some color)
    (hUntouched : i ∉ mbqcTouchedCopies plans marks)
    (hReject : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (mbqcOriginalRosterSiteFlip plans q i) color) :
    let mode (i : cvqcPrivate4_I plans) := plans[i].choice.mode
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let count := mbqcPlanEdgeRounds plans
    let label := mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step q
    let tape := MBQCOriginalCopyChoices.padTape label 0 count
    let input := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let start := mbqcOriginalRosterSourceFourierSide eq co X input frequency
    ∀ (angle : ∀ j, (D j).Angle) (chain : MBQCOriginalCopyChoices (fun _ => Bool) 0 count)
      (record : NativeFramedOutcomes m accept 0 count),
    (nativeOriginalCoherentSidePath m accept (mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle)
      0 count tape record chain start).clear = 0 := by
  intro mode D m accept count label tape input start angle chain record
  have hMode : mode i = (MBQCCopyChoice.trap color).mode := by
    unfold mode MBQCCopyPlan.choice
    rw [hColor]
  have hTime : 0+count ≤ mbqcPlanEdgeRounds plans := by simp only [Nat.zero_add,count,le_refl]
  have hCharge : start.charge i = 0 := mbqcOriginalRosterSourceCharge_zero_of_defects fit marks eq co frequency hEq hCo i hUntouched
  have hInput : mbqcOriginalGraphModeInput plans i =
      fun p => mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns (mbqcOriginalCopyProgress plans 0 i)
        color 1 (p,()) := funext (mbqcOriginalGraphModeInput_trap plans i color hColor)
  have hFlip : mbqcOriginalRosterSiteFlip plans
      (fun j => (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (label k).1) j,0)) =
        mbqcOriginalRosterSiteFlip plans q := mbqcOriginalRosterPublicPauliLift_flip plans cap mode step q
  have hFault := mbqcOriginalRosterPublicFlip_trapFault plans cap mode step i color label
  exact mbqcOriginalRosterCoherentSidePath_trap_zero plans cap mode step raw angle i color hMode
    0 count hTime start (mbqcOriginalGraphModeInput plans) η 1 rfl hCharge hInput tape record chain
      (hFault (fun h => hReject ((congrArg (fun x => TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (x i) color)
        hFlip).mp h)))

/-- A zero clear arm remains zero after the actual selected terminal
read and its original downstream linear continuation. -/
theorem mbqcOriginalGraphSelectedRead_zero_left {A I S O Y : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [AddCommMonoid Y] [Module ℂ Y]
    (selected : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2)
    (aux : Matrix S S ℂ) (G H : Matrix O ((I → Bool) × S) ℂ)
    (ψ φ : (I → Bool) × S → ℂ) (u v : I → MBQCOriginalKeyCharacter) (hZero : ψ = 0)
    (read : Matrix O O ℂ →ₗ[ℂ] Y) :
    read (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux G H ψ φ u v) = 0 := by
  rw [mbqcOriginalTerminalSelectedCoherentAt_gauged,hZero,Matrix.mulVec_zero,
    mbqcOriginalTerminalSelectedGauged_zero_left,map_zero]

/-- The same zero law for the second coherent arm. -/
theorem mbqcOriginalGraphSelectedRead_zero_right {A I S O Y : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [AddCommMonoid Y] [Module ℂ Y]
    (selected : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2)
    (aux : Matrix S S ℂ) (G H : Matrix O ((I → Bool) × S) ℂ)
    (ψ φ : (I → Bool) × S → ℂ) (u v : I → MBQCOriginalKeyCharacter) (hZero : φ = 0)
    (read : Matrix O O ℂ →ₗ[ℂ] Y) :
    read (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux G H ψ φ u v) = 0 := by
  rw [mbqcOriginalTerminalSelectedCoherentAt_gauged,hZero,Matrix.mulVec_zero,
    mbqcOriginalTerminalSelectedGauged_zero_right,map_zero]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedGraphGuard


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate5_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem cvqcPrivate5_packetPasses_congr {n : ℕ} {m : ℕ → ℕ} (left right : NativePacketReadPath n m)
    (step : ∀ j (q : NativeMeasuredWord (m j)), left.select j (left.raw j)+q ∈ left.accept j ↔
      right.select j (right.raw j)+q ∈ right.accept j) (k h : ℕ) (p : FutureUseMasks m k h) :
    left.passes k h p ↔ right.passes k h p := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨q,t⟩ := p
    exact and_congr (step k q.1) (ih (k+1) t)

/-- The original graph guard depends only on the measured pad tape
under the fixed-raw seed equivalence. The terminal key book can be
chosen independently of the strict graph guard. -/
theorem mbqcOriginalRosterSeedGraphGuard (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (seed : cvqcPrivate5_Seed plans) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let q := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let opened := q ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed.2).1)
    let keys := List.ofFn seed.1
    let mask := List.ofFn seed.2
    let next := retainedNext plans keys mask V x
    let graph := adaptiveResourceHistory P next start e a []
    let path : NativePacketReadPath P.n (fun j => (D j).width) :=
      ⟨step,fun _ => [],raw,fun j => (D j).select,fun j => (D j).accept⟩
    validateCopies plans 0 keys mask V x graph = true ↔ path.passes 0 e opened.2.2 := by
  intro e cap mode step raw D q opened keys mask next graph path
  let rawRecords := adaptiveRecords P next start e a []
  let tr := rawRecords.map Prod.snd
  let replay := mbqcOriginalRosterReplay plans keys mask V x tr
  let rawActual := nativePacketLiteralRaw P start rawRecords
  let modeActual (j : Fin plans.length) := (replay j).choice.mode
  have hTr : tr.length = e := by simp only [tr,rawRecords,List.length_map,adaptiveRecords_length]
  have hRecord (k : ℕ) (hk : k < e) : ∃ msg, tr[k]? = some (msg,List.ofFn (rawActual k)) :=
    mbqcOriginalRosterPath_reply_at P next start e a k hk
  have hMode : mode = modeActual := by
    funext j
    exact congrArg MBQCCopyChoice.mode (mbqcOriginalRosterReplay_choice plans keys mask V x tr j).symm
  have hRaw : raw = rawActual := nativePacketLiteralRaw_congr P (fun _ => []) next start e a [] []
  have hInput : (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1 = mbqcOriginalRosterReplayKeys plans 0 replay := by
    have h := mbqcOriginalRosterInputKeysEquiv_replay plans keys mask V x tr
    apply (mbqcOriginalRosterInputKeysEquiv plans).injective
    rw [Equiv.apply_symm_apply,h]
    funext i
    rw [List.getD_eq_getElem _ _ (by simpa only [keys,List.length_ofFn] using i.isLt),List.getElem_ofFn]
  let prop (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (raw : ∀ j, Qubits (step j).outW.length) :=
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let q := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let out := q ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step seed.2).1)
    let R : NativePacketReadPath P.n (fun j => (D j).width) :=
      ⟨step,fun _ => [],raw,fun j => (D j).select,fun j => (D j).accept⟩
    validateCopies plans 0 keys mask V x tr = true ↔ R.passes 0 e out.2.2
  change prop mode raw
  rw [hMode,hRaw]
  unfold prop
  let path := mbqcOriginalRosterGraphReadPath plans S keys mask V x tr step rawActual
  let decoded := mbqcOriginalRosterGraphReadRecords plans S keys mask V x tr step rawActual
  let passTape := MBQCOriginalCopyChoices.padTape (fun j => (decoded j).2) 0 e
  let oldMask := MBQCOriginalCopyChoices.ofFunction (mbqcOriginalRosterReplayMask plans S cap replay step) 0 e
  have hMask : (mbqcOriginalRosterMaskTapeEquiv plans S cap modeActual step seed.2).1 = oldMask :=
    mbqcOriginalRosterMaskTapeEquiv_replay plans S keys seed.2 V x tr step
  have hRead := (mbqcOriginalRosterGraphRead_exact plans S keys mask V x tr step rawActual hTr.ge hRecord).2
  have hTape := congrArg (fun y => y.2.2)
    (mbqcOriginalRosterFixedRawKeyTape_replay_records_at (S := S) plans cap replay
      (mbqcOriginalRosterReplay_rows plans keys mask V x tr) step rawActual e 0 e (Nat.zero_add e) le_rfl
      (fun j hj _ _ row col hEdge => by
        obtain ⟨msg,hAt⟩ := hRecord j hj
        exact mbqcOriginalRosterReplay_report plans keys mask V x tr hj row col msg (rawActual j) hAt hEdge))
  rw [hInput,hMask]
  dsimp only
  rw [hTape]
  let d := mbqcOriginalRosterCuts plans S cap modeActual step
  let test : NativePacketReadPath P.n (fun j => (d j).width) :=
    ⟨step,fun _ => [],rawActual,fun j => (d j).select,fun j => (d j).accept⟩
  change validateCopies plans 0 keys mask V x tr = true ↔ test.passes 0 e passTape
  exact hRead.symm.trans (cvqcPrivate5_packetPasses_congr path test (fun _ _ => Iff.rfl) 0 e passTape)

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedPadReplacement


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate6_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev cvqcPrivate6_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows

/-- A complete original raw graph path permits any terminal binary pad
table with the same public angle tape, public terminal corrections,
and strict graph verdict. -/
theorem mbqcOriginalRosterSeed_replaceTerminalPads (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (seed : cvqcPrivate6_Seed plans) (pads : cvqcPrivate6_Rows plans → ZMod 2 × ZMod 2) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let K := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
    let openSeed (s : cvqcPrivate6_Seed plans) := K ((mbqcOriginalRosterInputKeysEquiv plans).symm s.1,
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step s.2).1)
    let key := mbqcOriginalRosterTerminalPauliKeyCut plans (k := e) le_rfl hCols
    let pass (s : cvqcPrivate6_Seed plans) :=
      let keys := List.ofFn s.1
      let mask := List.ofFn s.2
      let next := retainedNext plans keys mask V x
      validateCopies plans 0 keys mask V x (adaptiveResourceHistory P next start e a []) = true
    ∃ seed' : cvqcPrivate6_Seed plans,
      (key (openSeed seed').1).1 = pads ∧
      (key (openSeed seed').1).2 = (key (openSeed seed).1).2 ∧
      (openSeed seed').2 = (openSeed seed).2 ∧
      (pass seed' ↔ pass seed) := by
  intro e cap mode step raw D K openSeed key pass
  let E := (((mbqcOriginalRosterInputKeysEquiv plans).symm.prodCongr
      (mbqcOriginalRosterMaskTapeEquiv plans S cap mode step)).trans (Equiv.prodAssoc _ _ _).symm).trans
      (K.prodCongr (Equiv.refl _))
  let new := key.symm (pads,(key (openSeed seed).1).2)
  let seed' := E.symm ((new,(openSeed seed).2),(E seed).2)
  have he : openSeed seed' = (new,(openSeed seed).2) :=
    congrArg Prod.fst (E.apply_symm_apply ((new,(openSeed seed).2),(E seed).2))
  have hKey : key (openSeed seed').1 = (pads,(key (openSeed seed).1).2) :=
    (congrArg (fun u => key u.1) he).trans (key.apply_symm_apply _)
  have hBoth : (openSeed seed').2 = (openSeed seed).2 := by rw [he]
  have hPhase : (key (openSeed seed').1).2 = (key (openSeed seed).1).2 := by rw [hKey]
  refine ⟨seed',congrArg Prod.fst hKey,hPhase,hBoth,?_⟩
  let test : NativePacketReadPath P.n (fun j => (D j).width) := ⟨step,fun _ => [],raw,fun j => (D j).select,fun j => (D j).accept⟩
  have hPass (s : cvqcPrivate6_Seed plans) : pass s ↔ test.passes 0 e (openSeed s).2.2 :=
    mbqcOriginalRosterSeedGraphGuard P plans S V x start a s
  rw [hPass seed',hPass seed,hBoth]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedSelectedSupport


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12800

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate7_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev cvqcPrivate7_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows

/-- The opened original graph measurements and the public terminal
correction on one fixed raw graph path. -/
def mbqcOriginalRosterSeedPublicRecord (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (seed : cvqcPrivate7_Seed plans) :
    let e := mbqcPlanEdgeRounds plans
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts plans S (V.msgBound x) mode step
    (cvqcPrivate7_Rows plans → ZMod 4) × (MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e ×
      FutureUseMasks (fun j => (D j).width) 0 e) := by
  intro e mode step D
  let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
  let K := mbqcOriginalRosterFixedRawKeyTape D raw e 0 e (Nat.zero_add e)
  let opened := K ((mbqcOriginalRosterInputKeysEquiv plans).symm seed.1,
    (mbqcOriginalRosterMaskTapeEquiv plans S (V.msgBound x) mode step seed.2).1)
  let key := mbqcOriginalRosterTerminalPauliKeyCut plans (k := e) le_rfl hCols
  exact ((key opened.1).2,opened.2)

/-- The complete original raw path admits all selected pad words on
the same opened graph and terminal correction. Prescribing the pads
does not change the original graph guard at the final preparation cut. -/
theorem mbqcOriginalRosterSeed_replaceSelectedPads {A : Type*} (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (seed : cvqcPrivate7_Seed plans) (selected : A ↪ cvqcPrivate7_Rows plans) (p : A → ZMod 2 × ZMod 2) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let pad := mbqcOriginalRosterSeedTerminalPads P plans S V x start hCols a
    let publicRecord := mbqcOriginalRosterSeedPublicRecord P plans S V x start hCols a
    let pass (s : cvqcPrivate7_Seed plans) :=
      let keys := List.ofFn s.1
      let mask := List.ofFn s.2
      let next := retainedNext plans keys mask V x
      validateCopies plans 0 keys mask V x
        (adaptiveResourceHistory P next start (e+t) (appendPath P start e t a b) []) = true
    ∃ seed' : cvqcPrivate7_Seed plans,
      pad seed' ∘ selected = p ∧ publicRecord seed' = publicRecord seed ∧ (pass seed' ↔ pass seed) := by
  intro e t pad publicRecord pass
  let extend := Function.extend selected p (pad seed)
  have hExtend : extend ∘ selected = p := funext fun j => selected.injective.extend_apply p (pad seed) j
  let graphPass (s : cvqcPrivate7_Seed plans) :=
    let keys := List.ofFn s.1
    let mask := List.ofFn s.2
    let next := retainedNext plans keys mask V x
    validateCopies plans 0 keys mask V x (adaptiveResourceHistory P next start e a []) = true
  have hPass (s : cvqcPrivate7_Seed plans) : pass s ↔ graphPass s := by
    let keys := List.ofFn s.1
    let mask := List.ofFn s.2
    let next := retainedNext plans keys mask V x
    let before := adaptiveResourceHistory P next start e a []
    have hBefore : before.length = e := by
      simpa only [List.length_nil,zero_add] using adaptiveResourceHistory_length P next start e a []
    change validateCopies plans 0 keys mask V x (adaptiveResourceHistory P next start (e+t) (appendPath P start e t a b) []) = true ↔
      validateCopies plans 0 keys mask V x before = true
    rw [adaptiveResourceHistory_appendPath]
    change validateCopies plans 0 keys mask V x (before++(adaptiveRecords P next (start+e) t b before).map Prod.snd) = true ↔ _
    rw [validateCopies_append_after_graph plans keys mask V x before _ hBefore.ge]
  obtain ⟨seed',hPad,hPhase,hOpen,hGraph⟩ := mbqcOriginalRosterSeed_replaceTerminalPads P plans S V x start hCols a seed extend
  have hPad' : pad seed' = extend := hPad
  have hGuard' : graphPass seed' ↔ graphPass seed := hGraph
  have hPublic : publicRecord seed' = publicRecord seed := Prod.ext hPhase hOpen
  exact ⟨seed',(congrArg (fun f => f ∘ selected) hPad').trans hExtend,hPublic,
    (hPass seed').trans (hGuard'.trans (hPass seed).symm)⟩

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end


