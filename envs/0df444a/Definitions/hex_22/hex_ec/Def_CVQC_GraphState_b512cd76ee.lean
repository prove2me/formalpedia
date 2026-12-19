-- Prove2me | Definitions.hex_22.hex_ec.Def_CVQC_GraphState_b512cd76ee
-- name    : CVQC_GraphState_b512cd76ee
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:50:17.160801+00:00
-- url     : https://prove2.me/theorems/22eccc8b-3daf-5d3a-9906-5800d54b6561
-- title:
--   MBQC Original Source Prefix
-- statement:
--   - **MBQC Original Source Prefix.** The original retained square supplies the graph from its literal prefix. Every unused source position has its original address in the unchanged reference.
--   - **MBQC Original Source Prefix Pads.** An exact local padded density in every active original source slot gives the actual original graph pad action, keeping every unused cell and arbitrary reference together.
--   - **MBQC Original Coherent Clean Charge.** On its original focus chart, a copy has zero charge precisely when its complete charge table on the original roster is zero.
--   - **MBQC Original Roster Trap Sites.** The tested-fault event on the original mixed-width tape is exactly existence of one of its native clocked checked flips.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalSourcePrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSourcePrefix.lean), [Lem_QSampVerif_NativeMBQCOriginalSourcePrefixPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSourcePrefixPads.lean), [Lem_QSampVerif_NativeMBQCOriginalCoherentCleanCharge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCoherentCleanCharge.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterTrapSites](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterTrapSites.lean), [Lem_QSampVerif_NativeMBQCOriginalSeedKraus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSeedKraus.lean), [Lem_QSampVerif_NativeMBQCOriginalSourceLoggedPrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSourceLoggedPrefix.lean), [Lem_QSampVerif_NativeMBQCOriginalCoherentTrapCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCoherentTrapCut.lean), [Lem_QSampVerif_NativeMBQCOriginalGeometryFocus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalGeometryFocus.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterSelectedOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterSelectedOutput.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterTrapMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterTrapMass.lean), [Lem_QSampVerif_NativeMBQCOriginalSourceEntry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSourceEntry.lean), [Lem_QSampVerif_NativeMBQCOriginalCoherentTrapHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCoherentTrapHistory.lean), [Lem_QSampVerif_NativeMBQCOriginalEdgeGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalEdgeGeometry.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterTrapBound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterTrapBound.lean), [Lem_QSampVerif_NativeMBQCOriginalSeparatedHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSeparatedHistory.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSourcePrefix.lean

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

import Definitions.hex_96.hex_48.Def_CVQC_GraphState_72b31024c2
import Definitions.hex_6e.hex_91.Def_CVQC_GraphState_5ef79d6287
import Definitions.hex_9d.hex_e1.Def_CVQC_GraphState_077577a1c5
import Definitions.hex_67.hex_31.Def_CVQC_GraphState_05825276ee
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_40.hex_e7.Def_CVQC_GraphState_58cf1b9431
import Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefix


set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

/-- The original retained square supplies the graph from its literal
prefix. Every unused source position has its original address in the
unchanged reference. -/
def nativeSourceGraphPrefixAddresses {r m : ℕ} [NeZero r] (hSize : m ≤ r*r) :
    Fin m ⊕ Fin (r*r-m) ≃ RSPTagVertex r :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hSize))).trans (rspTagVertexOrder r).symm

@[simp] theorem nativeSourceGraphPrefixAddresses_active {r m : ℕ} [NeZero r] (hSize : m ≤ r*r)
    (i : Fin m) : rspTagVertexOrder r (nativeSourceGraphPrefixAddresses hSize (.inl i)) = i.castLE hSize := by
  change rspTagVertexOrder r ((rspTagVertexOrder r).symm _) = _
  rw [Equiv.apply_symm_apply]
  exact Fin.ext rfl

/-- Place the actual retained square on the original graph chart,
carrying its unused computation sites together with the entire
original source reference. -/
def mbqcOriginalSourcePrefixBasis (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r]
    (hSize : mbqcPlanVertices plans ≤ r*r) (S : Type*) :
    MBQCOriginalRosterBasis plans (Qubits (r*r-mbqcPlanVertices plans) × S) 0 ≃
      (RSPTagVertex r → Bool) × S :=
  let m := mbqcPlanVertices plans
  let sites := nativeSourceGraphPrefixAddresses hSize
  let A := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin (r*r-m)) Bool).symm
  let B := A.trans (Equiv.arrowCongr sites (Equiv.refl Bool))
  (mbqcOriginalRosterInputEquiv plans _).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (B.prodCongr (Equiv.refl S)))

/-- Split the supplied square using the physical prefix and keep all
unused source states in the reference. This equality includes
every original copy, every original source vertex, and arbitrary
correlated memory beyond them. -/
theorem mbqcOriginalSourcePrefixBasis_product
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSize : mbqcPlanVertices plans ≤ r*r)
    {S : Type*} (ρ : Matrix S S ℂ) (bank : RSPTagVertex r → Matrix Bool Bool ℂ) :
    let addr := nativeSourceGraphPrefixAddresses hSize
    let E := mbqcOriginalSourcePrefixBasis plans hSize S
    let C := mbqcOriginalRosterInputEquiv plans (Qubits (r*r-mbqcPlanVertices plans) × S)
    (orientationProduct bank ⊗ₖ ρ).submatrix E E =
      (orientationProduct (fun i : Fin (mbqcPlanVertices plans) => bank (addr (.inl i))) ⊗ₖ
        (orientationProduct (fun i : Fin (r*r-mbqcPlanVertices plans) => bank (addr (.inr i))) ⊗ₖ ρ)).submatrix C C := by
  intro addr E C
  ext u v
  let A := (Equiv.sumArrowEquivProdArrow (Fin (mbqcPlanVertices plans)) (Fin (r*r-mbqcPlanVertices plans)) Bool).symm
  let key (w : RSPTagVertex r) := bank w ((E u).1 w) ((E v).1 w)
  have hJoin (z : MBQCOriginalRosterBasis plans (Qubits (r*r-mbqcPlanVertices plans) × S) 0)
      (i : Fin (mbqcPlanVertices plans) ⊕ Fin (r*r-mbqcPlanVertices plans)) :
      (E z).1 (addr i) = A ((C z).1,(C z).2.1) i := by
    change A ((C z).1,(C z).2.1) (addr.symm (addr i)) = _
    rw [Equiv.symm_apply_apply]
  have hProd : (∏ w : RSPTagVertex r, key w) =
      (∏ i : Fin (mbqcPlanVertices plans), bank (addr (.inl i)) ((C u).1 i) ((C v).1 i)) *
        (∏ j : Fin (r*r-mbqcPlanVertices plans), bank (addr (.inr j)) ((C u).2.1 j) ((C v).2.1 j)) := by
    rw [← addr.prod_comp key,Fintype.prod_sum_type]
    simp only [key,hJoin]
    rfl
  change (∏ w, key w) * ρ (C u).2.2 (C v).2.2 =
    (∏ i : Fin (mbqcPlanVertices plans), bank (addr (.inl i)) ((C u).1 i) ((C v).1 i)) *
      ((∏ i : Fin (r*r-mbqcPlanVertices plans), bank (addr (.inr i)) ((C u).2.1 i) ((C v).2.1 i)) *
        ρ (C u).2.2 (C v).2.2)
  rw [hProd,mul_assoc]

end

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefixPads


set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 12300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private theorem cvqcPrivate2_orientationProduct_mulVec {J : Type*} [Fintype J] [DecidableEq J]
    (P : J → Matrix Bool Bool ℂ) (ψ : J → Bool → ℂ) :
    orientationProduct P *ᵥ (fun x => ∏ j, ψ j (x j)) = fun x => ∏ j, (P j *ᵥ ψ j) (x j) := by
  funext x
  simp only [Matrix.mulVec,dotProduct,orientationProduct,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j (b : Bool) => P j (x j) b * ψ j b)).symm

private theorem cvqcPrivate2_nativeSourceMajoritySite_initialPad {r : ℕ} [NeZero r]
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool) (label : RSPTagVertex r → Axis × Bool)
    (v : RSPTagVertex r) (seedX : Bool) (seedT : ZMod 8) (key : Key)
    (hKey : let u := computationSiteLabel (label v).1 (label v).2
      let b := if v ∈ marks then s v else nativeSourceMajority r marks s
      rspInitialPadKey (if b then u.conjugate else u) seedX seedT = key) :
    let ψ := (computationSiteLabel (label v).1 (label v).2).unpadded
    let φ := padXT key.1 key.2 *ᵥ ψ
    nativeSourceMajorityComputation r marks s label v = Matrix.vecMulVec φ (star φ) := by
  intro ψ φ
  let b := if v ∈ marks then s v else nativeSourceMajority r marks s
  let u := computationSiteLabel (label v).1 (label v).2
  have hActual : nativeSourceMajorityComputation r marks s label v = orientedSourceTagState b (label v) := rfl
  change rspInitialPadKey (if b then u.conjugate else u) seedX seedT = key at hKey
  rw [hActual]
  rcases hLabel : label v with ⟨w,z⟩
  cases hb : b
  · have hk : rspInitialPadKey (computationSiteLabel w z) seedX seedT = key := by
      simpa only [u,hLabel,hb,Bool.false_eq_true,if_false] using hKey
    have h := sourceTagState_initialPad w z seedX seedT
    simpa only [ψ,φ,hLabel,hk,orientedSourceTagState,Bool.false_eq_true,if_false] using h
  · have hk : rspInitialPadKey (computationSiteLabel w z).conjugate seedX seedT = key := by
      simpa only [u,hLabel,hb,if_true] using hKey
    have h := sourceTagState_conjugated_initialPad w z seedX seedT
    simpa only [ψ,φ,hLabel,hk,orientedSourceTagState,if_true,RSPComputationLabel.unpadded_conjugate] using h

/-- An exact local padded density in every active original source slot
gives the actual original graph pad action, keeping every unused cell
and arbitrary reference together. -/
theorem mbqcOriginalSourcePrefixBasis_paddedDensity
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSize : mbqcPlanVertices plans ≤ r*r)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : Matrix S S ℂ)
    (bank : RSPTagVertex r → Matrix Bool Bool ℂ)
    (plain : Fin (mbqcPlanVertices plans) → Bool → ℂ)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (hSite : ∀ i : Fin (mbqcPlanVertices plans),
      let key := keys.getD i.val (0,0)
      let φ := padXT key.1 key.2 *ᵥ plain i
      bank (nativeSourceGraphPrefixAddresses hSize (.inl i)) = Matrix.vecMulVec φ (star φ)) :
    let m := mbqcPlanVertices plans
    let R := Qubits (r*r-m) × S
    let addr := nativeSourceGraphPrefixAddresses hSize
    let E := mbqcOriginalSourcePrefixBasis plans hSize S
    let C := mbqcOriginalRosterInputEquiv plans R
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let ψ (u : Qubits m) := ∏ i : Fin m, plain i (u i)
    let reference := orientationProduct (fun i : Fin (r*r-m) => bank (addr (.inr i))) ⊗ₖ ρ
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix R R ℂ)
    (orientationProduct bank ⊗ₖ ρ).submatrix E E = pad * clear * padᴴ := by
  intro m R addr E C B ψ reference clear pad
  rw [mbqcOriginalSourcePrefixBasis_product]
  let key (i : Fin m) := keys.getD i.val (0,0)
  let P (i : Fin m) := padXT (key i).1 (key i).2
  let G := orientationProduct P
  let site (i : Fin m) := P i *ᵥ plain i
  have hActive : orientationProduct (fun i : Fin m => bank (addr (.inl i))) =
      Matrix.vecMulVec (G *ᵥ ψ) (star (G *ᵥ ψ)) := by
    have hVector : G *ᵥ ψ = fun u => ∏ i : Fin m, site i (u i) := cvqcPrivate2_orientationProduct_mulVec P plain
    rw [hVector,funext hSite]
    ext u v
    simp only [orientationProduct,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_prod,Finset.prod_mul_distrib,site,P,key]
  have hPad : pad = (G ⊗ₖ (1 : Matrix R R ℂ)).submatrix C C := by
    unfold pad
    rw [mbqcOriginalRosterReplayKeys_input_bank]
    rfl
  change (orientationProduct (fun i : Fin m => bank (addr (.inl i))) ⊗ₖ reference).submatrix C C = _
  rw [hActive,nativeSourceInputPad_dyad,hPad,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

/-- All active original source slots have precisely their initial
physical graph pads. Trailing positions of the retained source
square remain in a fixed additional reference factor, with their
actual majority-state tensor. -/
theorem mbqcOriginalSourcePrefixBasis_majority
    (plans : List MBQCCopyPlan) {r : ℕ} [NeZero r] (hSize : mbqcPlanVertices plans ≤ r*r)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : Matrix S S ℂ)
    (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool) (label : RSPTagVertex r → Axis × Bool)
    (seedX : RSPTagVertex r → Bool) (seedT : RSPTagVertex r → ZMod 8)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (hKey : ∀ i : Fin (mbqcPlanVertices plans),
      let v := nativeSourceGraphPrefixAddresses hSize (.inl i)
      let p := computationSiteLabel (label v).1 (label v).2
      let b := if v ∈ marks then s v else nativeSourceMajority r marks s
      rspInitialPadKey (if b then p.conjugate else p) (seedX v) (seedT v) = keys.getD i.val (0,0)) :
    let m := mbqcPlanVertices plans
    let R := Qubits (r*r-m) × S
    let addr := nativeSourceGraphPrefixAddresses hSize
    let E := mbqcOriginalSourcePrefixBasis plans hSize S
    let C := mbqcOriginalRosterInputEquiv plans R
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let majority := nativeSourceMajorityComputation r marks s label
    let ψ (u : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (label (addr (.inl i))).1 (label (addr (.inl i))).2).unpadded (u i)
    let reference := orientationProduct (fun i : Fin (r*r-m) => majority (addr (.inr i))) ⊗ₖ ρ
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix R R ℂ)
    (orientationProduct majority ⊗ₖ ρ).submatrix E E = pad * clear * padᴴ := by
  intro m R addr E C B majority ψ reference clear pad
  apply mbqcOriginalSourcePrefixBasis_paddedDensity plans hSize ρ majority
    (fun i => (computationSiteLabel (label (addr (.inl i))).1 (label (addr (.inl i))).2).unpadded) keys mask V x tr
  intro i
  let v := addr (.inl i)
  exact cvqcPrivate2_nativeSourceMajoritySite_initialPad marks s label v (seedX v) (seedT v) (keys.getD i.val (0,0)) (hKey i)

end

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCleanCharge


set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate3_V (plans : List MBQCCopyPlan) (i : Fin plans.length) (t : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take t)

private abbrev cvqcPrivate3_W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private theorem cvqcPrivate3_zero_comp_equiv {A B C : Type*} [Zero C] (e : A ≃ B) (f : B → C) :
    f ∘ e = 0 ↔ f = 0 := by
  constructor
  · intro h
    funext b
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun h (e.symm b)
  · rintro rfl
    rfl

/-- On its original focus chart, a copy has zero charge precisely
when its complete charge table on the original roster is zero. -/
theorem mbqcOriginalRosterFocusCharacters_zero_iff {plans : List MBQCCopyPlan} {k ref offset : ℕ}
    (i : Fin plans.length) (h : mbqcOriginalCopyProgress plans k i = offset)
    (hRest : ∀ j : {j : Fin plans.length // j ≠ i}, mbqcOriginalCopyProgress plans k j.val = mbqcOriginalCopyProgress plans ref j.val)
    (f : MBQCOriginalRosterCharacters plans k) :
    let out := mbqcOriginalRosterFocusCharacters plans i h hRest f
    (out.1 = 0 ↔ f i = 0) ∧ ∀ j : {j : Fin plans.length // j ≠ i}, out.2 j = 0 ↔ f j.val = 0 := by
  intro out
  let e := Equiv.cast (congrArg (cvqcPrivate3_V plans i) h)
  let move (j : {j : Fin plans.length // j ≠ i}) := Equiv.cast (congrArg (cvqcPrivate3_V plans j.val) (hRest j))
  obtain ⟨hA,hI⟩ := mbqcOriginalRosterFocusCharacters_apply (plans := plans) (k := k) (ref := ref)
    (offset := offset) i h hRest f
  change out.1 = f i ∘ e.symm at hA
  change ∀ j, out.2 j = f j.val ∘ (move j).symm at hI
  refine ⟨?_,?_⟩
  · rw [hA]
    exact cvqcPrivate3_zero_comp_equiv e.symm _
  · intro j
    rw [hI]
    exact cvqcPrivate3_zero_comp_equiv (move j).symm _

/-- Original source frequencies cannot spread to a different raw
copy. A zero charge on a designated original copy stays zero through
that copy's updates and every other copy's physical cut. -/
theorem mbqcOriginalRosterCutAt_coherentCharge_zero {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k) (target : Fin plans.length) (hTarget : u.charge target = 0)
    (q : cvqcPrivate3_W (mbqcOriginalRosterCutAt plans S hk cap mode s) × cvqcPrivate3_W (mbqcOriginalRosterCutAt plans S hk cap mode s))
    (d : cvqcPrivate3_W (mbqcOriginalRosterCutAt plans S hk cap mode s)) (b : Bool) :
    (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b).charge target = 0 := by
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let inC := mbqcOriginalRosterEdgeCharactersBefore plans hk
  let outC := mbqcOriginalRosterEdgeCharactersAfter plans hk
  let angles := mbqcOriginalCopyAngles plans[i].shape.rows plans[i].shape.columns r 1 (a,())
  let move := mbqcOriginalCopyCoherentAdvance (u.focus hk) cap s raw (mode i) angles q d b
  let new := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a u q d b
  have hBefore := mbqcOriginalRosterFocusCharacters_zero_iff (plans := plans) (k := k) (ref := k)
    (offset := r) i (mbqcOriginalCopyProgress_current plans hk).1 (fun _ => rfl) u.charge
  have hAfter := mbqcOriginalRosterFocusCharacters_zero_iff (plans := plans) (k := k+1) (ref := k)
    (offset := r+1) i (mbqcOriginalCopyProgress_current plans hk).2
    (fun j => mbqcOriginalCopyProgress_away plans hk j.val j.property) new.charge
  change (((inC u.charge).1 = 0 ↔ u.charge i = 0) ∧
    ∀ j : {j : Fin plans.length // j ≠ i}, (inC u.charge).2 j = 0 ↔ u.charge j.val = 0) at hBefore
  change (((outC new.charge).1 = 0 ↔ new.charge i = 0) ∧
    ∀ j : {j : Fin plans.length // j ≠ i}, (outC new.charge).2 j = 0 ↔ new.charge j.val = 0) at hAfter
  have hChart : outC new.charge = (move.charge,(inC u.charge).2) := Equiv.apply_symm_apply outC _
  rw [hChart] at hAfter
  change new.charge target = 0
  by_cases hh : target = i
  · subst target
    apply hAfter.1.mp
    exact mbqcOriginalCopyCoherentAdvance_charge_zero (u.focus hk) (hBefore.1.mpr hTarget)
      cap s raw (mode i) angles q d b
  · let j : {j : Fin plans.length // j ≠ i} := ⟨target,hh⟩
    exact (hAfter.2 j).mp ((hBefore.2 j).mpr hTarget)

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTrapSites


set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection HNTest.RSPMBQCSharedReplay
open scoped Classical

/-- The tested-fault event on the original mixed-width tape is exactly
existence of one of its native clocked checked flips. -/
theorem mbqcOriginalRosterTrapFaultTape_iff_clock (plans : List MBQCCopyPlan) (target : Fin plans.length) (color : Bool)
    (m : ℕ → ℕ) (labels : ∀ j, NativeMeasuredWord (m j) × NativeMeasuredWord (m j)) (k h : ℕ) :
    mbqcOriginalRosterTrapFaultTape plans target color m k h (MBQCOriginalCopyChoices.padTape labels k h) ↔
      ∃ j, k ≤ j ∧ j < k+h ∧ mbqcOriginalRosterTrapFaultAt plans target color j (labels j) := by
  induction h generalizing k with
  | zero =>
    exact ⟨False.elim,fun ⟨j,hj,hJ,_⟩ => by omega⟩
  | succ h ih =>
    change (mbqcOriginalRosterTrapFaultAt plans target color k (labels k) ∨
      mbqcOriginalRosterTrapFaultTape plans target color m (k+1) h (MBQCOriginalCopyChoices.padTape labels (k+1) h)) ↔ _
    rw [ih]
    constructor
    · rintro (hHere | ⟨j,hj,hJ,hFault⟩)
      · exact ⟨k,le_rfl,by omega,hHere⟩
      · exact ⟨j,by omega,by omega,hFault⟩
    · rintro ⟨j,hj,hJ,hFault⟩
      obtain rfl | hAfter := eq_or_lt_of_le hj
      · exact Or.inl hFault
      · exact Or.inr ⟨j,by omega,by omega,hFault⟩

/-- A flipped paper trap-test site of the chosen color occurs at its
unique original protocol clock in the refined physical graph tape. -/
theorem mbqcOriginalRosterSiteFlip_trapFault (plans : List MBQCCopyPlan) (target : Fin plans.length) (color : Bool)
    (m : ℕ → ℕ) (labels : ∀ j, NativeMeasuredWord (m j) × NativeMeasuredWord (m j))
    (v : Fin plans[target].shape.rows × Fin (plans[target].shape.columns-1))
    (hColor : TrapCopy.brickColor v = color)
    (hFlip : ∃ j, (labels (mbqcOriginalRosterSiteClock plans target v)).1 j = 1) :
    let h := mbqcPlanEdgeRounds plans
    mbqcOriginalRosterTrapFaultTape plans target color m 0 h (MBQCOriginalCopyChoices.padTape labels 0 h) := by
  intro h
  let k := mbqcOriginalRosterSiteClock plans target v
  have hCol : v.2.val+1 < plans[target].shape.columns := by have := v.2.isLt; omega
  obtain ⟨hClock,hCopy,hEdge⟩ := mbqcOriginalRosterHorizontal_address_at plans target v.1.val v.2.val v.1.isLt hCol
  have hk : k < h := hClock
  let i := mbqcOriginalEdgeCopy plans hk
  let isEdge (j : Fin plans.length) := (brickworkEdges plans[j].shape.rows plans[j].shape.columns)[
    (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? = some (.horizontal v.1.val v.2.val)
  have hHere : isEdge i := (congrArg isEdge hCopy).mpr hEdge
  have hTest : (TrapCopy.brickColor (mbqcOriginalHorizontalLeft hHere).val == color) = true := by
    have hB : TrapCopy.brickColor (mbqcOriginalHorizontalLeft hHere).val = color := hColor
    simp only [hB,beq_self_eq_true]
  apply (mbqcOriginalRosterTrapFaultTape_iff_clock plans target color m labels 0 h).mpr
  exact ⟨k,Nat.zero_le _,by simpa only [Nat.zero_add] using hk,hk,hCopy,v.1.val,v.2.val,hHere,hTest,hFlip⟩

/-- Read a checked flip from the common original public Pauli width
tape. This uses the same selected site and native address as the test. -/
theorem mbqcOriginalRosterPublicSiteFlip_trapFault (plans : List MBQCCopyPlan) (target : Fin plans.length) (color : Bool)
    (labels : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j))
    (v : Fin plans[target].shape.rows × Fin (plans[target].shape.columns-1))
    (hColor : TrapCopy.brickColor v = color) (hFlip : mbqcOriginalRosterSiteFlip plans labels target v = true) :
    mbqcOriginalRosterTrapFaultTape plans target color (mbqcOriginalRosterGraphWidth plans) 0 (mbqcPlanEdgeRounds plans)
      (MBQCOriginalCopyChoices.padTape labels 0 (mbqcPlanEdgeRounds plans)) := by
  apply mbqcOriginalRosterSiteFlip_trapFault plans target color (mbqcOriginalRosterGraphWidth plans) labels v hColor
  unfold mbqcOriginalRosterSiteFlip at hFlip
  exact ⟨_,of_decide_eq_true hFlip⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedKraus


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate5_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- On the original graph and terminal raw histories, the signed seed
replay is exactly the retained check applied to the actual native
Kraus product on the paired padded amplitudes. -/
theorem mbqcOriginalRosterSeedCoherentDensity_kraus (P : Prover) (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) (seed : cvqcPrivate5_Seed plans) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let keys := List.ofFn seed.1
    let mask := List.ofFn seed.2
    let next := retainedNext plans keys mask V x
    let path := appendPath P start e t a b
    let book := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
    let history := adaptiveResourceHistory P next start (e+t) path []
    let K := adaptivePathKraus P next start (e+t) path []
    mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux u v seed =
      if validateCopies plans 0 keys mask V x history then
        K * Matrix.vecMulVec (u.ket book aux) (star (v.ket book aux)) * Kᴴ else 0 := by
  intro e t keys mask next path book history K
  have hK (w : MBQCOriginalRosterCoherentSide P.n plans S 0) :
      (adaptivePath P next start (e+t) path [] (w.ket book aux)).2 = K *ᵥ w.ket book aux :=
    (adaptivePathKraus_apply P next start (e+t) path [] _).symm
  have hHistory : (adaptivePath P next start (e+t) path [] (u.ket book aux)).1 = history :=
    congrArg Prod.fst (adaptivePath_eq_replay P next start (e+t) path [] (u.ket book aux))
  unfold mbqcOriginalRosterSeedCoherentDensity
  dsimp only
  change (if validateCopies plans 0 keys mask V x (adaptivePath P next start (e+t) path [] (u.ket book aux)).1 then
    Matrix.vecMulVec (adaptivePath P next start (e+t) path [] (u.ket book aux)).2
      (star (adaptivePath P next start (e+t) path [] (v.ket book aux)).2) else 0) = _
  rw [hHistory,hK u,hK v]
  simp only [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceLoggedPrefix


set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

/-- The complete original source log after the checked-tag averaging
still gives precisely the retained first-slot key at each active
graph address, using the original four fresh seed bits. -/
theorem NativeSourceOrientationHistory.graphLabels_originalKey
    {S : QFHEScheme} {κ L n r m : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hSize : m ≤ r*r) (tape : Str) (i : Fin m) :
    let v := nativeSourceGraphPrefixAddresses hSize (.inl i)
    let p := x.graphLabels marks a v 0
    (rspMBQCKeyList (x.log.withCheckedTags r marks a) m tape).getD i.val (0,0) =
      rspInitialPadKeyOfCoins (computationSiteLabel p.1 p.2) (rspInitialPadSeedAt tape i.val) := by
  intro v p
  rw [rspMBQCKeyList_eq_of_computationLabels _ x.log m tape (RSPAttemptLog.withCheckedTags_computation r marks x.log a)]
  unfold rspMBQCKeyList
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_range] using i.isLt),
    List.getElem_map,List.getElem_range]
  have hIndex : i.val < x.log.retained.reverse.length := by
    rw [List.length_reverse]
    exact ((i.isLt.trans_le hSize).trans_le x.kept)
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hIndex),List.getElem_map]
  have hAt : x.log.retained.reverse[i.val]'hIndex = keptAtTagVertex r x.log x.kept v := by
    unfold keptAtTagVertex
    congr 1
    exact (congrArg Fin.val (nativeSourceGraphPrefixAddresses_active hSize i)).symm
  rw [hAt,← computationSiteLabel_record]
  rfl

/-- In the original majority sector the graph input pad conjugation
uses the exact verifier key book at its physical MBQC entry. -/
theorem NativeSourceOrientationHistory.graphOriginalMajority_prefix
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I)
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hMajority : nativeSourceMajority r marks (X.orientation marks) = false)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref] (ρ : Matrix Ref Ref ℂ)
    (tape mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    let m := mbqcPlanVertices plans
    let R := Qubits (r*r-m) × Ref
    let addr := nativeSourceGraphPrefixAddresses hSize
    let E := mbqcOriginalSourcePrefixBasis plans hSize Ref
    let C := mbqcOriginalRosterInputEquiv plans R
    let keys := rspMBQCKeyList (X.log.withCheckedTags r marks a) m tape
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let label (v : RSPTagVertex r) := X.graphLabels marks a v 0
    let majority := nativeSourceMajorityComputation r marks (X.orientation marks) label
    let ψ (u : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (label (addr (.inl i))).1 (label (addr (.inl i))).2).unpadded (u i)
    let reference := orientationProduct (fun i : Fin (r*r-m) => majority (addr (.inr i))) ⊗ₖ ρ
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix R R ℂ)
    (orientationProduct majority ⊗ₖ ρ).submatrix E E = pad * clear * padᴴ := by
  intro m R addr E C keys B label majority ψ reference clear pad
  let seed (v : RSPTagVertex r) := rspInitialPadSeedAt tape (rspTagVertexOrder r v).val
  let t (v : RSPTagVertex r) := ZMod.finEquiv 8 (bitsEquivFin 3 (Fin.tail (seed v)))
  apply mbqcOriginalSourcePrefixBasis_majority plans hSize ρ marks (X.orientation marks) label
    (fun v => seed v 0) t keys mask V x tr
  intro i
  let v := addr (.inl i)
  have hOrient : (if v ∈ marks then X.orientation marks v else nativeSourceMajority r marks (X.orientation marks)) = false := by
    by_cases h : v ∈ marks
    · simp only [if_pos h,NativeSourceOrientationHistory.orientation]
    · simp only [if_neg h,hMajority]
  have hSlot := congrArg Fin.val (nativeSourceGraphPrefixAddresses_active hSize i)
  change (rspTagVertexOrder r v).val = i.val at hSlot
  change rspInitialPadKey (if (if v ∈ marks then X.orientation marks v else nativeSourceMajority r marks (X.orientation marks))
    then (computationSiteLabel (label v).1 (label v).2).conjugate else computationSiteLabel (label v).1 (label v).2)
    (seed v 0) (t v) = keys.getD i.val (0,0)
  rw [hOrient,if_neg Bool.false_ne_true]
  have hKey := X.graphLabels_originalKey marks a hSize tape i
  change keys.getD i.val (0,0) =
    rspInitialPadKeyOfCoins (computationSiteLabel (label v).1 (label v).2) (rspInitialPadSeedAt tape i.val) at hKey
  rw [hKey]
  unfold t seed rspInitialPadKeyOfCoins
  rw [hSlot]

end

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapCut


set_option autoImplicit false
set_option maxHeartbeats 7400000
set_option maxRecDepth 10700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate7_CopyState (rows cols r : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take r) → Bool

private abbrev cvqcPrivate7_W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private theorem cvqcPrivate7_trapProduct_reindex {rows cols j k : ℕ} (h : j = k)
    (color : Bool) (c : ℂ) (p : cvqcPrivate7_CopyState rows cols j) :
    mbqcOriginalTrapLiveProduct rows cols k color c ((Equiv.cast (congrArg (cvqcPrivate7_CopyState rows cols) h)) p,()) =
      mbqcOriginalTrapLiveProduct rows cols j color c (p,()) := by
  subst k
  rfl

private theorem cvqcPrivate7_graphHorizontalWord_nonzero {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)) (hq : ∃ j, q j = 1) :
    nativeMBQCMeasuredBit (mbqcOriginalCopyHorizontalWord h q) = true := by
  obtain ⟨j,hj⟩ := hq
  let w : mbqcOriginalCopyMeasuredWidth rows cols k = 1 := by simp only [mbqcOriginalCopyMeasuredWidth,h]
  have hAt {a b : ℕ} (e : a = b) (x : NativeMeasuredWord a) (l : Fin a) :
      Equiv.cast (congrArg NativeMeasuredWord e) x (finCongr e l) = x l := by subst b; rfl
  have hBit := hAt w q j
  have hZero : finCongr w j = (0 : Fin 1) := Subsingleton.elim _ _
  rw [hZero,hj] at hBit
  change decide ((Equiv.cast (congrArg NativeMeasuredWord w) q) 0 = 1) = true
  exact decide_eq_true hBit

/-- One original charged graph cut preserves a designated trap's clear
factor and its zero charge. A measured flip tested by that trap forces
its scalar to zero even with arbitrary coherent charges on the other
copies and an arbitrary full original ciphertext operator. -/
theorem mbqcOriginalRosterCutAt_coherentTrapProduct {n k : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (w : MBQCOriginalRosterCoherentSide n plans S k)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (target : Fin plans.length) (color : Bool) (α : ℂ)
    (hMode : mode target = (MBQCCopyChoice.trap color).mode)
    (hClear : w.clear = mbqcOriginalRosterClearProduct u η)
    (hCharge : w.charge target = 0)
    (hTrap : u target = fun p => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
      (mbqcOriginalCopyProgress plans k target) color α (p,())) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    ∀ (q : cvqcPrivate7_W D × cvqcPrivate7_W D) (d : cvqcPrivate7_W D) (b : Bool), d ∈ D.accept →
    let w' := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a w q d b
    ∃ (v : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ) (β : ℂ),
      w'.clear = mbqcOriginalRosterClearProduct v η ∧ w'.charge target = 0 ∧
      v target = (fun p => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
        (mbqcOriginalCopyProgress plans (k+1) target) color β (p,())) ∧
      ((α = 0 ∨ mbqcOriginalRosterTrapFaultAt plans target color k q) → β = 0) := by
  intro D q d b hAccept w'
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let w₀ : MBQCOriginalRosterCoherentSide n plans S k := ⟨w.cipher,mbqcOriginalRosterClearProduct u η,w.charge⟩
  have hW : w = w₀ := by
    change w = ⟨w.cipher,_,w.charge⟩
    rw [← hClear]
  obtain ⟨v,hNew,hActive,hIdle⟩ := mbqcOriginalRosterCutAt_coherent_clear_product (S := S)
    plans hk cap mode s raw a w.cipher u η w.charge q d b
  have hClear' : w'.clear = mbqcOriginalRosterClearProduct v η := by
    change (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a w q d b).clear = _
    rw [hW]
    exact hNew
  have hCharge' : w'.charge target = 0 :=
    mbqcOriginalRosterCutAt_coherentCharge_zero plans hk cap mode s raw a w target hCharge q d b
  by_cases ht : target = i
  · subst target
    let rows := plans[i].shape.rows
    let cols := plans[i].shape.columns
    let before := (mbqcOriginalCopyProgress_current plans hk).1
    let after := (mbqcOriginalCopyProgress_current plans hk).2
    let inChart := Equiv.cast (congrArg (cvqcPrivate7_CopyState rows cols) before)
    let outChart := Equiv.cast (congrArg (cvqcPrivate7_CopyState rows cols) after)
    let f := (mbqcOriginalRosterEdgeCharactersBefore plans hk w.charge).1
    let φ : MBQCOriginalCopyCoherentSide n rows cols Unit r := ⟨0,fun p => u i (inChart.symm p.1),f⟩
    let angles := mbqcOriginalCopyAngles rows cols r 1 (a,())
    let word := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols r)
    let q₀ : word × word := q
    let d₀ : word := d
    have hFocus := (mbqcOriginalRosterFocusCharacters_zero_iff (plans := plans) (k := k) (ref := k)
      (offset := r) i before (fun _ => rfl) w.charge).1.mpr hCharge
    have hNext : v i = fun p => (mbqcOriginalCopyCoherentAdvance φ cap s raw (mode i) angles q₀ d₀ b).clear
        (outChart p,()) := hActive
    have hLocal := mbqcOriginalCopyCoherentAdvance_clear_uncharged
      (mbqcOriginalEdgeCopy_at plans hk) φ hFocus cap s raw (mode i) angles q₀ d₀ b
    cases b
    · have hIn : φ.clear = mbqcOriginalTrapLiveProduct rows cols r color α := by
        funext ⟨p,z⟩
        change u i (inChart.symm p) = _
        rw [hTrap]
        have hAgain := cvqcPrivate7_trapProduct_reindex (rows := rows) (cols := cols) before color α (inChart.symm p)
        change mbqcOriginalTrapLiveProduct rows cols r color α (inChart (inChart.symm p),()) = _ at hAgain
        rw [Equiv.apply_symm_apply] at hAgain
        cases z
        exact hAgain.symm
      have hPass : d₀ ∈ mbqcOriginalCopyAccept rows cols (MBQCCopyChoice.trap color).mode r := by
        change d₀ ∈ mbqcOriginalCopyAccept rows cols (mode i) r at hAccept
        rw [hMode] at hAccept
        exact hAccept
      obtain ⟨β,hStep,hZero⟩ := mbqcOriginalTrapLiveProduct_step (rows := rows) (cols := cols) (k := r)
        (mbqcOriginalEdgeCopy_at plans hk) color α q₀ d₀ hPass
      refine ⟨v,β,hClear',hCharge',?_,?_⟩
      · rw [hNext,hLocal]
        simp only [Bool.false_eq_true,if_false,hIn,hMode]
        funext p
        exact (congrFun hStep (outChart p,())).trans (cvqcPrivate7_trapProduct_reindex (rows := rows) (cols := cols) after color β p)
      · rintro (hα | ⟨hClock,hCopy,x,y,hEdge,hColor,hNonzero⟩)
        · exact hZero (Or.inl hα)
        · exact hZero (Or.inr ⟨x,y,hEdge,hColor,cvqcPrivate7_graphHorizontalWord_nonzero hEdge q₀.1 hNonzero⟩)
    · refine ⟨v,0,hClear',hCharge',?_,fun _ => rfl⟩
      rw [hNext,hLocal]
      simp only [if_true,Pi.zero_apply,mbqcOriginalTrapLiveProduct,zero_mul]
      rfl
  · let j : {j : Fin plans.length // j ≠ i} := ⟨target,ht⟩
    let away := mbqcOriginalCopyProgress_away plans hk target ht
    refine ⟨v,α,hClear',hCharge',?_,?_⟩
    · have hU := hIdle j
      change v target = u target ∘ (Equiv.cast (congrArg (cvqcPrivate7_CopyState plans[target].shape.rows plans[target].shape.columns) away)) at hU
      rw [hU,hTrap]
      funext p
      exact cvqcPrivate7_trapProduct_reindex away color α p
    · rintro (hZero | ⟨hClock,hCopy,_⟩)
      · exact hZero
      · exact (ht hCopy.symm).elim

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalGeometryFocus


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev cvqcPrivate8_Word (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) :=
  MBQCOriginalRosterVertex plans k i → Bool

/-- Compare the exact copy's live wire word across private choices
with the same graph dimensions and the same public clock. -/
def mbqcOriginalRosterGeometryWord {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length) :
    cvqcPrivate8_Word p k i ≃ cvqcPrivate8_Word q k (mbqcOriginalRosterGeometryCopies h i) :=
  let E := mbqcOriginalRosterGeometryCopies h
  let hd := mbqcOriginalRosterGeometry_copy_dimensions h i
  let hr : p[i].shape.rows = q[E i].shape.rows := congrArg Prod.fst hd
  let hc : p[i].shape.columns = q[E i].shape.columns := congrArg Prod.snd hd
  let ht := mbqcOriginalRosterGeometry_copy_progress h k i
  Equiv.cast (by
    change (MBQCOriginalLiveVertex p[i].shape.rows p[i].shape.columns
      ((brickworkEdges p[i].shape.rows p[i].shape.columns).take (mbqcOriginalCopyProgress p k i)) → Bool) =
      (MBQCOriginalLiveVertex q[E i].shape.rows q[E i].shape.columns
        ((brickworkEdges q[E i].shape.rows q[E i].shape.columns).take (mbqcOriginalCopyProgress q k (E i))) → Bool)
    rw [hr,hc,ht])

theorem mbqcOriginalRosterGeometryBasis_copy {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) {S : Type*} {k : ℕ}
    (x : MBQCOriginalRosterBasis p S k) (i : Fin p.length) :
    (mbqcOriginalRosterGeometryBasis h S k x).1 (mbqcOriginalRosterGeometryCopies h i) =
      mbqcOriginalRosterGeometryWord h k i (x.1 i) :=
  (mbqcOriginalRosterGeometryCopies h).piCongr_apply_apply (mbqcOriginalRosterGeometryWord h k) x.1 i

/-- The same coordinates on all unfocused original copies are carried
with the unchanged arbitrary spectator. -/
def mbqcOriginalRosterGeometryRest {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (S : Type*) (k : ℕ) (i : Fin p.length) :
    MBQCOriginalRosterRest p S k i ≃ MBQCOriginalRosterRest q S k (mbqcOriginalRosterGeometryCopies h i) :=
  let E := mbqcOriginalRosterGeometryCopies h
  let F := E.subtypeEquiv (p := fun j => j ≠ i) (q := fun j => j ≠ E i) fun _ => E.injective.ne_iff.symm
  (F.piCongr fun j => mbqcOriginalRosterGeometryWord h k j.val).prodCongr (Equiv.refl S)

/-- Focusing the addressed copy is consistent with the common original
live basis on two private real and test plans with the same dimensions. -/
theorem mbqcOriginalRosterFocus_geometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) {S : Type*} {k : ℕ}
    (i : Fin p.length) (x : MBQCOriginalRosterBasis p S k) :
    mbqcOriginalRosterFocus q S k (mbqcOriginalRosterGeometryCopies h i) (mbqcOriginalRosterGeometryBasis h S k x) =
      ((mbqcOriginalRosterGeometryWord h k i).prodCongr (mbqcOriginalRosterGeometryRest h S k i))
        (mbqcOriginalRosterFocus p S k i x) := by
  let E := mbqcOriginalRosterGeometryCopies h
  let F := E.subtypeEquiv (p := fun j => j ≠ i) (q := fun j => j ≠ E i) fun _ => E.injective.ne_iff.symm
  apply Prod.ext
  · exact mbqcOriginalRosterGeometryBasis_copy h x i
  · apply Prod.ext
    · funext j
      obtain ⟨a,rfl⟩ := F.surjective j
      let T (y : {j : Fin p.length // j ≠ i}) : cvqcPrivate8_Word p k y.val ≃ cvqcPrivate8_Word q k (F y).val :=
        mbqcOriginalRosterGeometryWord h k y.val
      let v (y : {j : Fin p.length // j ≠ i}) : cvqcPrivate8_Word p k y.val := x.1 y.val
      let G := F.piCongr (W := fun y => cvqcPrivate8_Word p k y.val) (Z := fun z => cvqcPrivate8_Word q k z.val) T
      change (mbqcOriginalRosterGeometryBasis h S k x).1 (E a.val) = G v (F a)
      exact (mbqcOriginalRosterGeometryBasis_copy h x a.val).trans
        (F.piCongr_apply_apply (W := fun y => cvqcPrivate8_Word p k y.val) (Z := fun z => cvqcPrivate8_Word q k z.val) T v a).symm
    · rfl

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterSelectedOutput


set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 9950

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate9_Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows
private abbrev cvqcPrivate9_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- The original terminal selected-resource matrix before any
distillation or target round. -/
def mbqcOriginalRosterSelectedFinish {A : Type*} [Fintype A]
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap start : ℕ) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (raw : ∀ k, Qubits (nativePacketProverStep P (start+k)).outW.length)
    (tail : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (angles : MBQCOriginalCopyChoices (fun k =>
      (mbqcOriginalRosterCuts plans S cap mode (fun j => nativePacketProverStep P (start+j)) k).Angle)
      0 (mbqcPlanEdgeRounds plans)) (aux : Matrix S S ℂ)
    (u v : MBQCOriginalRosterCoherentSide P.n plans S (mbqcPlanEdgeRounds plans))
    (selected : A ↪ cvqcPrivate9_Rows plans) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  let E := mbqcOriginalRosterTerminalFlatEquiv plans S le_rfl hCols
  let chart := mbqcOriginalRosterTerminalFlatCharacters plans le_rfl hCols
  let response := mbqcOriginalRosterTerminalOperator P plans S cap start mode raw tail angles
  let K (τ : cvqcPrivate9_Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans S (mbqcPlanEdgeRounds plans)) :=
    (response τ * w.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
  (Fintype.card (cvqcPrivate9_Rows plans → ZMod 4) : ℂ)⁻¹ •
    (∑ τ : cvqcPrivate9_Rows plans → ZMod 4, (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ p : A → ZMod 2 × ZMod 2,
      mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (K τ u) (K τ v) (u.clear ∘ E.symm) (v.clear ∘ E.symm)
        (chart u.charge) (chart v.charge))

/-- The actual accepted original preparation transcript has its exact
coherent selected-resource expansion. The chosen leaf embedding keeps
the original desired resource order. Each fresh selected binary pad is
independent of the retained clear density and both outer operators. -/
theorem mbqcOriginalRosterSeedCoherentSelectedOutput_average {A : Type*} [Fintype A]
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) (selected : A ↪ cvqcPrivate9_Rows plans) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    (Fintype.card (cvqcPrivate9_Seed plans) : ℂ)⁻¹ • (∑ seed : cvqcPrivate9_Seed plans,
      mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux u v seed) =
    (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
      let angle := mbqcOriginalRosterAngles D default 0 e f
      let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
      let endDyad j (L R : MBQCOriginalRosterCoherentSide P.n plans S j) :=
        if h : j = e then
          let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans S) h)
          mbqcOriginalRosterSelectedFinish P plans S cap start hCols mode raw b f aux (castSide L) (castSide R) selected
        else 0
      nativeCoherentFramedSuffix m (fun j => (D j).accept) advance advance endDyad 0 e u v := by
  intro e cap mode step raw D m default Public
  refine (mbqcOriginalRosterSeedCoherentOutput_average P plans S V x start hCols a b aux u v).trans ?_
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  apply nativeCoherentFramedSuffix_finishCongr
  rw [Nat.zero_add]
  intro L R
  simp only [dif_pos (show mbqcPlanEdgeRounds plans = e from rfl)]
  change mbqcOriginalRosterTerminalCoherentOutput P plans S cap start hCols mode raw b f aux L R =
    mbqcOriginalRosterSelectedFinish P plans S cap start hCols mode raw b f aux L R selected
  exact mbqcOriginalRosterTerminalCoherentOutput_selected P plans S cap start hCols mode raw b f aux L R selected

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTrapMass


set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate10_W := NativeMeasuredWord

private theorem cvqcPrivate10_originalReadWord_cast_eval {a b : ℕ} (h : a = b) (u : cvqcPrivate10_W a) (j : Fin b) :
    (Equiv.cast (congrArg cvqcPrivate10_W h)) u j = u ((finCongr h).symm j) := by
  subst b
  rfl

/-- The entire accepted original graph's private decoded mass is
bounded by its incoming norm times the exact original unaffected trap
predicate, for each fixed native public Pauli coefficient. -/
theorem mbqcOriginalRosterFramedClearPath_trapMass_le {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (bank real changed : Finset (Fin plans.length)) (colors : Fin plans.length → Bool)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans 0 j → ℂ) (η : S → ℂ)
    (hMode : ∀ j ∈ bank \ real, j ∉ changed → mode j = (MBQCCopyChoice.trap (colors j)).mode)
    (hInput : ∀ j ∈ bank \ real, j ∉ changed → u j = fun p => mbqcOriginalTrapLiveProduct plans[j].shape.rows
      plans[j].shape.columns (mbqcOriginalCopyProgress plans 0 j) (colors j) 1 (p,()))
    (labels : ∀ j, cvqcPrivate10_W (mbqcOriginalRosterCuts plans S cap mode step j).width × cvqcPrivate10_W (mbqcOriginalRosterCuts plans S cap mode step j).width) :
    let e := mbqcPlanEdgeRounds plans
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let q := MBQCOriginalCopyChoices.padTape labels 0 e
    let flip := mbqcOriginalRosterSiteFlip plans
      (fun j => (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) j,0))
    let passes := nativePreparationPauliPass changed (fun j => plans[j].shape.rows) (fun j => plans[j].shape.columns) flip
    let ψ := mbqcOriginalRosterClearProduct u η
    (∑ d : NativeFramedOutcomes m accept 0 e,
        bornWeight (nativeFramedClearPath accept (fun j => (D j).clear) 0 e q d ψ)) ≤
      bornWeight ψ * if ∀ j ∈ bank \ real, passes j (colors j) = true then 1 else 0 := by
  intro e D m accept q flip passes ψ
  by_cases hPass : ∀ j ∈ bank \ real, passes j (colors j) = true
  · rw [if_pos hPass,mul_one]
    exact mbqcOriginalRosterFramedClearPath_mass_le plans S cap mode step 0 e
      (by simp only [Nat.zero_add]; exact le_rfl) ψ q
  · push Not at hPass
    obtain ⟨j,hBank,hReject⟩ := hPass
    have hUnaffected : j ∉ changed := by
      intro hj
      exact hReject (by simp [passes,nativePreparationPauliPass,hj])
    have hDetect : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip j) (colors j) := by
      intro h
      exact hReject (by simp [passes,nativePreparationPauliPass,hUnaffected,h])
    unfold TrapCopy.acceptsTrapColor at hDetect
    push Not at hDetect
    obtain ⟨v,_,hColor,hRawFlip⟩ := hDetect
    have hFlip : flip j v = true := Bool.eq_true_of_not_eq_false hRawFlip
    let clock := mbqcOriginalRosterSiteClock plans j v
    let hWidth := mbqcOriginalRosterCuts_public_width plans S cap mode step clock
    let hOne := mbqcOriginalRosterSiteClock_width plans j v
    let site := (finCongr hOne).symm 0
    have hAt : (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) clock) site = 1 :=
      of_decide_eq_true hFlip
    have hLocal : ∃ x, (labels clock).1 x = 1 :=
      ⟨(finCongr hWidth).symm site,(cvqcPrivate10_originalReadWord_cast_eval hWidth (labels clock).1 site).symm.trans hAt⟩
    have hBad := mbqcOriginalRosterSiteFlip_trapFault plans j (colors j) m labels v hColor hLocal
    have hZero (d : NativeFramedOutcomes m accept 0 e) :
        nativeFramedClearPath accept (fun j => (D j).clear) 0 e q d ψ = 0 :=
      mbqcOriginalRosterFramedClearPath_trap_zero plans S cap mode step j (colors j) (hMode j hBank hUnaffected)
        0 e (by simp only [Nat.zero_add]; exact le_rfl) u η 1 (hInput j hBank hUnaffected) q d hBad
    have hFail : ¬ ∀ j ∈ bank \ real, passes j (colors j) = true := fun h => hReject (h j hBank)
    rw [if_neg hFail,mul_zero]
    simp only [hZero,bornWeight,Pi.zero_apply,norm_zero,zero_pow (show (2 : ℕ) ≠ 0 by decide),Finset.sum_const_zero,le_refl]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceEntry


set_option autoImplicit false
set_option maxHeartbeats 10500000
set_option maxRecDepth 12700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate11_SourceReference (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate11_GraphReference (n r m : ℕ) := Qubits (r*r-m) × cvqcPrivate11_SourceReference n r

/-- The same original low-minority source core, in the regular majority
sector, supplies the literal original padded MBQC prefix. Each fixed
minority tape gives paired native Kraus operators on that exact graph
and source reference, with all complete original raw paths retained. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_originalGraphPrefix
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hMajority : nativeSourceMajority r marks (X.orientation marks) = false)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (t : ℕ) (ht : tagMinority marks (X.orientation marks) ≤ t)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (tape mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    let m := mbqcPlanVertices plans
    let Ref := cvqcPrivate11_SourceReference n r
    let R := cvqcPrivate11_GraphReference n r m
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis n r
    let F := mbqcOriginalSourcePrefixBasis plans hSize Ref
    let C := mbqcOriginalRosterInputEquiv plans R
    let addr := nativeSourceGraphPrefixAddresses hSize
    let s := X.orientation marks
    let labels (v : RSPTagVertex r) (j : Fin 9) := X.graphLabels marks a v j
    let tags := orientationProduct (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (labels p.1 p.2.succ))
    let ρ := X.input ⊗ₖ tags
    let majority := nativeSourceMajorityComputation r marks s (fun v => labels v 0)
    let U := nativeSourceMinoritySites r marks s
    let hU : U.card ≤ t := (nativeSourceMinoritySites_card r marks s).trans_le ht
    let qOf (q : Fin t → Fin 4) := (minorityOrientationTape U hU q).1
    let Q (q : Fin t → Fin 4) := orientationPauliProduct fun v => if h : v ∈ U then qOf q ⟨v,h⟩ else 0
    let factor := (Real.sqrt ((2 : ℝ)^U.card / (2 : ℝ)^t) : ℂ)
    let sign (q : Fin t → Fin 4) := ∏ i : U, orientationPauliSign (qOf q i)
    let cipher (op : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1)))
        (Qubits (nativeSourceWidth n i.val)) ℂ) (q : Fin t → Fin 4) :=
      fun p => (factor • (((nativeSourceOrientationPathOperator X.calls D I op X.copied trailing p).submatrix id E) *
        (Q q ⊗ₖ (1 : Matrix Ref Ref ℂ)))).submatrix id F
    let keys := rspMBQCKeyList (X.log.withCheckedTags r marks a) m tape
    let B := HNTest.RSPMBQCSharedReplay.mbqcOriginalRosterReplay plans keys mask V x tr
    let ψ (w : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (labels (addr (.inl i)) 0).1 (labels (addr (.inl i)) 0).2).unpadded (w i)
    let reference := orientationProduct (fun i : Fin (r*r-m) => majority (addr (.inr i))) ⊗ₖ ρ
    let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ reference).submatrix C C
    let pad := mbqcOriginalRosterPadBank (mbqcOriginalRosterReplayKeys plans 0 B) (1 : Matrix R R ℂ)
    X.signedCoreDensity marks a right trailing =
      ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) • ∑ q : Fin t → Fin 4, sign q •
        nativeSourceCrossLinear (cipher X.defect q) (cipher right q) (pad * clear * padᴴ) := by
  intro m Ref R D E F C addr s labels tags ρ majority U hU qOf Q factor sign cipher keys B ψ reference clear pad
  let K := fun p => (nativeSourceOrientationPathOperator X.calls D I X.defect X.copied trailing p).submatrix id E
  let L := fun p => (nativeSourceOrientationPathOperator X.calls D I right X.copied trailing p).submatrix id E
  let comp := orientationProduct (fun v => orientedSourceTagState (s v) (labels v 0))
  have hRaw : X.signedCoreDensity marks a right trailing = nativeSourceCrossLinear K L (comp ⊗ₖ ρ) :=
    X.signedCoreDensity_graphComputation marks a right trailing
  have hMinority := nativeSourceCrossLinear_majorityTape_normalized marks s (fun v => labels v 0) K L ρ t ht
  let KQ (q : Fin t → Fin 4) := fun p => factor • (K p * (Q q ⊗ₖ (1 : Matrix Ref Ref ℂ)))
  let LQ (q : Fin t → Fin 4) := fun p => factor • (L p * (Q q ⊗ₖ (1 : Matrix Ref Ref ℂ)))
  change nativeSourceCrossLinear K L (comp ⊗ₖ ρ) =
    ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) • ∑ q : Fin t → Fin 4, sign q •
      nativeSourceCrossLinear (KQ q) (LQ q) (orientationProduct majority ⊗ₖ ρ) at hMinority
  have hPad : (orientationProduct majority ⊗ₖ ρ).submatrix F F = pad * clear * padᴴ :=
    X.graphOriginalMajority_prefix marks a hMajority plans hSize ρ tape mask V x tr
  have hEach (q : Fin t → Fin 4) :
      nativeSourceCrossLinear (KQ q) (LQ q) (orientationProduct majority ⊗ₖ ρ) =
        nativeSourceCrossLinear (cipher X.defect q) (cipher right q) (pad * clear * padᴴ) := by
    exact (nativeSourceCrossLinear_reindex F (KQ q) (LQ q) (orientationProduct majority ⊗ₖ ρ)).trans
      (congrArg (nativeSourceCrossLinear (cipher X.defect q) (cipher right q)) hPad)
  rw [hRaw,hMinority]
  simp only [hEach]

end

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapHistory


set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 11700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate12_W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private abbrev cvqcPrivate12_TrapFactor (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) (color : Bool) (c : ℂ) :=
  fun p : MBQCOriginalRosterCopyWords plans k i => mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns
    (mbqcOriginalCopyProgress plans k i) color c (p,())

private def cvqcPrivate12_IsTrapProduct {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    (w : MBQCOriginalRosterCoherentSide n plans S k) (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ)
    (η : S → ℂ) (target : Fin plans.length) (color : Bool) (c : ℂ) : Prop :=
  w.clear = mbqcOriginalRosterClearProduct u η ∧ w.charge target = 0 ∧ u target = cvqcPrivate12_TrapFactor plans k target color c

private def cvqcPrivate12_PreservesTrap {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s)
    (next : MBQCOriginalRosterCoherentSide n plans S k → cvqcPrivate12_W D × cvqcPrivate12_W D → cvqcPrivate12_W D → Bool →
      MBQCOriginalRosterCoherentSide n plans S (k+1))
    (target : Fin plans.length) (color : Bool) : Prop :=
  ∀ (w : MBQCOriginalRosterCoherentSide n plans S k)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ) (α : ℂ),
    cvqcPrivate12_IsTrapProduct w u η target color α →
    ∀ (q : cvqcPrivate12_W D × cvqcPrivate12_W D) (d : cvqcPrivate12_W D) (b : Bool), d ∈ D.accept →
    ∃ (v : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ) (β : ℂ),
      cvqcPrivate12_IsTrapProduct (next w q d b) v η target color β ∧
      ((α = 0 ∨ mbqcOriginalRosterTrapFaultAt plans target color k q) → β = 0)

private theorem cvqcPrivate12_mbqcOriginalRosterCuts_preservesCoherentTrap {n k : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : Qubits (step k).outW.length) (target : Fin plans.length) (color : Bool)
    (hMode : mode target = (MBQCCopyChoice.trap color).mode)
    (a : (mbqcOriginalRosterCuts plans S cap mode step k).Angle) :
    cvqcPrivate12_PreservesTrap (mbqcOriginalRosterCuts plans S cap mode step k)
      ((mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step raw).nextSide a) target color := by
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let E := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hD : D = E := by unfold D E; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let actual : E.CoherentLaw raw := ⟨mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw,
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) raw⟩
  have hActual (a : E.Angle) : cvqcPrivate12_PreservesTrap E (actual.nextSide a) target color := by
    intro w u η α h q d b hAccept
    obtain ⟨v,β,hClear,hCharge,hTrap,hZero⟩ := mbqcOriginalRosterCutAt_coherentTrapProduct (S := S)
      plans hk cap mode (step k) raw a w u η target color α hMode h.1 h.2.1 h.2.2 q d b hAccept
    exact ⟨v,β,⟨hClear,hCharge,hTrap⟩,hZero⟩
  have hTransport (X : MBQCOriginalRosterCut plans S k (step k)) (h : X = E) (a : X.Angle) :
      cvqcPrivate12_PreservesTrap X ((h.symm ▸ actual : X.CoherentLaw raw).nextSide a) target color := by
    subst X
    exact hActual a
  exact hTransport D hD a

private theorem cvqcPrivate12_coherentPath_preservesTrap {n : ℕ} {S : Type*} [Fintype S]
    {plans : List MBQCCopyPlan} {step : ℕ → RoundStep n}
    (D : ∀ j, MBQCOriginalRosterCut plans S j (step j))
    (target : Fin plans.length) (color : Bool) (η : S → ℂ) (k h : ℕ)
    (advance : ∀ j, MBQCOriginalRosterCoherentSide n plans S j → cvqcPrivate12_W (D j) × cvqcPrivate12_W (D j) → cvqcPrivate12_W (D j) → Bool →
      MBQCOriginalRosterCoherentSide n plans S (j+1))
    (hStep : ∀ j, k ≤ j → j < k+h → cvqcPrivate12_PreservesTrap (D j) (advance j) target color)
    (q : FutureUseMasks (fun j => (D j).width) k h)
    (d : NativeFramedOutcomes (fun j => (D j).width) (fun j => (D j).accept) k h)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k h)
    (w : MBQCOriginalRosterCoherentSide n plans S k)
    (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (α : ℂ)
    (hStart : cvqcPrivate12_IsTrapProduct w u η target color α) :
    let out := nativeOriginalCoherentSidePath (fun j => (D j).width) (fun j => (D j).accept)
      advance k h q d b w
    ∃ (v : ∀ i, MBQCOriginalRosterCopyWords plans (physicalReadPathEnd k h) i → ℂ) (β : ℂ),
      cvqcPrivate12_IsTrapProduct out v η target color β ∧
      ((α = 0 ∨ mbqcOriginalRosterTrapFaultTape plans target color (fun j => (D j).width) k h q) → β = 0) := by
  induction h generalizing k α with
  | zero =>
    exact ⟨u,α,hStart,fun h => h.elim id False.elim⟩
  | succ h ih =>
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,ds⟩ := d
    obtain ⟨b,bs⟩ := b
    have hk : k < k+(h+1) := by omega
    obtain ⟨v,β,hV,hβ⟩ := hStep k le_rfl hk w u η α hStart q d.val b d.property
    obtain ⟨next,γ,hRest,hγ⟩ := ih (k+1) (fun j hj hJ => hStep j (by omega) (by omega))
      qs ds bs (advance k w q d.val b) v β hV
    refine ⟨next,γ,hRest,?_⟩
    rintro (hInitial | hFault)
    · exact hγ (Or.inl (hβ (Or.inl hInitial)))
    · change mbqcOriginalRosterTrapFaultAt plans target color k q ∨ _ at hFault
      exact hFault.elim (fun hHere => hγ (Or.inl (hβ (Or.inr hHere)))) (fun hLater => hγ (Or.inr hLater))

/-- Every complete original charged graph refinement vanishes on a
tested flip in a designated zero-charge trap. Only that copy's input is
required to be the prescribed trap, and all other copies can be charged. -/
theorem mbqcOriginalRosterCoherentSidePath_trap_zero {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (target : Fin plans.length) (color : Bool) (hMode : mode target = (MBQCCopyChoice.trap color).mode)
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (w : MBQCOriginalRosterCoherentSide n plans S k)
    (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (η : S → ℂ) (α : ℂ)
    (hClear : w.clear = mbqcOriginalRosterClearProduct u η) (hCharge : w.charge target = 0)
    (hStart : u target = fun p => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
      (mbqcOriginalCopyProgress plans k target) color α (p,())) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    ∀ (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h)
      (b : MBQCOriginalCopyChoices (fun _ => Bool) k h),
      mbqcOriginalRosterTrapFaultTape plans target color m k h q →
        (nativeOriginalCoherentSidePath m accept advance k h q d b w).clear = 0 := by
  intro D m accept advance q d b hFault
  have hStep (j : ℕ) (_ : k ≤ j) (hj : j < k+h) : cvqcPrivate12_PreservesTrap (D j) (advance j) target color := by
    have ht : j < mbqcPlanEdgeRounds plans := hj.trans_le hTime
    have hNext : advance j =
        (mbqcOriginalRosterCuts_coherentLaw (S := S) plans ht cap mode step (raw j)).nextSide (angle j) := by
      funext w q d b
      simp only [advance,mbqcOriginalRosterCoherentAdvance,dif_pos ht]
    rw [hNext]
    exact cvqcPrivate12_mbqcOriginalRosterCuts_preservesCoherentTrap (S := S) plans ht cap mode step (raw j) target color hMode (angle j)
  obtain ⟨v,β,hV,hβ⟩ := cvqcPrivate12_coherentPath_preservesTrap D target color η k h advance hStep
    q d b w u α ⟨hClear,hCharge,hStart⟩
  have hZero : β = 0 := hβ (Or.inr hFault)
  rw [hV.1]
  funext p
  have hFactor : v target (p.1 target) = 0 := by
    rw [hV.2.2,hZero]
    simp only [cvqcPrivate12_TrapFactor,mbqcOriginalTrapLiveProduct,zero_mul]
  unfold mbqcOriginalRosterClearProduct
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ target,hFactor,zero_mul,zero_mul]
  rfl

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalEdgeGeometry


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate13_CopyWord (p : MBQCCopyPlan) (r : ℕ) :=
  MBQCOriginalLiveVertex p.shape.rows p.shape.columns ((brickworkEdges p.shape.rows p.shape.columns).take r) → Bool

private abbrev cvqcPrivate13_Word (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) :=
  cvqcPrivate13_CopyWord plans[i] (mbqcOriginalCopyProgress plans k i)

universe u

private theorem cvqcPrivate13_geometryCast_square {A B C D : Type u}
    (h₁ : A = B) (h₂ : B = D) (h₃ : A = C) (h₄ : C = D) (a : A) :
    Equiv.cast h₂ (Equiv.cast h₁ a) = Equiv.cast h₄ (Equiv.cast h₃ a) := by
  subst B C D
  rfl

private theorem cvqcPrivate13_rosterFocus_atCopy {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (i : Fin p.length) (j : Fin q.length) (hj : mbqcOriginalRosterGeometryCopies h i = j)
    (x : MBQCOriginalRosterBasis p S k) :
    let a := (mbqcOriginalRosterGeometryWord h k i).trans (Equiv.cast (congrArg (cvqcPrivate13_Word q k) hj))
    let b := (mbqcOriginalRosterGeometryRest h S k i).trans (Equiv.cast (congrArg (MBQCOriginalRosterRest q S k) hj))
    mbqcOriginalRosterFocus q S k j (mbqcOriginalRosterGeometryBasis h S k x) =
      (a.prodCongr b) (mbqcOriginalRosterFocus p S k i x) := by
  subst j
  intro a b
  exact mbqcOriginalRosterFocus_geometry h i x

/-- The actual preceding graph edge chart has the same active word and
the same carried coordinates across private assignments on a common
public graph geometry. -/
theorem mbqcOriginalRosterEdgeBefore_geometry {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (x : MBQCOriginalRosterBasis p S k) :
    let i := mbqcOriginalEdgeCopy p hp
    let j := mbqcOriginalEdgeCopy q hq
    let ij := mbqcOriginalRosterGeometry_edgeCopy h hp hq
    let a := (mbqcOriginalRosterGeometryWord h k i).trans (Equiv.cast (congrArg (cvqcPrivate13_Word q k) ij))
    let b := (mbqcOriginalRosterGeometryRest h S k i).trans (Equiv.cast (congrArg (MBQCOriginalRosterRest q S k) ij))
    let w₁ := Equiv.cast (congrArg (cvqcPrivate13_CopyWord p[i]) (mbqcOriginalCopyProgress_current p hp).1)
    let w₂ := Equiv.cast (congrArg (cvqcPrivate13_CopyWord q[j]) (mbqcOriginalCopyProgress_current q hq).1)
    let active := (w₁.symm.trans a).trans w₂
    mbqcOriginalRosterEdgeBefore q S hq (mbqcOriginalRosterGeometryBasis h S k x) =
      (active.prodCongr b) (mbqcOriginalRosterEdgeBefore p S hp x) := by
  intro i j ij a b w₁ w₂ active
  change (w₂.prodCongr (Equiv.refl _)) (mbqcOriginalRosterFocus q S k j (mbqcOriginalRosterGeometryBasis h S k x)) =
    (active.prodCongr b) ((w₁.prodCongr (Equiv.refl _)) (mbqcOriginalRosterFocus p S k i x))
  rw [cvqcPrivate13_rosterFocus_atCopy h i j ij x]
  let z := mbqcOriginalRosterFocus p S k i x
  apply Prod.ext
  · change w₂ (a z.1) = w₂ (a (w₁.symm (w₁ z.1)))
    rw [Equiv.symm_apply_apply]
  · rfl

/-- Restore idle copy words from the successor frame to the preceding
frame, without changing any word or its carried spectator. -/
def mbqcOriginalRosterIdleCast (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) (i : Fin plans.length)
    (away : ∀ j : {a : Fin plans.length // a ≠ i}, mbqcOriginalCopyProgress plans (k+1) j.val =
      mbqcOriginalCopyProgress plans k j.val) : MBQCOriginalRosterRest plans S (k+1) i ≃ MBQCOriginalRosterRest plans S k i :=
  (Equiv.piCongrRight (fun j : {a : Fin plans.length // a ≠ i} =>
    Equiv.cast (congrArg (cvqcPrivate13_CopyWord plans[j.val]) (away j)))).prodCongr (Equiv.refl S)

/-- The inactive original graph words are transported in the same way
whether the cut is first reindexed or the local clock is first restored. -/
theorem mbqcOriginalRosterGeometryRest_idle {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length)
    (hp : ∀ j : {a : Fin p.length // a ≠ i}, mbqcOriginalCopyProgress p (k+1) j.val = mbqcOriginalCopyProgress p k j.val)
    (hq : ∀ j : {a : Fin q.length // a ≠ mbqcOriginalRosterGeometryCopies h i},
      mbqcOriginalCopyProgress q (k+1) j.val = mbqcOriginalCopyProgress q k j.val)
    (x : MBQCOriginalRosterRest p S (k+1) i) :
    let E := mbqcOriginalRosterGeometryCopies h
    mbqcOriginalRosterIdleCast q S k (E i) hq (mbqcOriginalRosterGeometryRest h S (k+1) i x) =
      mbqcOriginalRosterGeometryRest h S k i (mbqcOriginalRosterIdleCast p S k i hp x) := by
  intro E
  let F := E.subtypeEquiv (p := fun j => j ≠ i) (q := fun j => j ≠ E i) fun _ => E.injective.ne_iff.symm
  let G (k : ℕ) := F.piCongr (W := fun y => cvqcPrivate13_Word p k y.val) (Z := fun z => cvqcPrivate13_Word q k z.val)
    (fun j => mbqcOriginalRosterGeometryWord h k j.val)
  let P (j : {a : Fin p.length // a ≠ i}) := Equiv.cast (congrArg (cvqcPrivate13_CopyWord p[j.val]) (hp j))
  let Q (j : {a : Fin q.length // a ≠ E i}) := Equiv.cast (congrArg (cvqcPrivate13_CopyWord q[j.val]) (hq j))
  apply Prod.ext
  · funext j
    obtain ⟨a,rfl⟩ := F.surjective j
    let v (j : {a : Fin p.length // a ≠ i}) := P j (x.1 j)
    change Q (F a) (G (k+1) x.1 (F a)) = G k v (F a)
    have hBefore := F.piCongr_apply_apply (W := fun y => cvqcPrivate13_Word p k y.val) (Z := fun z => cvqcPrivate13_Word q k z.val)
      (fun j => mbqcOriginalRosterGeometryWord h k j.val) v a
    have hAfter := F.piCongr_apply_apply (W := fun y => cvqcPrivate13_Word p (k+1) y.val) (Z := fun z => cvqcPrivate13_Word q (k+1) z.val)
      (fun j => mbqcOriginalRosterGeometryWord h (k+1) j.val) x.1 a
    change G k v (F a) = mbqcOriginalRosterGeometryWord h k a.val (P a (x.1 a)) at hBefore
    change G (k+1) x.1 (F a) = mbqcOriginalRosterGeometryWord h (k+1) a.val (x.1 a) at hAfter
    rw [hBefore,hAfter]
    exact cvqcPrivate13_geometryCast_square _ _ _ _ (x.1 a)
  · rfl

private theorem cvqcPrivate13_geometryRest_idle_atCopy {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (i : Fin p.length) (j : Fin q.length) (ij : mbqcOriginalRosterGeometryCopies h i = j)
    (hp : ∀ z : {a : Fin p.length // a ≠ i}, mbqcOriginalCopyProgress p (k+1) z.val =
      mbqcOriginalCopyProgress p k z.val)
    (hq : ∀ z : {a : Fin q.length // a ≠ j}, mbqcOriginalCopyProgress q (k+1) z.val =
      mbqcOriginalCopyProgress q k z.val)
    (x : MBQCOriginalRosterRest p S (k+1) i) :
    let b (l : ℕ) := (mbqcOriginalRosterGeometryRest h S l i).trans (Equiv.cast (congrArg (MBQCOriginalRosterRest q S l) ij))
    mbqcOriginalRosterIdleCast q S k j hq (b (k+1) x) = b k (mbqcOriginalRosterIdleCast p S k i hp x) := by
  subst j
  exact mbqcOriginalRosterGeometryRest_idle h i hp hq x

/-- The same public geometry reindexes the original succeeding edge
chart, keeping the preceding inactive copy words unchanged. -/
theorem mbqcOriginalRosterEdgeAfter_geometry {p q : List MBQCCopyPlan} {S : Type*} {k : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) (x : MBQCOriginalRosterBasis p S (k+1)) :
    let i := mbqcOriginalEdgeCopy p hp
    let j := mbqcOriginalEdgeCopy q hq
    let ij := mbqcOriginalRosterGeometry_edgeCopy h hp hq
    let a := (mbqcOriginalRosterGeometryWord h (k+1) i).trans (Equiv.cast (congrArg (cvqcPrivate13_Word q (k+1)) ij))
    let b := (mbqcOriginalRosterGeometryRest h S k i).trans (Equiv.cast (congrArg (MBQCOriginalRosterRest q S k) ij))
    let w₁ := Equiv.cast (congrArg (cvqcPrivate13_CopyWord p[i]) (mbqcOriginalCopyProgress_current p hp).2)
    let w₂ := Equiv.cast (congrArg (cvqcPrivate13_CopyWord q[j]) (mbqcOriginalCopyProgress_current q hq).2)
    let active := (w₁.symm.trans a).trans w₂
    mbqcOriginalRosterEdgeAfter q S hq (mbqcOriginalRosterGeometryBasis h S (k+1) x) =
      (active.prodCongr b) (mbqcOriginalRosterEdgeAfter p S hp x) := by
  intro i j ij a b w₁ w₂ active
  let pAway (z : {a : Fin p.length // a ≠ i}) := mbqcOriginalCopyProgress_away p hp z.val z.property
  let qAway (z : {a : Fin q.length // a ≠ j}) := mbqcOriginalCopyProgress_away q hq z.val z.property
  let pIdle := mbqcOriginalRosterIdleCast p S k i pAway
  let qIdle := mbqcOriginalRosterIdleCast q S k j qAway
  let bNext := (mbqcOriginalRosterGeometryRest h S (k+1) i).trans
    (Equiv.cast (congrArg (MBQCOriginalRosterRest q S (k+1)) ij))
  change (w₂.prodCongr qIdle) (mbqcOriginalRosterFocus q S (k+1) j (mbqcOriginalRosterGeometryBasis h S (k+1) x)) =
    (active.prodCongr b) ((w₁.prodCongr pIdle) (mbqcOriginalRosterFocus p S (k+1) i x))
  rw [cvqcPrivate13_rosterFocus_atCopy h i j ij x]
  let z := mbqcOriginalRosterFocus p S (k+1) i x
  apply Prod.ext
  · change w₂ (a z.1) = w₂ (a (w₁.symm (w₁ z.1)))
    rw [Equiv.symm_apply_apply]
  · change qIdle (bNext z.2) = b (pIdle z.2)
    exact cvqcPrivate13_geometryRest_idle_atCopy h i j ij pAway qAway z.2

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTrapBound


set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate14_W := NativeMeasuredWord
private abbrev cvqcPrivate14_I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev cvqcPrivate14_Site (plans : List MBQCCopyPlan) (i : cvqcPrivate14_I plans) :=
  Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)

/-- The original unaffected graph-fault support of a bank is read
only from its common public measured Pauli tape. -/
def mbqcOriginalRosterDetectableSupport (plans : List MBQCCopyPlan) (bank changed : Finset (cvqcPrivate14_I plans))
    (q : ∀ j, cvqcPrivate14_W (mbqcOriginalRosterGraphWidth plans j) × cvqcPrivate14_W (mbqcOriginalRosterGraphWidth plans j)) : Finset (cvqcPrivate14_I plans) :=
  bank.filter (fun i => i ∉ changed ∧ ∃ v : cvqcPrivate14_Site plans i, mbqcOriginalRosterSiteFlip plans q i v = true)

private def cvqcPrivate14_originalRosterPublicLabelLift {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : cvqcPrivate14_I plans → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (q : ∀ j, cvqcPrivate14_W (mbqcOriginalRosterGraphWidth plans j) × cvqcPrivate14_W (mbqcOriginalRosterGraphWidth plans j)) :
    ∀ j, cvqcPrivate14_W (mbqcOriginalRosterCuts plans S cap mode step j).width × cvqcPrivate14_W (mbqcOriginalRosterCuts plans S cap mode step j).width :=
  fun j =>
    let U := Equiv.cast (congrArg cvqcPrivate14_W (mbqcOriginalRosterCuts_public_width plans S cap mode step j))
    (U.symm (q j).1,U.symm (q j).2)

private theorem cvqcPrivate14_originalRosterPublicLabelLift_flip {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : cvqcPrivate14_I plans → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (q : ∀ j, cvqcPrivate14_W (mbqcOriginalRosterGraphWidth plans j) × cvqcPrivate14_W (mbqcOriginalRosterGraphWidth plans j)) :
    let L := cvqcPrivate14_originalRosterPublicLabelLift (S := S) plans cap mode step q
    mbqcOriginalRosterSiteFlip plans (fun j =>
      (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (L k).1) j,0)) = mbqcOriginalRosterSiteFlip plans q := by
  intro L
  have hX (j : ℕ) : mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (L k).1) j = (q j).1 := by
    exact (Equiv.cast (congrArg cvqcPrivate14_W (mbqcOriginalRosterCuts_public_width plans S cap mode step j))).apply_symm_apply _
  funext i v
  let clock := mbqcOriginalRosterSiteClock plans i v
  let atBit := (finCongr (mbqcOriginalRosterSiteClock_width plans i v)).symm 0
  change decide (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (L k).1) clock atBit = 1) =
    decide ((q clock).1 atBit = 1)
  rw [hX clock]

/-- The complete original native decoded graph has the paper's
three-quarter support bound under the original real-subset and trap
color average. The bound applies to each fixed actual public Pauli
tape and keeps all other original copy factors in the joint state. -/
theorem mbqcOriginalRosterFramedClearPath_bank_le {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (bank changed : Finset (cvqcPrivate14_I plans)) (size : ℕ) (hBank : bank.card = 2*size)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (mode : Finset (cvqcPrivate14_I plans) → (cvqcPrivate14_I plans → Bool) → cvqcPrivate14_I plans → ℕ → ℕ → MBQCHorizontalMode)
    (u : Finset (cvqcPrivate14_I plans) → (cvqcPrivate14_I plans → Bool) → ∀ i, MBQCOriginalRosterCopyWords plans 0 i → ℂ) (η : S → ℂ)
    (hNorm : ∀ real colors, bornWeight (mbqcOriginalRosterClearProduct (u real colors) η) ≤ 1)
    (hMode : ∀ real colors i, i ∈ bank \ real → i ∉ changed → mode real colors i = (MBQCCopyChoice.trap (colors i)).mode)
    (hInput : ∀ real colors i, i ∈ bank \ real → i ∉ changed → u real colors i =
      (fun w => mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns
        (mbqcOriginalCopyProgress plans 0 i) (colors i) 1 (w,())))
    (q : ∀ j, cvqcPrivate14_W (mbqcOriginalRosterGraphWidth plans j) × cvqcPrivate14_W (mbqcOriginalRosterGraphWidth plans j)) :
    let e := mbqcPlanEdgeRounds plans
    let support := mbqcOriginalRosterDetectableSupport plans bank changed q
    let mass (real : Finset (cvqcPrivate14_I plans)) (colors : cvqcPrivate14_I plans → Bool) :=
      let C := mbqcOriginalRosterCuts plans S cap (mode real colors) step
      let m j := (C j).width
      let accept j := (C j).accept
      let q₀ := MBQCOriginalCopyChoices.padTape (cvqcPrivate14_originalRosterPublicLabelLift (S := S) plans cap (mode real colors) step q) 0 e
      ∑ d : NativeFramedOutcomes m accept 0 e, bornWeight
        (nativeFramedClearPath accept (fun j => (C j).clear) 0 e q₀ d (mbqcOriginalRosterClearProduct (u real colors) η))
    (∑ real ∈ bank.powersetCard size, (((2 : ℝ)^Fintype.card (cvqcPrivate14_I plans))⁻¹ * ∑ colors : cvqcPrivate14_I plans → Bool, mass real colors)) /
      (bank.powersetCard size).card ≤ (3 / 4 : ℝ)^support.card := by
  intro e support mass
  let flip := mbqcOriginalRosterSiteFlip plans q
  let passes := nativePreparationPauliPass changed (fun j => plans[j].shape.rows) (fun j => plans[j].shape.columns) flip
  have hMass (real : Finset (cvqcPrivate14_I plans)) (colors : cvqcPrivate14_I plans → Bool) :
      mass real colors ≤ if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0 := by
    have hBound := mbqcOriginalRosterFramedClearPath_trapMass_le plans cap (mode real colors) step bank real changed colors
      (u real colors) η (hMode real colors) (hInput real colors) (cvqcPrivate14_originalRosterPublicLabelLift (S := S) plans cap (mode real colors) step q)
    have hRaw := cvqcPrivate14_originalRosterPublicLabelLift_flip (S := S) plans cap (mode real colors) step q
    change mass real colors ≤ bornWeight (mbqcOriginalRosterClearProduct (u real colors) η) *
      (if ∀ i ∈ bank \ real, nativePreparationPauliPass changed (fun j => plans[j].shape.rows) (fun j => plans[j].shape.columns)
        (mbqcOriginalRosterSiteFlip plans (fun j => (mbqcOriginalRosterPublicReadWord plans cap (mode real colors) step
          (fun k => (cvqcPrivate14_originalRosterPublicLabelLift (S := S) plans cap (mode real colors) step q k).1) j,0))) i (colors i) = true
        then 1 else 0) at hBound
    rw [hRaw] at hBound
    refine hBound.trans ?_
    change bornWeight (mbqcOriginalRosterClearProduct (u real colors) η) *
      (if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0) ≤ _
    split <;> simp [hNorm real colors]
  have hCount (real : Finset (cvqcPrivate14_I plans)) :
      ((2 : ℝ)^Fintype.card (cvqcPrivate14_I plans))⁻¹ * (∑ colors : cvqcPrivate14_I plans → Bool, mass real colors) ≤
        trapColorsAllPass (bank \ real) passes := by
    unfold trapColorsAllPass
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro colors _
    by_cases h : ∀ i ∈ bank \ real, passes i (colors i) = true
    · simpa only [if_pos h] using hMass real colors
    · simpa only [if_neg h] using hMass real colors
  have hSupport : support ⊆ bank := by intro i hi; exact (Finset.mem_filter.mp hi).1
  have hDetect : ∀ i ∈ support, ∃ c, passes i c = false := by
    intro i hi
    obtain ⟨hClean,v,hBit⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨TrapCopy.brickColor v,?_⟩
    have hReject : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip i) (TrapCopy.brickColor v) := by
      intro h
      exact Bool.noConfusion (hBit.symm.trans (h v (Finset.mem_univ v) rfl))
    simp [passes,nativePreparationPauliPass,hClean,hReject]
  exact (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun real _ => hCount real)) (by positivity)).trans
    (cutAndChoose_trapColors_accept_le bank support size hBank hSupport passes hDetect)

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSeparatedHistory


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate15_W (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev cvqcPrivate15_Bits := MBQCOriginalCopyChoices (fun _ => Bool)
private abbrev cvqcPrivate15_Masks := FutureUseMasks
private abbrev cvqcPrivate15_Strict (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate15_W m j)) := NativeFramedOutcomes m accept

private abbrev cvqcPrivate15_Separated (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate15_W m j)) (k h : ℕ) :=
  cvqcPrivate15_Masks m k h × cvqcPrivate15_Bits k h × cvqcPrivate15_Bits k h × cvqcPrivate15_Strict m accept k h

private def cvqcPrivate15_separateStep {P B C D T U V Z : Type} :
    ((P × D × B × C) × T × U × V × Z) ≃ (P × T) × (B × U) × (C × V) × (D × Z) where
  toFun x := ((x.1.1,x.2.1),(x.1.2.2.1,x.2.2.1),(x.1.2.2.2,x.2.2.2.1),(x.1.2.1,x.2.2.2.2))
  invFun x := ((x.1.1,x.2.2.2.1,x.2.1.1,x.2.2.1.1),x.1.2,x.2.1.2,x.2.2.1.2,x.2.2.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Split each chronological original refinement history into its
shared measured Pauli tape, independent Fourier choices and one shared
strict decoded tape. The clocks and their actual variable widths stay fixed. -/
def mbqcOriginalCoherentHistorySeparate (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate15_W m j)) :
    (k h : ℕ) → NativeCoherentHistory m accept Bool Bool k h ≃ cvqcPrivate15_Separated m accept k h
  | _,0 => by
    change Unit ≃ Unit × Unit × Unit × Unit
    let _ : Unique (Unit × Unit × Unit × Unit) := uniqueOfSubsingleton ((),(),(),())
    exact Equiv.ofUnique _ _
  | k,h+1 => ((Equiv.refl _).prodCongr (mbqcOriginalCoherentHistorySeparate m accept (k+1) h)).trans cvqcPrivate15_separateStep

private theorem cvqcPrivate15_end_separated {X Y : ℕ → Type*} (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate15_W m j))
    (left : ∀ j, X j → cvqcPrivate15_W m j × cvqcPrivate15_W m j → cvqcPrivate15_W m j → Bool → X (j+1))
    (right : ∀ j, Y j → cvqcPrivate15_W m j × cvqcPrivate15_W m j → cvqcPrivate15_W m j → Bool → Y (j+1))
    (k h : ℕ) (t : NativeCoherentHistory m accept Bool Bool k h) (u : X k) (v : Y k) :
    let p := mbqcOriginalCoherentHistorySeparate m accept k h t
    nativeCoherentHistory_end m accept left right k h t u v =
      (nativeOriginalCoherentSidePath m accept left k h p.1 p.2.2.2 p.2.1 u,
       nativeOriginalCoherentSidePath m accept right k h p.1 p.2.2.2 p.2.2.1 v) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨⟨q,d,b,c⟩,tail⟩ := t
    exact ih (k+1) tail (left k u q d.val b) (right k v q d.val c)

/-- The complete original graph has two independent Fourier sums and a
shared strict decoded record conditional on the same physical Pauli tape.
This separates the private record sum for the selected terminal endpoint. -/
theorem mbqcOriginalCoherentFramedSuffix_separated {n : ℕ} {X Y : ℕ → Type*}
    (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate15_W m j))
    (left : ∀ j, X j → cvqcPrivate15_W m j × cvqcPrivate15_W m j → cvqcPrivate15_W m j → Bool → X (j+1))
    (right : ∀ j, Y j → cvqcPrivate15_W m j × cvqcPrivate15_W m j → cvqcPrivate15_W m j → Bool → Y (j+1))
    (finish : ∀ j, X j → Y j → Matrix (Qubits n) (Qubits n) ℂ)
    (k h : ℕ) (u : X k) (v : Y k) :
    nativeCoherentFramedSuffix m accept left right finish k h u v =
      ∑ q : cvqcPrivate15_Masks m k h, ∑ b : cvqcPrivate15_Bits k h, ∑ c : cvqcPrivate15_Bits k h, ∑ d : cvqcPrivate15_Strict m accept k h,
        finish (physicalReadPathEnd k h) (nativeOriginalCoherentSidePath m accept left k h q d b u)
          (nativeOriginalCoherentSidePath m accept right k h q d c v) := by
  let value (p : cvqcPrivate15_Separated m accept k h) :=
    finish (physicalReadPathEnd k h) (nativeOriginalCoherentSidePath m accept left k h p.1 p.2.2.2 p.2.1 u)
      (nativeOriginalCoherentSidePath m accept right k h p.1 p.2.2.2 p.2.2.1 v)
  rw [nativeCoherentFramedSuffix_complete_histories]
  calc
    _ = ∑ t : NativeCoherentHistory m accept Bool Bool k h, value (mbqcOriginalCoherentHistorySeparate m accept k h t) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      unfold value
      rw [cvqcPrivate15_end_separated m accept left right k h t u v]
    _ = ∑ p : cvqcPrivate15_Separated m accept k h, value p := (mbqcOriginalCoherentHistorySeparate m accept k h).sum_comp value
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      rw [Fintype.sum_prod_type]

end

end QSampVerif

end


