-- Prove2me | Definitions.hex_c0.hex_75.Def_CVQC_CCZ_14aa5aeb80
-- name    : CVQC_CCZ_14aa5aeb80
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:17:56.164205+00:00
-- url     : https://prove2.me/theorems/c07545ad-1615-5295-a7d8-6776ce276806
-- title:
--   CCZ Native Original Arbitrary Parent Outside
-- statement:
--   - **CCZ Native Original Arbitrary Parent Outside.** Retiring the two original Bell banks and the original use replies leaves the outer node wires on exactly the original full-bank chart.
--   - **CCZ Native Original Node Reverse.** The local round of the original decoder's Bell reply.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryParentOutside](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryParentOutside.lean), [Lem_QSampVerif_CCZNativeOriginalNodeReverse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeReverse.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryParentOutside.lean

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

import Definitions.hex_0a.hex_b5.Def_CVQC_CCZ_6e32091432
import Definitions.hex_5f.hex_b2.Def_CVQC_CCZ_ca21be55b9
import Definitions.hex_ce.hex_5d.Def_CVQC_CCZ_720d0c1df0
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_39.hex_d4.Def_CVQC_CCZ_cffb156991
import Definitions.hex_98.hex_d1.Def_CVQC_CCZ_8a0178ec54
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_7d.hex_45.Def_CVQC_CCZ_8e7c75bceb


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryParentOutside


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Retiring the two original Bell banks and the original use replies
leaves the outer node wires on exactly the original full-bank chart. -/
theorem originalNodeRetiredParentPlacement_outside
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeRetiredParentPlacement node member split tr x).1.2.2 =
      (P.fullNodeBankBasis node member x).2 := by
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let S := ambientPacketBasis (P.syndromePlace node member)
  let r := (S x).2
  let y := P.syndromeFiberBase node member r
  let F := P.originalNodeUseTerminalBasis node member split tr
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let terminal := P.originalNodeDecoderTerminalBasis node member x
  have hTerminal : terminal.1.2.2 = (J r).2 := rfl
  have hChart : (E x).1.2.2 =
      (P.originalNodeParentReferenceEquiv node member split tr (L terminal.1.2.2).2).2.2 := rfl
  have hRef := P.originalNodeParentReferenceEquiv_at node member split tr r
  dsimp only at hRef
  have hPassive := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
  dsimp only at hPassive
  have hS := congrArg Prod.snd (S.apply_symm_apply (0,r))
  change (S y).2 = r at hS
  calc
    (E x).1.2.2 = (P.originalNodeDecoderPassiveSpectators node member split tr (J r).2).2 :=
      hChart.trans ((congrArg (fun t => (P.originalNodeParentReferenceEquiv node member split tr (L t).2).2.2)
        hTerminal).trans (congrArg (fun t => t.2.2) hRef))
    _ = ((F y).1).2.2.2 := (congrArg Prod.snd hPassive).symm
    _ = (ambientPacketBasis (P.fullBankPlace node member) y).2 :=
      P.originalNodeUseTerminalBasis_outside node member split tr y
    _ = (P.fullNodeBankBasis node member x).2 := by
      funext w
      let a : {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)} :=
        ⟨w.val,fun h => w.property (P.syndromePlace_subset_fullNodeBank node member h)⟩
      have hy : (S y).2 a = y w.val := ambientPacketBasis_unused (P.syndromePlace node member) y a
      have hx : (S x).2 a = x w.val := ambientPacketBasis_unused (P.syndromePlace node member) x a
      exact (ambientPacketBasis_unused (P.fullBankPlace node member) y w).trans
        (hy.symm.trans ((congrFun hS a).trans hx))

/-- The active coordinate of the reinstalled parent is read at the
original three surviving packets. -/
theorem originalNodeRetiredParentPlacement_packetReports
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeRetiredParentPlacement node member split tr x).1.1 =
      fun r => P.decoderPacketReport x (node.retainedPacket member r) := by
  rw [P.originalNodeRetiredParentPlacement_active node member split tr x]
  funext r p
  rw [ambientPacketBasis_used,P.originalNodeDecoderActivePlace_at]
  rfl

private abbrev cvqcPrivate1_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate1_Parent := RegisterBasis v 3 × P.cvqcPrivate1_Passive node member
private abbrev cvqcPrivate1_Inactive (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate1_Live := RegisterBasis v 3 × AmbientPacketReference (P.fullBankPlace node member)
private abbrev cvqcPrivate1_Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate1_Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev cvqcPrivate1_Reports (v : ℕ) := cvqcPrivate1_Use v × cvqcPrivate1_Tail v × (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v

/-- Reinstall a separated original parent and its same outside state
on the physical wires. All current inactive and fixed report
coordinates belong to the indicated residue. -/
theorem originalNodeRetiredParentAmbient_factor {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : cvqcPrivate1_Reports v) (G : Matrix (Qubits n) (P.cvqcPrivate1_Parent node member) ℂ)
    (parent : RegisterBasis v 3 → ℂ) (inactive : P.cvqcPrivate1_Passive node member → ℂ)
    (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let B := P.fullNodeBankBasis node member
    let residue (x : Qubits ambient) := if (E x).2 = raw then inactive (E x).1.2 else 0
    let φ (a : P.cvqcPrivate1_Parent node member) := parent a.1 * (inactive a.2 * external (B.symm (0,a.2.2)))
    P.originalNodeRetiredParentAmbient node member split tr raw G *ᵥ
      (fun x => parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * (residue x * external x)) =
      G *ᵥ φ := by
  intro E B residue φ
  have hLift (x : Qubits ambient) :
      (if (E x).2 = raw then φ (E x).1 else 0) =
        parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * (residue x * external x) := by
    have hActive : (E x).1.1 = _ := P.originalNodeRetiredParentPlacement_packetReports node member split tr x
    have hExtent : (E x).1.2.2 = (B x).2 := P.originalNodeRetiredParentPlacement_outside node member split tr x
    have hExt : external (B.symm (0,(E x).1.2.2)) = external x := by
      rw [hExtent,P.originalNodeFullBankOutside_read node member external hAway x]
    unfold φ residue
    rw [hActive,hExt]
    by_cases h : (E x).2 = raw <;> simp only [h,if_true,if_false,zero_mul,mul_zero]
  have hColumn := P.originalNodeRetiredParentAmbient_mulVec node member split tr raw G φ
  exact (congrArg (P.originalNodeRetiredParentAmbient node member split tr raw G *ᵥ ·) (funext hLift).symm).trans hColumn

/-- The prepared inactive members and the complete original retired
reports are carried by this diagonal on the reinstated ambient
operator, leaving the next live parent and outside state coherent. -/
def originalNodeRetiredParentInactiveDiagonal
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate1_Reports v)
    (inactive : cvqcPrivate1_Inactive v → ℂ) : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  let E := P.originalNodeRetiredParentPlacement node member split tr
  Matrix.diagonal fun x => if (E x).2 = raw then inactive (E x).1.2.1 else 0

/-- The joint carried reference, installed on the exact ambient
parent, outside and fixed report basis. The original inactive
coordinates are absorbed by the corresponding diagonal operator. -/
def originalNodeRetiredParentLiftedReference
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate1_Reports v)
    (Ω : Matrix (P.cvqcPrivate1_Live node member) (P.cvqcPrivate1_Live node member) ℂ) : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let live (x : P.cvqcPrivate1_Parent node member) : P.cvqcPrivate1_Live node member := (x.1,x.2.2)
  let fixed : Matrix (cvqcPrivate1_Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
  ((Ω.submatrix live live) ⊗ₖ fixed).submatrix E E

theorem originalNodeRetiredParentLiftedReference_posSemidef
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate1_Reports v)
    (Ω : Matrix (P.cvqcPrivate1_Live node member) (P.cvqcPrivate1_Live node member) ℂ) (hΩ : Ω.PosSemidef) :
    (P.originalNodeRetiredParentLiftedReference node member split tr raw Ω).PosSemidef := by
  let fixed : Matrix (cvqcPrivate1_Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
  let ket (a : cvqcPrivate1_Reports v) : ℂ := if a = raw then 1 else 0
  have hFixed : fixed = amplitudeDensity ket := by
    ext a b
    by_cases ha : a = raw <;> by_cases hb : b = raw <;>
      simp [fixed,ket,ha,hb,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply]
  have hPos : fixed.PosSemidef := hFixed.symm ▸ Matrix.posSemidef_vecMulVec_self_star ket
  exact ((hΩ.submatrix _).kronecker hPos).submatrix _

private theorem cvqcPrivate1_nodeInactiveDiagonal_mulVec {A : Type*} [Fintype A] [DecidableEq A]
    (d φ : A → ℂ) (x : A) : (Matrix.diagonal d *ᵥ φ) x = d x * φ x := by
  simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- The output of an arbitrary local CCZ parent is in the same
physical form required by the next node cut, with the retired
coordinates contracted into the outer matrix. -/
theorem originalNodeRetiredParentAmbient_absorb {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate1_Reports v)
    (G : Matrix (Qubits n) (P.cvqcPrivate1_Parent node member) ℂ)
    (parent : RegisterBasis v 3 → ℂ) (inactive : cvqcPrivate1_Inactive v → ℂ)
    (external : QState ambient)
    (hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) external) :
    let B := P.fullNodeBankBasis node member
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    (M * D) *ᵥ (fun x => parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * external x) =
      G *ᵥ (fun a : P.cvqcPrivate1_Parent node member => parent a.1 * (inactive a.2.1 * external (B.symm (0,a.2.2)))) := by
  intro B M D
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let f (x : Qubits ambient) := parent (fun j => P.decoderPacketReport x (node.retainedPacket member j))
  let d (x : Qubits ambient) := if (E x).2 = raw then inactive (E x).1.2.1 else 0
  have hState : D *ᵥ (fun x => f x * external x) = fun x => f x * (d x * external x) := by
    funext x
    change (Matrix.diagonal d *ᵥ (fun x => f x * external x)) x = _
    rw [cvqcPrivate1_nodeInactiveDiagonal_mulVec,mul_left_comm]
  rw [← Matrix.mulVec_mulVec,hState]
  exact P.originalNodeRetiredParentAmbient_factor node member split tr raw G parent
    (fun r => inactive r.1) external hAway

/-- Contraction of the fixed retired reports and prepared inactive
members preserves the joint budget exactly. The new reference reads
the same live parent and original outside coordinates and carries
the fixed report word. -/
theorem originalNodeRetiredParentAmbient_absorb_reference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate1_Reports v)
    (G : Matrix (Qubits n) (P.cvqcPrivate1_Parent node member) ℂ) (inactive : cvqcPrivate1_Inactive v → ℂ)
    (Ω : Matrix (P.cvqcPrivate1_Live node member) (P.cvqcPrivate1_Live node member) ℂ) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    let live (x : P.cvqcPrivate1_Parent node member) : P.cvqcPrivate1_Live node member := (x.1,x.2.2)
    let Ω₀ : Matrix (P.cvqcPrivate1_Parent node member) _ ℂ := Ω.submatrix live live
    let Ω₁ : Matrix (P.cvqcPrivate1_Parent node member) _ ℂ :=
      Matrix.of fun a b => inactive a.2.1 * Ω₀ a b * star (inactive b.2.1)
    let fixed : Matrix (cvqcPrivate1_Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
    refMass ((Ω₀ ⊗ₖ fixed).submatrix E E) (M * D) = refMass Ω₁ G := by
  intro E M D live Ω₀ Ω₁ fixed
  have hDiag : D * (Ω₀ ⊗ₖ fixed).submatrix E E * Dᴴ = (Ω₁ ⊗ₖ fixed).submatrix E E := by
    let f (x : Qubits ambient) := if (E x).2 = raw then inactive (E x).1.2.1 else 0
    change Matrix.diagonal f * _ * (Matrix.diagonal f)ᴴ = _
    ext a b
    rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases ha : (E a).2 = raw <;> by_cases hb : (E b).2 = raw <;>
      simp [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Pi.star_apply,f,fixed,Ω₁,ha,hb,mul_assoc]
  calc
    _ = refMass (D * (Ω₀ ⊗ₖ fixed).submatrix E E * Dᴴ) M := by
      simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [hDiag]
      exact P.originalNodeRetiredParentAmbient_reference node member split tr raw G Ω₁

/-- The original normalized live-parent reference with its coherent
inactive and outside spectator factor is exactly the reference
carried into the next physical frontier. -/
theorem originalNodeRetiredParentAmbient_absorb_uniformReference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate1_Reports v)
    (G : Matrix (Qubits n) (P.cvqcPrivate1_Parent node member) ℂ) (inactive : cvqcPrivate1_Inactive v → ℂ)
    (Ω : Matrix (AmbientPacketReference (P.fullBankPlace node member))
      (AmbientPacketReference (P.fullBankPlace node member)) ℂ) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    let live (x : P.cvqcPrivate1_Parent node member) : P.cvqcPrivate1_Live node member := (x.1,x.2.2)
    let Ω₀ : Matrix (P.cvqcPrivate1_Parent node member) _ ℂ := (liveReference (RegisterBasis v 3) Ω).submatrix live live
    let fixed : Matrix (cvqcPrivate1_Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
    refMass ((Ω₀ ⊗ₖ fixed).submatrix E E) (M * D) =
      refMass (liveReference (RegisterBasis v 3) (amplitudeDensity inactive ⊗ₖ Ω)) G := by
  intro E M D live Ω₀ fixed
  let Ω₁ : Matrix (P.cvqcPrivate1_Parent node member) _ ℂ :=
    Matrix.of fun a b => inactive a.2.1 * Ω₀ a b * star (inactive b.2.1)
  have hTensor : Ω₁ = liveReference (RegisterBasis v 3) (amplitudeDensity inactive ⊗ₖ Ω) := by
    ext a b
    simp only [Ω₁,Ω₀,live,liveReference,Matrix.of_apply,Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply]
    ring
  exact (P.originalNodeRetiredParentAmbient_absorb_reference node member split tr raw G inactive
    (liveReference (RegisterBasis v 3) Ω)).trans (congrArg (fun X => refMass X G) hTensor)

/-- Install a clean or arbitrary retained parent and advance to the
next original chronological frontier. The existing past amplitude
and future supplies are carried with the same joint outside word. -/
theorem originalArbitraryFrontier_absorbParent {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,
      6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate1_Reports v)
    (G : Matrix (Qubits n) (P.cvqcPrivate1_Parent node member) ℂ) (inactive : cvqcPrivate1_Inactive v → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (parent : RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let B := P.fullNodeBankBasis node member
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let next := Function.update column (.inr node) parent
    let M := P.originalNodeRetiredParentAmbient node member split tr raw G
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw inactive
    P.TreeResidueSupported member (done ++ [node]) ρ ∧
    (M * D) *ᵥ P.originalArbitraryFrontier member gates reports hDigits hSlots next (done ++ [node]) future ρ external =
      G *ᵥ (fun a : P.cvqcPrivate1_Parent node member => parent a.1 * (inactive a.2.1 * out (B.symm (0,a.2.2)))) := by
  intro B out next M D
  have hAway : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out :=
    (P.originalArbitraryFrontier_cut member gates reports hDigits hSlots column hOrder ρ external hρ hExt).1
  obtain ⟨hRetained,hAdvance⟩ := P.originalArbitraryFrontier_advance member gates reports hDigits hSlots
    column parent hOrder ρ (fun _ => 1) external hρ (fun _ _ _ => rfl)
  have hρ' : (fun x => (1 : ℂ) * ρ x) = ρ := funext fun x => one_mul (ρ x)
  rw [hρ'] at hRetained hAdvance
  have hNext : P.originalArbitraryFrontier member gates reports hDigits hSlots next (done ++ [node]) future ρ external =
      fun x => parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * out x := by
    funext x
    exact (hAdvance x).trans (congrArg (parent (fun j => P.decoderPacketReport x (node.retainedPacket member j)) * ·)
      (one_mul (out x)))
  refine ⟨hRetained,(congrArg ((M * D) *ᵥ ·) hNext).trans ?_⟩
  exact P.originalNodeRetiredParentAmbient_absorb node member split tr raw G parent inactive out hAway

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReverse


set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open scoped Classical

private abbrev cvqcPrivate2_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate2_Clock := Fin (cvqcPrivate2_Rounds+1)

private def cvqcPrivate2_useSlot (i : Fin 14) (j : Fin 11) : cvqcPrivate2_Clock :=
  ⟨1+10*i.val+j.val,by have := i.isLt; have := j.isLt; change 1+10*i.val+j.val < 155; omega⟩

private def cvqcPrivate2_useBoundary (i : Fin 15) : cvqcPrivate2_Clock :=
  ⟨1+10*i.val,by have := i.isLt; change 1+10*i.val < 155; omega⟩

private def cvqcPrivate2_decoderSlot (j : Fin 12) : cvqcPrivate2_Clock :=
  ⟨143+j.val,by have := j.isLt; change 143+j.val < 155; omega⟩

/-- The local round of the original decoder's Bell reply. -/
def originalNodeDecoderRound (g : Fin 11) : Fin cvqcPrivate2_Rounds :=
  ⟨143+g.val,by have := g.isLt; change 143+g.val < 154; omega⟩

/-- Extract just the authenticated packets from the complete clipped
prover words at the original node's scheduled cuts. -/
def originalNodeClippedRecord (v : ℕ) (raw : Fin cvqcPrivate2_Rounds → Str) : OriginalNodeRecords v :=
  (fun i => targetCCZClippedBankReports v (fun s => raw (useNodeRound i s)),
    nativeSyndromeRawEquiv v (fun j => (raw ⟨141,by decide⟩).getD j.val false),
    fun g => nativeSingleBellRawEquiv v (fun j => (raw (originalNodeDecoderRound g)).getD j.val false))

private theorem cvqcPrivate2_useSlot_before (i : Fin 14) (s : Fin 10) : cvqcPrivate2_useSlot i s.castSucc = (useNodeRound i s).castSucc := by
  apply Fin.ext
  change 1+10*i.val+s.val = 1+(s.val+10*i.val)
  omega

private theorem cvqcPrivate2_useSlot_after (i : Fin 14) (s : Fin 10) : cvqcPrivate2_useSlot i s.succ = (useNodeRound i s).succ := by
  apply Fin.ext
  change 1+10*i.val+(s.val+1) = 1+(s.val+10*i.val)+1
  omega

/-- Once the scheduled original direct response arrives, the selected
member stays fixed through the rest of the same typed node trajectory. -/
theorem originalNode_member_of_arrived {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (digits : ∀ d ∈ P.keys, d.length ≤ 2) (raw : Fin cvqcPrivate2_Rounds → Str)
    (state : cvqcPrivate2_Clock → NativeCCZKeyState v)
    (hStep : ∀ k, P.roundAdvance split tracks node first π orders digits k (raw k) (state k.castSucc) = some (state k.succ))
    (j : cvqcPrivate2_Clock) (i : Fin 14) (g : Fin 3) (hArrived : cczMemberSignalRound i g < j.val) :
    cczStateMembers first (state j).verifierState node i g = cczStateMembers first (state 154).verifierState node i g := by
  induction j using Fin.reverseInduction with
  | last => rfl
  | cast k ih =>
    let n := first+(cczTreeNodeOrdinal node).val
    have hKeep := P.roundAdvance_control_away split tracks node first π orders digits k (raw k)
      (state k.castSucc) (state k.succ) n i g (fun h => (Nat.ne_of_gt hArrived) h.2) (hStep k)
    exact (congrArg (fun r : Option Str => (r.getD []).getD 1 false) hKeep.symm).trans
      (ih (hArrived.trans (Nat.lt_succ_self k.val)))

/-- Recover the strict use, syndrome and decoder records from every
accepted original node trajectory. The conclusion records the actual
retained keys and the node's unchanged outside pad and control slots. -/
theorem literalNode_recoverOriginal {v depth ambient nodes : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (digits : ∀ d ∈ P.keys, d.length ≤ 2)
    (raw : Fin cvqcPrivate2_Rounds → Str) (state : cvqcPrivate2_Clock → NativeCCZKeyState v) (child : Fin 14 → RegisterKeys v 3)
    (hValid : (state 0).Valid ambient nodes)
    (hChild : ∀ i r, P.liveTreePad digits (state 0) (node.childPacket fixed i r) = child i r)
    (hFresh : ∀ p, P.liveTreePad digits (state 0) (.inr (node,p)) = P.originalPacketPad (.inr (node,p)) digits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      (state 0).controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ n : CCZTreeNode depth, (cczTreeNodeOrdinal n).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first (state 0).verifierState n = fixed n)
    (hFinish : cczStateMembers first (state 154).verifierState node = fixed node)
    (hStep : ∀ k, P.roundAdvance split tracks node first π orders digits k (raw k) (state k.castSucc) = some (state k.succ)) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
    let order (i : Fin 14) (g : Fin 3) := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    let b := originalNodeDecoderRound
    let record := originalNodeClippedRecord v raw
    (∀ (i : Fin 14) (s : Fin 10), (cczUseReadWord s).length*(3*7^v) ≤ (raw (useNodeRound i s)).length) ∧
    36*(3*7^v) ≤ (raw ⟨141,by decide⟩).length ∧ (∀ g : Fin 11, 2*(3*7^v) ≤ (raw (b g)).length) ∧
    (state 154).Valid ambient nodes ∧
    (∀ w : Fin ambient, w ∉ Set.range P.place → (state 154).pads[w.val]? = (state 0).pads[w.val]?) ∧
    (∀ a, (∀ i g, a ≠ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g) →
      (state 154).controls[a]? = (state 0).controls[a]?) ∧
    (∀ a, a ∉ node.honestNodePackets fixed → P.liveTreePad digits (state 154) a = P.liveTreePad digits (state 0) a) ∧
    ∃ (decoded : Fin 14 → UseDecodedRecord) (z : RegisterKeys v 42 × ℂ),
      Nonempty (OriginalNodeLiteralInputs node fixed split tracks π order K child record z.1 z.2 decoded) ∧
      ∀ r : Fin 3, P.liveTreePad digits (state 154) (node.retainedPacket fixed r) = z.1 (firstCandidateAddress r) := by
  intro K order b record
  let native (j : cvqcPrivate2_Clock) := P.originalNodePath_preserves_outside split tracks π orders node first digits raw state hValid hStep j
  let S (i : Fin 14) (j : Fin 11) := state (cvqcPrivate2_useSlot i j)
  let B (i : Fin 15) := state (cvqcPrivate2_useBoundary i)
  let absolute := first+(cczTreeNodeOrdinal node).val
  let keys := originalNodeUseInput K child
  have hStart := hStep ⟨0,by decide⟩
  obtain ⟨start,hEncoder,hEncoderCtrl,_,hEncoderKeys,hEncoderAway⟩ :=
    P.roundAdvance_outerEncoder_honest split tracks node first π orders digits (raw ⟨0,by decide⟩) (state 0) hValid.1
      (originalNodeOuterKeys K) (fun j => hFresh _)
  have hStartEq : start = B 0 := Option.some.inj (hEncoder.symm.trans hStart)
  subst start
  have hIn (i : Fin 14) (r : Fin 6) : P.liveTreePad digits (B 0) (node.useInputPacket fixed i r) = keys i r := by
    rw [useInputPacket_is]
    unfold keys originalNodeUseInput
    generalize (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm r = t
    cases t with
    | inl j =>
      rw [hEncoderAway _ (fun k h => node.childPacket_ne_fresh fixed i j _ h.symm)]
      exact hChild i j
    | inr j => exact hEncoderKeys (transversalAddress i j)
  have hFreshUse (i : Fin 14) (p : TargetCCZAuxPacket) : P.liveTreePad digits (B 0) (.inr (node,nodeUseAuxAddress i p)) =
      P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) digits := by
    rw [hEncoderAway _ (fun r => encoderPacket_ne_relativeAux node r i p)]
    exact hFresh _
  have hEarlierAt (j : cvqcPrivate2_Clock) (n : CCZTreeNode depth)
      (hn : (cczTreeNodeOrdinal n).val < (cczTreeNodeOrdinal node).val) :
      cczStateMembers first (state j).verifierState n = fixed n :=
    (originalNode_otherMembers_eq (state 0) (state j) absolute first (native j).2.2 n (by dsimp [absolute]; omega)).trans (hEarlier n hn)
  have hInputAt (i : Fin 14) (s : Fin 10) (r : Fin 6) :
      node.useInputPacket (cczStateMembers first (S i s.castSucc).verifierState) i r = node.useInputPacket fixed i r :=
    DFunLike.congr_fun (node.useInputPacket_agrees _ fixed i (hEarlierAt (cvqcPrivate2_useSlot i s.castSucc))) r
  have hAfter (i : Fin 14) (g : Fin 3) : cczMemberSignalRound i g < (cvqcPrivate2_useSlot i 10).val := by
    unfold cczMemberSignalRound cvqcPrivate2_useSlot
    exact Nat.add_lt_add_left (nativeCCZControlReportIndex g).isLt _
  have hSelected (i : Fin 14) : cczStateMembers first (S i 10).verifierState node i = fixed node i := by
    funext g
    exact (P.originalNode_member_of_arrived split tracks node first π orders digits raw state hStep _ i g (hAfter i g)).trans
      (congrFun (congrFun hFinish i) g)
  have hGlue (i : Fin 14) : S i 0 = B i.castSucc ∧ S i 10 = B i.succ := by
    constructor
    · rfl
    · apply congrArg state
      apply Fin.ext
      change 1+10*i.val+10 = 1+10*(i.val+1)
      omega
  have hUseStep (i : Fin 14) (s : Fin 10) : P.roundAdvance split tracks node first π orders digits (useNodeRound i s)
      (raw (useNodeRound i s)) (S i s.castSucc) = some (S i s.succ) := by
    simpa only [S,cvqcPrivate2_useSlot_before,cvqcPrivate2_useSlot_after] using hStep (useNodeRound i s)
  obtain ⟨hWidths,decoded,hDecoded,hSelectedDecode,hRetained,hUseAway,hUseCtrl⟩ := P.literalUseLayer_recoverOriginal
    node fixed first hNode digits split tracks π orders order (fun _ _ => rfl) (fun i s => raw (useNodeRound i s)) keys B S
    hGlue (fun i j => (native (cvqcPrivate2_useSlot i j)).1) hIn hFreshUse (fun i g => (congrArg (fun R : List Str =>
      R[NativeCCZVerifierState.controlIndex absolute i g]?) hEncoderCtrl).trans (hCells i g)) hInputAt hSelected hUseStep
  have hAtSy : cczStateMembers first (state 141).verifierState node = fixed node := by
    funext i g
    have hg := (nativeCCZControlReportIndex g).isLt
    have hi := i.isLt
    have hTime : cczMemberSignalRound i g < (141 : cvqcPrivate2_Clock).val := by unfold cczMemberSignalRound; change _ < 141; omega
    exact (P.originalNode_member_of_arrived split tracks node first π orders digits raw state hStep 141 i g hTime).trans
      (congrFun (congrFun hFinish i) g)
  let a : CCZPublicMembers depth := cczStateMembers first (state 141).verifierState
  have hSyndromePlace : node.syndromePacket a = node.syndromePacket fixed := by
    apply Function.Embedding.ext
    intro j
    unfold CCZTreeNode.syndromePacket
    change Sum.inr (node,match syndromeSites.symm j with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (a node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
    rw [show a node = fixed node from hAtSy]
    rfl
  have hFrame (f : NodePostUseFresh) : P.liveTreePad digits (state 141) (.inr (node,nodePostUseFreshPacket f)) =
      K (nodePostUseFreshPacket f) := by
    change P.liveTreePad digits (B 14) _ = _
    have hFreshAway (i : Fin 14) (w : Fin 6 ⊕ TargetCCZAuxPacket) :
        Sum.inr (node,nodePostUseFreshPacket f) ≠ originalUseBankPacket node fixed i w := by
      rw [originalUseBankPacket_eq]
      exact (useBankPacket_ne_postUseFresh node fixed i _ f).symm
    rw [hUseAway _ hFreshAway,
      hEncoderAway _ (fun j => postUseFresh_ne_encoderPacket node j f)]
    exact hFresh _
  let Ksy := originalNodeSyndromeKeys node fixed split tracks π K child decoded
  have hSy (j : Fin 78) : P.liveTreePad digits (state 141) (node.syndromePacket a j) = Ksy j := by
    rw [hSyndromePlace]
    change P.liveTreePad digits (state 141) (.inr (node,match syndromeSites.symm j with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (fixed node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)) = _
    unfold Ksy originalNodeSyndromeKeys
    rw [interleaveSyndromeKeys_apply]
    rcases syndromeSites.symm j with ⟨r,i⟩ | (⟨r,c⟩ | ⟨r,c⟩)
    · simp only [transversalAddress,Equiv.symm_apply_apply]
      exact hRetained i r
    · exact hFrame (.inl (r,c))
    · exact hFrame (.inr (.inl (r,c)))
  have hH (g : Fin 11) (t : Fin 2) : P.liveTreePad digits (state 141) (.inr (node,CCZNodeAuxPacket.decoderH g t)) =
      if t = 0 then (originalNodeDecoderKeys K g).1 else (originalNodeDecoderKeys K g).2 := by
    rw [show P.liveTreePad digits (state 141) (.inr (node,CCZNodeAuxPacket.decoderH g t)) = K (CCZNodeAuxPacket.decoderH g t)
      from hFrame (.inr (.inr (g,t)))]
    fin_cases t <;> rfl
  let D (g : Fin 12) := state (cvqcPrivate2_decoderSlot g)
  let replay := P.literalDecoderReplayPrefix split tracks node first π orders digits (fun g => raw (b g)) (state 143)
  have hD (g : Fin 12) : replay g = some (D g) := by
    induction g using Fin.induction with
    | zero => rfl
    | succ g ih =>
      unfold replay literalDecoderReplayPrefix
      rw [Fin.induction_succ]
      change (replay g.castSucc).bind _ = _
      rw [ih,Option.bind_some]
      exact hStep (b g)
  have hTail : ((P.roundAdvance split tracks node first π orders digits ⟨141,by decide⟩ (raw ⟨141,by decide⟩) (state 141)).bind
      (P.roundAdvance split tracks node first π orders digits ⟨142,by decide⟩ (raw ⟨142,by decide⟩))).bind
      (fun q => P.literalDecoderReplayPrefix split tracks node first π orders digits (fun g => raw (b g)) q 11) = some (state 154) := by
    rw [show P.roundAdvance split tracks node first π orders digits ⟨141,by decide⟩ (raw ⟨141,by decide⟩) (state 141) = some (state 142) from hStep ⟨141,by decide⟩,
      Option.bind_some,
      show P.roundAdvance split tracks node first π orders digits ⟨142,by decide⟩ (raw ⟨142,by decide⟩) (state 142) = some (state 143) from hStep ⟨142,by decide⟩,
      Option.bind_some]
    exact hD 11
  obtain ⟨hSWidth,hRawSy,hHWidth,z,hDecoder,_,hRet,hOutside⟩ := P.literalSyndromeTail_recoverFrame split tracks node first π orders
    digits (raw ⟨141,by decide⟩) (raw ⟨142,by decide⟩) (fun g => raw (b g)) (state 141) (state 154) (native 141).1.1
    Ksy hSy (originalNodeDecoderKeys K) hH hTail
  refine ⟨hWidths,hSWidth,hHWidth,(native 154).1,(native 154).2.1,(native 154).2.2,?_,decoded,z,
    ⟨⟨hDecoded,hSelectedDecode,hRawSy,hDecoder⟩⟩,?_⟩
  · intro p hp
    apply P.originalNode_liveTreePad_of_outside node fixed digits (state 0) (state 154) _ p hp
    intro p he hu hs hh
    refine (hOutside p ?_ hh).trans ((hUseAway p hu).trans (hEncoderAway p he))
    intro j
    have hChart : node.decoderInputPacket a = node.decoderInputPacket fixed := by
      unfold CCZTreeNode.decoderInputPacket
      rw [hSyndromePlace]
    change node.decoderInputPacket a j ≠ p
    rw [hChart]
    exact hs j
  · intro r
    have h := hRet (firstCandidateAddress r)
    rw [CCZTreeNode.decoderWorkingPackets_terminal,CCZTreeNode.retainedPacket,hFinish] at h
    exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


