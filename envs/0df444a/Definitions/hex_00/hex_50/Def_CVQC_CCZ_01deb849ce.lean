-- Prove2me | Definitions.hex_00.hex_50.Def_CVQC_CCZ_01deb849ce
-- name    : CVQC_CCZ_01deb849ce
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:14:33.97381+00:00
-- url     : https://prove2.me/theorems/00502c01-6912-5002-8d44-c0b3e6c40ed5
-- title:
--   CCZ Native Original Use Tail Uniform Reference
-- statement:
--   - **CCZ Native Original Use Tail Uniform Reference.** The normalized reference on the original loaded use carrier equates at its final physical stage to the reference before the syndrome read. The literal completed use record is fixed and all other qubits are carried in the same passive matrix.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalUseTailUniformReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseTailUniformReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseTailUniformReference.lean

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

import Definitions.hex_05.hex_d6.Def_CVQC_CCZ_e029e75e6c
import Definitions.hex_1d.hex_9d.Def_CVQC_CCZ_14c3ac4fc3
import Definitions.hex_9d.hex_e1.Def_CVQC_GraphState_077577a1c5



set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Fresh (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11
private abbrev Check (v : ℕ) := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)
private abbrev End := 14*10

private noncomputable def nativeUseTerminalLiveEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseLayerLive v split tr End ≃ RegisterBasis v 42 × SyndromeRetiredBank v :=
  (Equiv.prodUnique _ Unit).symm.trans ((nativeUseLayerSyndromeBankEquiv (Ref := Unit) v split tr).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodUnique _ Unit)))

private theorem nativeUseLayerTerminalUniform {R : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (Ω : Matrix R R ℂ) :
    let E := nativeUseLayerSyndromeBankEquiv (Ref := R) v split tr
    liveReference (NativeUseLayerLive v split tr End) Ω =
      (liveReference (RegisterBasis v 42) (liveReference (SyndromeRetiredBank v) Ω)).submatrix E E := by
  intro E
  let D := nativeUseTerminalLiveEquiv v split tr
  have hE : E = (D.prodCongr (Equiv.refl R)).trans (Equiv.prodAssoc _ _ _) := by
    apply Equiv.ext
    intro x
    rfl
  rw [hE]
  exact (mbqcLiveReference_regroup D Ω).symm

/-- The normalized reference on the original loaded use carrier equates
at its final physical stage to the reference before the syndrome read.
The literal completed use record is fixed and all other qubits are
carried in the same passive matrix. -/
theorem originalNodeUseTail_uniformReference_eq
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Raw v) (Ω : Matrix (P.Passive node member) (P.Passive node member) ℂ) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let F := P.originalNodeLoadedFreshBasis node member
    let C := ambientPacketBasis (P.syndromePlace node member)
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let L := P.originalDecoderLowerBasis node member
    let A := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Raw v) (Raw v) ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
    let Ω₀ : Matrix (P.Load node member) (P.Load node member) ℂ :=
      (liveReference (Check v × Fresh v) Ω).submatrix F F
    let Ω₁ := (δ ⊗ₖ Ω).submatrix A A
    let Ξ := ((liveReference (Fresh v) ((liveReference (SyndromeRetiredBank v) Ω₁).submatrix L L)).submatrix J J)
    ((liveReference (NativeUseLayerLive v split tr End) Ω₀) ⊗ₖ δ).submatrix E E =
      (liveReference (RegisterBasis v 78) Ξ).submatrix C C := by
  intro E F C J L A δ Ω₀ Ω₁ Ξ
  let N := nativeUseLayerSyndromeBankEquiv (Ref := P.Load node member) v split tr
  let S := syndromeRegisterBasis (Report v)
  let E₁ := Equiv.prodAssoc (Check v) (Fresh v) (P.Passive node member)
  let E₂ := (S.prodCongr (Equiv.refl (P.Ref node member))).trans (Equiv.prodAssoc _ _ _)
  have h₀ : Ω₀ = ((liveReference (Check v) (liveReference (Fresh v) Ω)).submatrix E₁ E₁).submatrix F F :=
    congrArg (fun M => M.submatrix F F) (mbqcLiveReference_regroup (Equiv.refl _) Ω).symm
  have h₁ : liveReference (RegisterBasis v 78) Ξ =
      (liveReference (RegisterBasis v 42) (liveReference (Check v) Ξ)).submatrix E₂ E₂ :=
    (mbqcLiveReference_regroup S Ξ).symm
  rw [h₀,h₁,nativeUseLayerTerminalUniform]
  ext x y
  have hx := P.originalNodeUseTailReferenceChart_at node member split tr x
  have hy := P.originalNodeUseTailReferenceChart_at node member split tr y
  dsimp only at hx hy
  let Sx := S (C x).1
  let Sy := S (C y).1
  let Rx := (C x).2
  let Ry := (C y).2
  let Ax := A (L (J Rx).2).2
  let Ay := A (L (J Ry).2).2
  let zx := (Sx.1,Sx.2,(L (J Rx).2).1,(J Rx).1,Ax.1,Ax.2)
  let zy := (Sy.1,Sy.2,(L (J Ry).2).1,(J Ry).1,Ay.1,Ay.2)
  let D (B : Type) [Fintype B] [DecidableEq B] (a b : B) : ℂ :=
    ((Fintype.card B : ℂ)⁻¹ • (1 : Matrix B B ℂ)) a b
  let f (a b : RegisterBasis v 42 × Check v × SyndromeRetiredBank v × Fresh v × Raw v × P.Passive node member) : ℂ :=
    D (RegisterBasis v 42) a.1 b.1 * (D (SyndromeRetiredBank v) a.2.2.1 b.2.2.1 *
      (D (Check v) a.2.1 b.2.1 * (D (Fresh v) a.2.2.2.1 b.2.2.2.1 *
        Ω a.2.2.2.2.2 b.2.2.2.2.2))) * δ a.2.2.2.2.1 b.2.2.2.2.1
  change f ((N (E x).1).1,(F (E x).1.2).1.1,(N (E x).1).2.1,
      (F (E x).1.2).1.2,(E x).2,(F (E x).1.2).2)
    ((N (E y).1).1,(F (E y).1.2).1.1,(N (E y).1).2.1,
      (F (E y).1.2).1.2,(E y).2,(F (E y).1.2).2) = _
  rw [show ((N (E x).1).1,(F (E x).1.2).1.1,(N (E x).1).2.1,
      (F (E x).1.2).1.2,(E x).2,(F (E x).1.2).2) = zx from hx,
    show ((N (E y).1).1,(F (E y).1.2).1.1,(N (E y).1).2.1,
      (F (E y).1.2).1.2,(E y).2,(F (E y).1.2).2) = zy from hy]
  change D (RegisterBasis v 42) Sx.1 Sy.1 * (D (SyndromeRetiredBank v) (L (J Rx).2).1 (L (J Ry).2).1 *
      (D (Check v) Sx.2 Sy.2 * (D (Fresh v) (J Rx).1 (J Ry).1 * Ω Ax.2 Ay.2))) * δ Ax.1 Ay.1 =
    D (RegisterBasis v 42) Sx.1 Sy.1 * (D (Check v) Sx.2 Sy.2 * (D (Fresh v) (J Rx).1 (J Ry).1 *
      (D (SyndromeRetiredBank v) (L (J Rx).2).1 (L (J Ry).2).1 * (δ Ax.1 Ay.1 * Ω Ax.2 Ay.2))))
  ring

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


