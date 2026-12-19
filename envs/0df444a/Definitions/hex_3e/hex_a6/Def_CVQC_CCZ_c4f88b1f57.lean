-- Prove2me | Definitions.hex_3e.hex_a6.Def_CVQC_CCZ_c4f88b1f57
-- name    : CVQC_CCZ_c4f88b1f57
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:05:13.254135+00:00
-- url     : https://prove2.me/theorems/3ea633f6-9f8f-5056-bb7f-ff6ef693836b
-- title:
--   CCZ Native Terminal Twirl
-- statement:
--   - **CCZ Native Terminal Twirl.** The physical retained and retired banks form one complete terminal ciphertext register. No reference coordinate enters the packet roster.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeTerminalTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTerminalTwirl.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTerminalTwirl.lean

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

import Definitions.hex_0f.hex_28.Def_CVQC_CCZ_c90487902f
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev L := Fin 14 × Fin 3
private abbrev D := Fin 14 × Fin 6
private abbrev Size := 14*3 + 14*6
private abbrev LivePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DeadPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Bank (v : ℕ) := Fin Size → Report v
private abbrev Keys (v : ℕ) := Fin Size → Report v × Report v

private def terminalPacketAddresses : L ⊕ D ≃ Fin Size :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private def packBanks (A : Type*) : ((L → A) × (D → A)) ≃ (Fin Size → A) :=
  (Equiv.sumArrowEquivProdArrow L D A).symm.trans (Equiv.arrowCongr terminalPacketAddresses (Equiv.refl A))

private def lowerTable {A : Type*} : (Fin 14 → Fin 3 → Fin 2 → A) ≃ (D → A) :=
  (Equiv.piCongrRight fun _ : Fin 14 =>
    (Equiv.curry (Fin 3) (Fin 2) A).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))).trans
    (Equiv.curry (Fin 14) (Fin 6) A).symm

/-- The physical retained and retired banks form one complete terminal
ciphertext register. No reference coordinate enters the packet roster. -/
def nativeUseLayerTerminalFlatEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    NativeUseLayerRegister v split tr (14*10) Ref ≃ Bank v × Ref :=
  (nativeUseLayerTerminalBankEquiv v split tr Ref).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((packBanks (Report v)).prodCongr (Equiv.refl Ref)))

/-- Every terminal packet has one independent original pair of pads under
the combined retained and retired key schedule. -/
def nativeUseLayerTerminalKeyEquiv (v : ℕ) : LivePads v × DeadPads v ≃ Keys v :=
  (((Equiv.curry (Fin 14) (Fin 3) (Report v × Report v)).symm).prodCongr lowerTable).trans
    (packBanks (Report v × Report v))

private theorem packBanks_left {A : Type*} (p : (L → A) × (D → A)) (i : L) :
    packBanks A p (terminalPacketAddresses (.inl i)) = p.1 i := by
  simp only [packBanks,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,
    Equiv.refl_apply,Equiv.symm_apply_apply]
  rcases p with ⟨f,g⟩
  rfl

private theorem packBanks_right {A : Type*} (p : (L → A) × (D → A)) (i : D) :
    packBanks A p (terminalPacketAddresses (.inr i)) = p.2 i := by
  simp only [packBanks,Equiv.trans_apply,Equiv.arrowCongr_apply,Function.comp_apply,
    Equiv.refl_apply,Equiv.symm_apply_apply]
  rcases p with ⟨f,g⟩
  rfl

private theorem packet_pad_packed (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : (L → Report v × Report v) × (D → Report v × Report v))
    (a b : (L → Report v) × (D → Report v)) :
    packetBankPadMatrix π (fun j => padComponents (Positions v) (packBanks _ k j))
      (packBanks _ a) (packBanks _ b) =
      packetBankPadMatrix π (fun i => padComponents (Positions v) (k.1 i)) a.1 b.1 *
      packetBankPadMatrix π (fun i => padComponents (Positions v) (k.2 i)) a.2 b.2 := by
  unfold packetBankPadMatrix
  simp only [Matrix.of_apply]
  let l := (fun i => rawZIndex π (padComponents (Positions v) (k.1 i)) (a.1 i))
  let d := (fun i => rawZIndex π (padComponents (Positions v) (k.2 i)) (a.2 i))
  have hRaw : (fun j => rawZIndex π (padComponents (Positions v) (packBanks _ k j)) (packBanks _ a j)) =
      packBanks _ (l,d) := by
    ext j u
    obtain ⟨j,rfl⟩ := terminalPacketAddresses.surjective j
    cases j with
    | inl i => rw [packBanks_left,packBanks_left,packBanks_left]
    | inr i => rw [packBanks_right,packBanks_right,packBanks_right]
  simp only [hRaw,(packBanks (Report v)).injective.eq_iff, Prod.ext_iff]
  let phase (j : Fin Size) := PauliBinary.sign
    (((padComponents (Positions v) (packBanks _ k j)).z) ⬝ᵥ
      (packBanks _ a j + (padComponents (Positions v) (packBanks _ k j)).x))
  have hProd : (∏ j, phase j) =
      (∏ i : L, phase (terminalPacketAddresses (.inl i))) *
      ∏ i : D, phase (terminalPacketAddresses (.inr i)) := by
    rw [← terminalPacketAddresses.prod_comp phase, Fintype.prod_sum_type]
  rw [show (∏ j, PauliBinary.sign (((padComponents (Positions v) (packBanks _ k j)).z) ⬝ᵥ
    (packBanks _ a j + (padComponents (Positions v) (packBanks _ k j)).x))) = _ from hProd]
  let LPhase := ∏ i : L, phase (terminalPacketAddresses (.inl i))
  let DPhase := ∏ i : D, phase (terminalPacketAddresses (.inr i))
  have hL : LPhase = ∏ i : L, PauliBinary.sign
      ((padComponents (Positions v) (k.1 i)).z ⬝ᵥ (a.1 i + (padComponents (Positions v) (k.1 i)).x)) := by
    simp only [LPhase,phase,packBanks_left]
  have hD : DPhase = ∏ i : D, PauliBinary.sign
      ((padComponents (Positions v) (k.2 i)).z ⬝ᵥ (a.2 i + (padComponents (Positions v) (k.2 i)).x)) := by
    simp only [DPhase,phase,packBanks_right]
  rw [← hL,← hD]
  change (if b.1 = l ∧ b.2 = d then LPhase * DPhase else 0) =
    (if b.1 = l then LPhase else 0) * (if b.2 = d then DPhase else 0)
  by_cases hLeft : b.1 = l <;> by_cases hRight : b.2 = d <;> simp [hLeft,hRight]

/-- In the combined physical roster the original terminal operator is
exactly one packet-bank pad, tensor identity on the reference. -/
theorem nativeUseLayerTerminalPadMatrix_flat {Ref : Type*} [DecidableEq Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (l : LivePads v) (d : DeadPads v) :
    let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
    let k := nativeUseLayerTerminalKeyEquiv v (l,d)
    nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π l d =
      (packetBankPadMatrix π (fun i => padComponents (Positions v) (k i)) ⊗ₖ (1 : Matrix Ref Ref ℂ)).submatrix E E := by
  dsimp only
  ext x y
  let O := nativeUseLayerTerminalBankEquiv v split tr Ref
  let p := ((Equiv.curry (Fin 14) (Fin 3) (Report v × Report v)).symm l, lowerTable d)
  let a := ((O x).1,(O x).2.1)
  let c := ((O y).1,(O y).2.1)
  let P := packetBankPadMatrix π (fun i => padComponents (Positions v) (p.1 i))
  let Q := packetBankPadMatrix π (fun i => padComponents (Positions v) (p.2 i))
  let I := (1 : Matrix Ref Ref ℂ) (O x).2.2 (O y).2.2
  change P a.1 c.1 * (Q a.2 c.2 * I) =
      packetBankPadMatrix π (fun i => padComponents (Positions v) (packBanks _ p i))
        (packBanks _ a) (packBanks _ c) * I
  rw [packet_pad_packed]
  exact (mul_assoc _ _ _).symm

/-- Averaging all original terminal retained and retired pad keys yields
the exact maximally mixed ciphertext tensor the terminal reference marginal. -/
theorem nativeUseLayerTerminalPadMatrix_twirl {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (ρ : Matrix (NativeUseLayerRegister v split tr (14*10) Ref) (NativeUseLayerRegister v split tr (14*10) Ref) ℂ) :
    let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
    let X := ρ.submatrix E.symm E.symm
    ((Fintype.card (LivePads v) : ℂ)⁻¹ * (Fintype.card (DeadPads v) : ℂ)⁻¹) •
      (∑ l : LivePads v, ∑ d : DeadPads v, let P := nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π l d
        P * ρ * Pᴴ) =
      (liveReference (Bank v) (traceExtracted X)).submatrix E E := by
  dsimp only
  let E := nativeUseLayerTerminalFlatEquiv v split tr Ref
  let K := nativeUseLayerTerminalKeyEquiv v
  let X := ρ.submatrix E.symm E.symm
  let Q (k : Keys v) := packetBankPadMatrix π (fun i => padComponents (Positions v) (k i)) ⊗ₖ
    (1 : Matrix Ref Ref ℂ)
  have hρ : ρ = X.submatrix E E := by
    ext x y
    change ρ x y = ρ (E.symm (E x)) (E.symm (E y))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hTerm (l : LivePads v) (d : DeadPads v) :
      let U := nativeUseLayerTerminalPadMatrix (Ref := Ref) v split tr π l d
      U * ρ * Uᴴ = (Q (K (l,d)) * X * (Q (K (l,d)))ᴴ).submatrix E E := by
    dsimp only
    rw [nativeUseLayerTerminalPadMatrix_flat,hρ,Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  simp only [hTerm]
  let H (k : Keys v) := (Q k * X * (Q k)ᴴ).submatrix E E
  have hSum : (∑ l : LivePads v, ∑ d : DeadPads v, H (K (l,d))) = ∑ k : Keys v, H k :=
    (Fintype.sum_prod_type fun p : LivePads v × DeadPads v => H (K p)).symm.trans (K.sum_comp H)
  change ((Fintype.card (LivePads v) : ℂ)⁻¹ * (Fintype.card (DeadPads v) : ℂ)⁻¹) •
    (∑ l : LivePads v, ∑ d : DeadPads v, H (K (l,d))) = _
  rw [hSum]
  have hCard : (Fintype.card (Keys v) : ℂ)⁻¹ =
      (Fintype.card (LivePads v) : ℂ)⁻¹ * (Fintype.card (DeadPads v) : ℂ)⁻¹ := by
    rw [← Fintype.card_congr K,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,mul_comm]
  have hAvg := congrArg (fun M : Matrix (Bank v × Ref) (Bank v × Ref) ℂ => M.submatrix E E)
    (packetBankPadMatrix_permuted_average v Size π X)
  have hLinear : (∑ k : Keys v, Q k * X * (Q k)ᴴ).submatrix E E = ∑ k : Keys v, H k := by
    ext i j
    simp only [Matrix.submatrix_apply,Matrix.sum_apply,H]
  change ((Fintype.card (LivePads v) : ℂ)⁻¹ * (Fintype.card (DeadPads v) : ℂ)⁻¹) •
    (∑ k : Keys v, H k) = (liveReference (Bank v) (traceExtracted X)).submatrix E E
  rw [← hCard, ← hLinear]
  have hScale := congrFun (congrFun (Matrix.submatrix_smul
    (Fintype.card (Keys v) : ℂ)⁻¹ (∑ k : Keys v, Q k * X * (Q k)ᴴ)) E) E
  exact hScale.symm.trans hAvg

end QSampVerif.CCZInjection


