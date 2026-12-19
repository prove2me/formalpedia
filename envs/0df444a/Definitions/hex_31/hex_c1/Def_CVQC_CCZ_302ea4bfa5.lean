-- Prove2me | Definitions.hex_31.hex_c1.Def_CVQC_CCZ_302ea4bfa5
-- name    : CVQC_CCZ_302ea4bfa5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:22:13.80961+00:00
-- url     : https://prove2.me/theorems/31c171cd-6c70-5c01-95d6-842847b8dc22
-- title:
--   CCZ Native Original Node Full Reference
-- statement:
--   - **CCZ Native Original Node Full Reference.** The check, decoder, use, and inactive ranges together are the original full node bank. They keep exactly the same outside coordinate on the input expected by the adaptive encoder.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeFullReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeFullReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeFullReference.lean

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

import Definitions.hex_b7.hex_a1.Def_CVQC_CCZ_5d649bde68
import Definitions.hex_98.hex_d1.Def_CVQC_CCZ_8a0178ec54



set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Check (v : ℕ) := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)
private abbrev Fresh (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11
private abbrev Inactive (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem liveReference_commonOutside {X A B R : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (r : R) (E : X ≃ A × R) (F : X ≃ B × R)
    (hOutside : ∀ x, (E x).2 = (F x).2)
    (hActive : ∀ x y, (F x).1 = (F y).1 → (E x).1 = (E y).1) (Ω : Matrix R R ℂ) :
    (liveReference A Ω).submatrix E E = (liveReference B Ω).submatrix F F := by
  let e : A ≃ B :=
    ⟨fun a => (F (E.symm (a,r))).1,fun b => (E (F.symm (b,r))).1,
      fun a => by
        change (E (F.symm ((F (E.symm (a,r))).1,r))).1 = a
        have he : F (E.symm (a,r)) = ((F (E.symm (a,r))).1,r) :=
          Prod.ext rfl ((hOutside _).symm.trans (congrArg Prod.snd (E.apply_symm_apply (a,r))))
        rw [← he,F.symm_apply_apply,E.apply_symm_apply],
      fun b => by
        change (F (E.symm ((E (F.symm (b,r))).1,r))).1 = b
        have he : E (F.symm (b,r)) = ((E (F.symm (b,r))).1,r) :=
          Prod.ext rfl ((hOutside _).trans (congrArg Prod.snd (F.apply_symm_apply (b,r))))
        rw [← he,E.symm_apply_apply,F.apply_symm_apply]⟩
  have hCard : Fintype.card A = Fintype.card B := Fintype.card_congr e
  ext x y
  simp only [Matrix.submatrix_apply,liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,
    Matrix.one_apply,hCard,hOutside]
  have hEq : (E x).1 = (E y).1 ↔ (F x).1 = (F y).1 := by
    refine ⟨fun h => ?_,hActive x y⟩
    let z := F.symm ((F y).1,(F x).2)
    have hz := F.apply_symm_apply ((F y).1,(F x).2)
    change F z = _ at hz
    have hFirst : (E x).1 = (E z).1 :=
      h.trans (hActive y z (congrArg Prod.fst hz).symm)
    have hSecond : (E x).2 = (E z).2 :=
      (hOutside x).trans ((congrArg Prod.snd hz).symm.trans (hOutside z).symm)
    have hzFirst := congrArg Prod.fst hz
    exact (congrArg (fun t => (F t).1) (E.injective (Prod.ext hFirst hSecond))).trans hzFirst
  by_cases h : (F x).1 = (F y).1
  · simp only [if_pos h,if_pos (hEq.mpr h)]
  · simp only [if_neg h,if_neg (hEq.not.mpr h)]

/-- The check, decoder, use, and inactive ranges together are the
original full node bank. They keep exactly the same outside coordinate
on the input expected by the adaptive encoder. -/
theorem originalNodeInput_fullReference
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix (AmbientPacketReference (P.fullBankPlace node member))
      (AmbientPacketReference (P.fullBankPlace node member)) ℂ) :
    let F := P.originalNodeLoadedFreshBasis node member
    let E := P.originalNodeLoadedInputBasis node member split tr
    let Ω₀ := (liveReference (Check v × Fresh v) (liveReference (Inactive v) Ω)).submatrix F F
    (liveReference (NativeUseLayerLive v split tr 0) Ω₀).submatrix E E =
      (liveReference (NativeNodeFullBank → Report v) Ω).submatrix (P.fullNodeBankBasis node member)
        (P.fullNodeBankBasis node member) := by
  intro F E Ω₀
  let A := NativeUseLayerLive v split tr 0
  let B := Check v × Fresh v
  let I := Inactive v
  let R := AmbientPacketReference (P.fullBankPlace node member)
  let S := (Equiv.refl A).prodCongr F
  let D := ((Equiv.prodAssoc A B (I × R)).symm.trans (Equiv.prodAssoc (A × B) I R).symm)
  let C := (E.trans S).trans D
  let U := liveReference ((A × B) × I) Ω
  have hOutside (x : Qubits ambient) : (C x).2 = (P.fullNodeBankBasis node member x).2 := by
    change (F (E x).2).2.2 = _
    have hF (z : P.OriginalNodeLoadedReference node member) : (F z).2.2 = z.2.2 := rfl
    rw [hF]
    change ((nativeUseLayerInitialEquiv v split tr _ (P.originalNodeLoadedInputBasis node member split tr x)).2).2.2 = _
    unfold originalNodeLoadedInputBasis
    simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  have hRegroup :
      (liveReference A Ω₀).submatrix E E = U.submatrix C C := by
    have h₁ := mbqcLiveReference_regroup (Equiv.refl (A × B)) (liveReference I Ω)
    have h₂ := mbqcLiveReference_regroup (Equiv.refl ((A × B) × I)) Ω
    have eq₁ (a b : A × (B × (I × R))) :
        liveReference A (liveReference B (liveReference I Ω)) a b =
          liveReference (A × B) (liveReference I Ω)
            ((Equiv.prodAssoc A B (I × R)).symm a) ((Equiv.prodAssoc A B (I × R)).symm b) := by
      have h := congrArg (fun M : Matrix ((A × B) × (I × R)) _ ℂ =>
        M ((Equiv.prodAssoc A B (I × R)).symm a) ((Equiv.prodAssoc A B (I × R)).symm b)) h₁
      let J := Equiv.prodAssoc A B (I × R)
      change liveReference A (liveReference B (liveReference I Ω)) (J (J.symm a)) (J (J.symm b)) = _ at h
      simpa only [Equiv.apply_symm_apply] using h
    have eq₂ (a b : (A × B) × (I × R)) :
        liveReference (A × B) (liveReference I Ω) a b =
          U ((Equiv.prodAssoc (A × B) I R).symm a) ((Equiv.prodAssoc (A × B) I R).symm b) := by
      have h := congrArg (fun M : Matrix (((A × B) × I) × R) _ ℂ =>
        M ((Equiv.prodAssoc (A × B) I R).symm a) ((Equiv.prodAssoc (A × B) I R).symm b)) h₂
      let J := Equiv.prodAssoc (A × B) I R
      change liveReference (A × B) (liveReference I Ω) (J (J.symm a)) (J (J.symm b)) = _ at h
      simpa only [Equiv.apply_symm_apply] using h
    ext x y
    have h := (eq₁ (S (E x)) (S (E y))).trans (eq₂ _ _)
    change (liveReference A Ω₀) (E x) (E y) = U (C x) (C y)
    exact h
  have hActive (x y : Qubits ambient) (h : (P.fullNodeBankBasis node member x).1 =
      (P.fullNodeBankBasis node member y).1) : (C x).1 = (C y).1 := by
    change (((E x).1,(F (E x).2).1),(F (E x).2).2.1) =
      (((E y).1,(F (E y).2).1),(F (E y).2).2.1)
    dsimp only [E,F]
    unfold originalNodeLoadedInputBasis originalNodeLoadedFreshBasis originalNodeLoadedSyndromeSplit
      originalNodeLoadedSpectators nativeUseLayerInitialEquiv
    simp only [Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.prodCongr_symm,Prod.map_fst,Prod.map_snd,
      Equiv.refl_apply,Equiv.refl_symm,Equiv.prodAssoc_apply,Equiv.prodAssoc_symm_apply,Equiv.coe_fn_mk,h]
    rfl
  exact hRegroup.trans
    (liveReference_commonOutside (0 : R) C (P.fullNodeBankBasis node member) hOutside hActive Ω)

/-- The original adaptive node spends exactly its normalized physical
full-bank reference, with an arbitrary coherent outside matrix. -/
theorem originalNodeAdaptiveReference_fullBankInput {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (Ω : Matrix (AmbientPacketReference (P.fullBankPlace node member))
      (AmbientPacketReference (P.fullBankPlace node member)) ℂ)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let F := P.originalNodeLoadedFreshBasis node member
    let E := P.originalNodeLoadedInputBasis node member split tr
    let W := P.originalNodeEncoderMatrix node
    let Ω₀ := (liveReference (Check v × Fresh v) (liveReference (Inactive v) Ω)).submatrix F F
    let ρ := (liveReference (NativeUseLayerLive v split tr 0) Ω₀).submatrix E E
    let B := P.fullNodeBankBasis node member
    refMass (Wᴴ * ρ * W) G = refMass ((liveReference (NativeNodeFullBank → Report v) Ω).submatrix B B) G := by
  intro F E W Ω₀ ρ B
  exact (P.originalNodeAdaptiveReference_encoderInvariant node member split tr
    (liveReference (Inactive v) Ω) G).trans
    (congrArg (fun X => refMass X G) (P.originalNodeInput_fullReference node member split tr Ω))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


