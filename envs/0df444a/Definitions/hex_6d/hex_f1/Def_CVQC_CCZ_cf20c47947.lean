-- Prove2me | Definitions.hex_6d.hex_f1.Def_CVQC_CCZ_cf20c47947
-- name    : CVQC_CCZ_cf20c47947
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:21:41.868835+00:00
-- url     : https://prove2.me/theorems/6df1a4cd-3b4c-517f-8872-7d079ad83644
-- title:
--   CCZ Native Original Opened Readout
-- statement:
--   - **CCZ Native Original Opened Readout.** Group one original decoded row by the actual remaining live key. Original unused pads and all past or arbitrary exterior quantum data remain in its prepared physical input.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOpenedReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOpenedReadout.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOpenedReadout.lean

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

import Definitions.hex_2d.hex_1f.Def_CVQC_CCZ_0afb3bbc5c



set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}

private abbrev CheckKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Child (v : ℕ) := Fin 14 → RegisterBasis v 3
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Use (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))

private noncomputable def padMean {A Y : Type*} [Fintype A] [AddCommMonoid Y] [Module ℂ Y] (f : A → Y) : Y :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a, f a

private theorem padMean_equiv {A B Y : Type*} [Fintype A] [Fintype B] [AddCommMonoid Y] [Module ℂ Y]
    (e : A ≃ B) (f : A → Y) : padMean f = padMean (fun b => f (e.symm b)) := by
  unfold padMean
  rw [e.symm.sum_comp f,Fintype.card_congr e]

private theorem padMean_prod {A B Y : Type*} [Fintype A] [Fintype B] [AddCommMonoid Y] [Module ℂ Y]
    (f : A × B → Y) : padMean f = padMean (fun a => padMean (fun b => f (a,b))) := by
  unfold padMean
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [Nat.cast_mul,mul_inv_rev,mul_comm ((Fintype.card B : ℂ)⁻¹),mul_smul,Finset.smul_sum]

private theorem padMean_apply {A Y Z : Type*} [Fintype A] [AddCommMonoid Y] [Module ℂ Y]
    [AddCommMonoid Z] [Module ℂ Z] (L : Y →ₗ[ℂ] Z) (f : A → Y) : padMean (fun a => L (f a)) = L (padMean f) := by
  simp only [padMean,map_smul,map_sum]

private theorem padMean_congr {A Y : Type*} [Fintype A] [AddCommMonoid Y] [Module ℂ Y]
    {f g : A → Y} (h : ∀ a, f a = g a) : padMean f = padMean g := congrArg padMean (funext h)

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeArbitraryCipherColumn

/-- Group one original decoded row by the actual remaining live key.
Original unused pads and all past or arbitrary exterior quantum data
remain in its prepared physical input. -/
theorem originalNodeOpenedRetainedReadout_average {n : ℕ} {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (unused : OriginalNodeUnopenedKeys v) (η : Child v → P.OriginalNodePassiveSpectators node member → ℂ)
    (cap : ℕ) (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (read : RegisterKeys v 3 → Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) :
    let E := originalNodeRetainedTapeEquiv π split tr b bell
    let B := originalNodeKeyTapeEquiv node member tr (v := v)
    let ψ (key : OriginalNodeOpenedKeys v) :=
      let u := B.symm (key,unused)
      G *ᵥ P.originalNodeArbitraryCipherColumn node member split tr π u.1 u.2 b η
    (Fintype.card (OriginalNodeOpenedKeys v) : ℂ)⁻¹ • ∑ p : OriginalNodeOpenedKeys v,
      read (E p).2.2.2.2.2 (originalNodeRefinedPhysicalDensity π split tr cap F p (b,bell) (ψ p)) =
    (Fintype.card (RegisterKeys v 3) : ℂ)⁻¹ • ∑ l : RegisterKeys v 3,
      (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ r : Lower v,
        (Fintype.card (Inactive v) : ℂ)⁻¹ • ∑ i : Inactive v,
          read l (P.originalNodeOpenedConsumedDensity node member split tr π b bell unused η r cap F G i l) := by
  intro E B ψ
  let m := nativeOriginalSyndromeMaskEquiv v
  let q : Use v × Syn v × OriginalDecoderPauliTape v × Lower v × Inactive v × RegisterKeys v 3 ≃
      RegisterKeys v 3 × Lower v × Inactive v × OriginalDecoderPauliTape v × CheckKeys v × Use v :=
    ⟨fun (u,s,d,r,i,l) => (l,r,i,d,m.symm s,u),fun (l,r,i,d,s,u) => (u,m s,d,r,i,l),
      fun (u,s,d,r,i,l) => congrArg (fun z => (u,z,d,r,i,l)) (m.apply_symm_apply s),
      fun (l,r,i,d,s,u) => congrArg (fun z => (l,r,i,d,z,u)) (m.symm_apply_apply s)⟩
  let f (x : OriginalNodeOpenedKeys v) := originalNodeRefinedPhysicalDensity π split tr cap F x (b,bell) (ψ x)
  let observe (x : OriginalNodeOpenedKeys v) := read (E x).2.2.2.2.2 (f x)
  change padMean observe = padMean (fun l : RegisterKeys v 3 => padMean (fun r : Lower v => padMean (fun i : Inactive v =>
    read l (P.originalNodeOpenedConsumedDensity node member split tr π b bell unused η r cap F G i l))))
  rw [padMean_equiv (E.trans q) observe]
  have hTape (l : RegisterKeys v 3) (r : Lower v) (i : Inactive v) (d : OriginalDecoderPauliTape v) (s : CheckKeys v) (u : Use v) :
      observe ((E.trans q).symm (l,r,i,d,s,u)) = read l (f (E.symm (u,m s,d,r,i,l))) := by
    change read (E (E.symm (u,m s,d,r,i,l))).2.2.2.2.2 (f (E.symm (u,m s,d,r,i,l))) = _
    rw [E.apply_symm_apply]
  rw [padMean_prod]
  apply padMean_congr
  intro l
  rw [padMean_prod]
  apply padMean_congr
  intro r
  rw [padMean_prod]
  apply padMean_congr
  intro i
  rw [padMean_prod]
  simp only [hTape,padMean_apply]
  apply congrArg (read l)
  change padMean (fun d : OriginalDecoderPauliTape v => padMean (fun x : CheckKeys v × Use v =>
      f (E.symm (x.2,m x.1,d,r,i,l)))) = _
  change padMean (fun d : OriginalDecoderPauliTape v => padMean (fun x : CheckKeys v × Use v =>
      f (E.symm (x.2,m x.1,d,r,i,l)))) =
    padMean (fun d : OriginalDecoderPauliTape v => padMean (fun s : CheckKeys v =>
      padMean (fun u : Use v => f (E.symm (u,m s,d,r,i,l)))))
  apply padMean_congr
  intro d
  exact padMean_prod (fun x : CheckKeys v × Use v => f (E.symm (x.2,m x.1,d,r,i,l)))

/-- A nonzero original opened row has a strict key realization for
every retained key and each retired mask fiber. Only the consumed
read-mask table determines whether a chosen decoded record passes. -/
theorem originalNodeOpenedRetainedReadout_support {n : ℕ}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (unused : OriginalNodeUnopenedKeys v) (η : Child v → P.OriginalNodePassiveSpectators node member → ℂ)
    (cap : ℕ) (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (r : Lower v) (i : Inactive v) (l : RegisterKeys v 3)
    (hn : P.originalNodeOpenedConsumedDensity node member split tr π b bell unused η r cap F G i l ≠ 0) :
    let E := originalNodeRetainedTapeEquiv π split tr b bell
    ∃ (u : Use v) (s : Syn v) (d : OriginalDecoderPauliTape v), ∀ r' i' l',
      let p := E.symm (u,s,d,r',i',l')
      originalNodeTapeGuards π split tr cap F p.1 p.2.1 p.2.2 (b,bell) := by
  intro E
  have he : ∃ (p : OriginalNodeOpenedKeys v), originalNodeTapeGuards π split tr cap F p.1 p.2.1 p.2.2 (b,bell) := by
    by_contra h
    have hf (p : OriginalNodeOpenedKeys v) : ¬ originalNodeTapeGuards π split tr cap F p.1 p.2.1 p.2.2 (b,bell) :=
      fun hp => h ⟨p,hp⟩
    apply hn
    unfold originalNodeOpenedConsumedDensity
    simp only [fun p ψ => originalNodeRefinedPhysicalDensity_zero_of_guard π split tr cap F p (b,bell) ψ (hf p),
      Finset.sum_const_zero,smul_zero]
  obtain ⟨p,hp⟩ := he
  obtain ⟨⟨u,s,d,r₀,i₀,l₀⟩,he⟩ := E.symm.surjective p
  have hp' : originalNodeTapeGuards π split tr cap F (E.symm (u,s,d,r₀,i₀,l₀)).1 (E.symm (u,s,d,r₀,i₀,l₀)).2.1
      (E.symm (u,s,d,r₀,i₀,l₀)).2.2 (b,bell) := he.symm ▸ hp
  have hh := (originalNodeTapeGuards_retainedTape π split tr cap F (b,bell) u s d r₀ i₀ l₀).mp hp'
  exact ⟨u,s,d,fun r' i' l' => (originalNodeTapeGuards_retainedTape π split tr cap F (b,bell) u s d r' i' l').mpr hh⟩

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


