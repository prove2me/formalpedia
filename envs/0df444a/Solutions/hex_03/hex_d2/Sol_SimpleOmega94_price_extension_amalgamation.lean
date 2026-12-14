-- Prove2me | solution 1 for SimpleOmega94.price_extension_amalgamation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T11:05:41.42059+00:00
-- url     : https://prove2.me/submissions/e119405b-3a25-4107-94f3-c3ae2db69dc4

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open PiTensorProduct TensorProduct BigOperators Filter Topology
open scoped Classical

namespace SimpleOmega94.PriceExtension

/-! ## Section 1: Basic `TensorObj` / `TensorQ`, `applyClosure`, and injective `relabelObj` lemmas -/

private lemma iso_of_maps {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (fwd : ∀ i : Fin d, X.V i →ₗ[K] Y.V i)
    (bwd : ∀ i : Fin d, Y.V i →ₗ[K] X.V i)
    (hinv : ∀ i : Fin d, bwd i ∘ₗ fwd i = LinearMap.id)
    (ht : PiTensorProduct.map fwd X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y := by
  refine ⟨⟨bwd, ?_⟩, ⟨fwd, ht⟩⟩
  rw [← ht, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
    show (fun i => bwd i ∘ₗ fwd i) = fun _ => LinearMap.id from funext hinv,
    PiTensorProduct.map_id]
  rfl

private lemma iso_of_equivs {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d}
    (e : ∀ i : Fin d, X.V i ≃ₗ[K] Y.V i)
    (ht : PiTensorProduct.map (fun i => (e i).toLinearMap) X.t = Y.t) :
    MME.TensorObj.Isomorphic X Y :=
  iso_of_maps (fun i => (e i).toLinearMap) (fun i => (e i).symm.toLinearMap)
    (fun i => by ext x; simp) ht

private lemma t_ne_zero_of_restrict {K : Type} [Field K] {d : ℕ}
    {X Y : MME.TensorObj K d} (h : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) : Y.t ≠ 0 := by
  intro hY
  obtain ⟨f, hf⟩ := h
  rw [hY, map_zero] at hf
  exact hX hf.symm

private lemma toQ_out {K : Type} [Field K] {d : ℕ} (a : MME.TensorQ K d) :
    MME.TensorQ.toQ a.out = a := Quotient.out_eq a

private lemma toQ_diagObj {K : Type} [Field K] (d n : ℕ) :
    MME.TensorQ.toQ (MME.TensorObj.diagObj K d n) = (n : MME.TensorQ K d) := rfl

private lemma toQ_eq_zero_iff {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (X : MME.TensorObj K d) : MME.TensorQ.toQ X = 0 ↔ X.t = 0 := by
  constructor
  · intro h
    have hiso : MME.TensorObj.Isomorphic X MME.TensorObj.zeroObj := Quotient.exact h
    obtain ⟨f, hf⟩ := hiso.1
    rw [show (MME.TensorObj.zeroObj : MME.TensorObj K d).t = 0 from rfl, map_zero] at hf
    exact hf.symm
  · intro hX
    apply Quotient.sound
    refine ⟨⟨fun _ => 0, ?_⟩, (MME.TensorQ.tensorStrassen K d hd).zero_le (MME.TensorQ.toQ X)⟩
    show PiTensorProduct.map _ (0 : PiTensorProduct K (fun _ : Fin d => PUnit)) = X.t
    rw [map_zero, hX]

private lemma toQ_ne_zero_iff {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    (X : MME.TensorObj K d) : MME.TensorQ.toQ X ≠ 0 ↔ X.t ≠ 0 :=
  not_congr (toQ_eq_zero_iff hd X)

private lemma oneObj_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d) :
    (MME.TensorObj.oneObj : MME.TensorObj K d).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd]
  intro h
  have h10 : (MME.TensorQ.tensorStrassen K d hd).le 1 0 := by
    rw [show (1 : MME.TensorQ K d) = MME.TensorQ.toQ MME.TensorObj.oneObj from rfl, h]
    exact (MME.TensorQ.tensorStrassen K d hd).le_refl 0
  exact MME.StrassenPreorder.not_le_one_zero (MME.TensorQ.tensorStrassen K d hd) h10

private lemma diagObj_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d) {q : ℕ} (hq : 0 < q) :
    (MME.TensorObj.diagObj K d q).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd]
  intro h
  have h1q : (MME.TensorQ.tensorStrassen K d hd).le (1 : ℕ) (q : ℕ) :=
    ((MME.TensorQ.tensorStrassen K d hd).nat_order_embedding 1 q).mpr hq
  rw [Nat.cast_one] at h1q
  have hq0 : ((q : ℕ) : MME.TensorQ K d) = 0 := h
  rw [hq0] at h1q
  exact MME.StrassenPreorder.not_le_one_zero (MME.TensorQ.tensorStrassen K d hd) h1q

private lemma kron_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    (MME.TensorObj.kron X Y).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd, ← MME.TensorQ.toQ_mul]
  let _ := (MME.TensorQ.tensorStrassen K d hd).toNoZeroDivisors
  exact mul_ne_zero ((toQ_ne_zero_iff hd X).mpr hX) ((toQ_ne_zero_iff hd Y).mpr hY)

private lemma kronPow_toQ {K : Type} [Field K] {d : ℕ} (X : MME.TensorObj K d) (n : ℕ) :
    MME.TensorQ.toQ (kronPow X n) = (MME.TensorQ.toQ X) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [kronPow, ← MME.TensorQ.toQ_mul, ih, pow_succ]

private lemma kronPow_t_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d)
    {X : MME.TensorObj K d} (hX : X.t ≠ 0) (n : ℕ) :
    (kronPow X n).t ≠ 0 := by
  rw [← toQ_ne_zero_iff hd, kronPow_toQ]
  exact MME.StrassenPreorder.pow_ne_zero (MME.TensorQ.tensorStrassen K d hd) n
    ((toQ_ne_zero_iff hd X).mpr hX)

private lemma foldl_kron_toQ {K : Type} [Field K] {d k : ℕ}
    (f : Fin k → MME.TensorObj K d) :
    MME.TensorQ.toQ
      (Fin.foldl k (fun acc r => MME.TensorObj.kron acc (f r)) MME.TensorObj.oneObj) =
    ∏ r : Fin k, MME.TensorQ.toQ (f r) := by
  induction k with
  | zero => simp [Fin.foldl_zero]
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.prod_univ_castSucc, ← MME.TensorQ.toQ_mul, ih]

private lemma foldl_kron_t_ne_zero {K : Type} [Field K] {d k : ℕ} (hd : 1 < d)
    {f : Fin k → MME.TensorObj K d} (hf : ∀ r, (f r).t ≠ 0) :
    (Fin.foldl k (fun acc r => MME.TensorObj.kron acc (f r)) MME.TensorObj.oneObj).t ≠ 0 := by
  induction k with
  | zero =>
    rw [Fin.foldl_zero]
    exact oneObj_t_ne_zero hd
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    exact kron_t_ne_zero hd (ih fun r => hf r.castSucc) (hf (Fin.last k))

private lemma bigAdd_toQ {K : Type} [Field K] {d k : ℕ}
    (f : Fin k → MME.TensorObj K d) :
    MME.TensorQ.toQ (MME.TensorObj.bigAdd f) = ∑ r : Fin k, MME.TensorQ.toQ (f r) := by
  induction k with
  | zero => simp [MME.TensorObj.bigAdd]
  | succ k ih =>
    cases k with
    | zero => simp [MME.TensorObj.bigAdd]
    | succ k =>
      change MME.TensorQ.toQ (MME.TensorObj.add (f 0) (MME.TensorObj.bigAdd (fun i => f i.succ))) = _
      rw [← MME.TensorQ.toQ_add, ih (fun i => f i.succ)]
      exact (Fin.sum_univ_succ (fun r => MME.TensorQ.toQ (f r))).symm

private lemma price_eval_congr_toQ {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) {X Y : MME.TensorObj K d}
    (h : MME.TensorQ.toQ X = MME.TensorQ.toQ Y) : P.eval X = P.eval Y := by
  cases P with
  | none => rfl
  | some H => simp only [Price.eval, h]

private lemma price_eq_none_of_scale_eq_zero {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    {P : Price K d hd} (h : P.scale = 0) : P = none := by
  cases P with
  | none => rfl
  | some H => exact absurd h (ne_of_gt H.scale_pos)

private lemma spectrumPoint_ge_one {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K d) (MME.TensorQ.tensorStrassen K d hd))
    {a : MME.TensorQ K d} (ha : a ≠ 0) : (1 : ℝ) ≤ φ a := by
  rcases (MME.TensorQ.tensorStrassen K d hd).lower_archimedean a with h0 | h1
  · exact absurd h0 ha
  · have := φ.monotone' h1; rwa [map_one] at this

private lemma scalePrice_eval_le_iff {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (H : ScalePrice K d hd) {X : MME.TensorObj K d} (hX : X.t ≠ 0) (r : ℝ) :
    Price.eval (some H) X ≤ r ↔ H.point (MME.TensorQ.toQ X) ≤ Real.exp (r / H.scale) := by
  have hpos : 0 < H.point (MME.TensorQ.toQ X) :=
    lt_of_lt_of_le zero_lt_one (spectrumPoint_ge_one H.point ((toQ_ne_zero_iff hd X).mpr hX))
  have hD : 0 < H.scale := H.scale_pos
  simp only [Price.eval]
  rw [← Real.log_le_iff_le_exp hpos, le_div_iff₀' hD]

private lemma scalePrice_eval_eq_iff {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (H : ScalePrice K d hd) {X : MME.TensorObj K d} (hX : X.t ≠ 0) (r : ℝ) :
    Price.eval (some H) X = r ↔ H.point (MME.TensorQ.toQ X) = Real.exp (r / H.scale) := by
  have hpos : 0 < H.point (MME.TensorQ.toQ X) :=
    lt_of_lt_of_le zero_lt_one (spectrumPoint_ge_one H.point ((toQ_ne_zero_iff hd X).mpr hX))
  have hD : 0 < H.scale := H.scale_pos
  simp only [Price.eval]
  constructor
  · intro h
    have hlog : Real.log (H.point (MME.TensorQ.toQ X)) = r / H.scale := by
      rw [eq_div_iff (ne_of_gt hD), mul_comm]; exact h
    rw [← hlog, Real.exp_log hpos]
  · intro h
    rw [h, Real.log_exp, mul_div_cancel₀ _ (ne_of_gt hD)]

private lemma price_eval_nonneg {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) {X : MME.TensorObj K d} (hX : X.t ≠ 0) : 0 ≤ P.eval X := by
  cases P with
  | none => exact le_rfl
  | some H =>
    exact mul_nonneg (le_of_lt H.scale_pos)
      (Real.log_nonneg (spectrumPoint_ge_one H.point ((toQ_ne_zero_iff hd X).mpr hX)))

private lemma price_eval_mono {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) {X Y : MME.TensorObj K d}
    (hXY : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) : P.eval X ≤ P.eval Y := by
  cases P with
  | none => exact le_rfl
  | some H =>
    have hpos : 0 < H.point (MME.TensorQ.toQ X) :=
      lt_of_lt_of_le zero_lt_one (spectrumPoint_ge_one H.point ((toQ_ne_zero_iff hd X).mpr hX))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (H.point.monotone' hXY)) (le_of_lt H.scale_pos)

private lemma price_eval_kron {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.eval (MME.TensorObj.kron X Y) = P.eval X + P.eval Y := by
  cases P with
  | none => simp [Price.eval]
  | some H =>
    have hXpos : 0 < H.point (MME.TensorQ.toQ X) :=
      lt_of_lt_of_le zero_lt_one (spectrumPoint_ge_one H.point ((toQ_ne_zero_iff hd X).mpr hX))
    have hYpos : 0 < H.point (MME.TensorQ.toQ Y) :=
      lt_of_lt_of_le zero_lt_one (spectrumPoint_ge_one H.point ((toQ_ne_zero_iff hd Y).mpr hY))
    simp only [Price.eval, ← MME.TensorQ.toQ_mul, map_mul,
      Real.log_mul (ne_of_gt hXpos) (ne_of_gt hYpos)]
    ring

private lemma price_eval_kronPow {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (X : MME.TensorObj K d) (n : ℕ) :
    P.eval (kronPow X n) = (n : ℝ) * P.eval X := by
  cases P with
  | none => simp [Price.eval]
  | some H =>
    simp only [Price.eval, kronPow_toQ, map_pow, Real.log_pow]
    ring

private lemma price_eval_diagObj {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (P : Price K d hd) (q : ℕ) :
    P.eval (MME.TensorObj.diagObj K d q) = P.scale * Real.log (q : ℝ) := by
  cases P with
  | none => simp [Price.eval, Price.scale]
  | some H => simp only [Price.eval, Price.scale, toQ_diagObj, map_natCast]

private lemma scalePrice_eval_add {K : Type} [Field K] {d : ℕ} {hd : 1 < d}
    (H : ScalePrice K d hd) {X Y : MME.TensorObj K d} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    Price.eval (some H) (MME.TensorObj.add X Y) =
      H.scale * Real.log (Real.exp (Price.eval (some H) X / H.scale) +
        Real.exp (Price.eval (some H) Y / H.scale)) := by
  have hXpos : 0 < H.point (MME.TensorQ.toQ X) :=
    lt_of_lt_of_le zero_lt_one (spectrumPoint_ge_one H.point ((toQ_ne_zero_iff hd X).mpr hX))
  have hYpos : 0 < H.point (MME.TensorQ.toQ Y) :=
    lt_of_lt_of_le zero_lt_one (spectrumPoint_ge_one H.point ((toQ_ne_zero_iff hd Y).mpr hY))
  simp only [Price.eval, ← MME.TensorQ.toQ_add, map_add,
    mul_div_cancel_left₀ _ (ne_of_gt H.scale_pos), Real.exp_log hXpos, Real.exp_log hYpos]

private lemma interchange_tprod {K : Type} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (v : ∀ i, V i) (w : ∀ i, W i) :
    MME.interchange (tprod K v) (tprod K w) = tprod K (fun i => v i ⊗ₜ[K] w i) := by
  show (MME.interchange (tprod K v)) (tprod K w) = _
  unfold MME.interchange
  rw [PiTensorProduct.lift.tprod]
  show (PiTensorProduct.lift (MME.interchangeInner v)) (tprod K w) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

/-! ### Typed linear-map wrappers avoiding transparency friction -/

private noncomputable def relabelLift {K : Type} [Field K] {d₁ d₂ : ℕ}
    (f : Fin d₁ → Fin d₂) (X : MME.TensorObj K d₁) :
    PiTensorProduct K X.V →ₗ[K] PiTensorProduct K (relabelObj K f X).V :=
  PiTensorProduct.lift (relabelMultilinear K f X)

private noncomputable def closureLift {K : Type} [Field K] {d m : ℕ}
    (X : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K) :
    PiTensorProduct K X.V →ₗ[K] PiTensorProduct K (applyClosure X ξ).V :=
  PiTensorProduct.lift (closureMultilinear X ξ)

private noncomputable def kronInter {K : Type} [Field K] {d : ℕ}
    (X Y : MME.TensorObj K d) :
    PiTensorProduct K X.V →ₗ[K] PiTensorProduct K Y.V →ₗ[K]
      PiTensorProduct K (MME.TensorObj.kron X Y).V :=
  MME.interchange

private noncomputable def addInl {K : Type} [Field K] {d : ℕ}
    (X Y : MME.TensorObj K d) :
    PiTensorProduct K X.V →ₗ[K] PiTensorProduct K (MME.TensorObj.add X Y).V :=
  PiTensorProduct.map (fun s => LinearMap.inl K (X.V s) (Y.V s))

private noncomputable def addInr {K : Type} [Field K] {d : ℕ}
    (X Y : MME.TensorObj K d) :
    PiTensorProduct K Y.V →ₗ[K] PiTensorProduct K (MME.TensorObj.add X Y).V :=
  PiTensorProduct.map (fun s => LinearMap.inr K (X.V s) (Y.V s))

private lemma relabelLift_tprod {K : Type} [Field K] {d₁ d₂ : ℕ}
    (f : Fin d₁ → Fin d₂) (X : MME.TensorObj K d₁) (v : ∀ i, X.V i) :
    relabelLift f X (tprod K v) =
      tprod K (s := (relabelObj K f X).V) (fun j : Fin d₂ =>
        @id ((relabelObj K f X).V j)
          (tprod K (s := fun i : { i : Fin d₁ // f i = j } => X.V i.1) (fun i => v i.1))) :=
  PiTensorProduct.lift.tprod v

private lemma closureLift_tprod {K : Type} [Field K] {d m : ℕ}
    (X : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K) (v : ∀ s, X.V s) :
    closureLift X ξ (tprod K v) =
      (∏ r : Fin m, ξ r (v (Fin.natAdd d r))) •
        tprod K (s := (applyClosure X ξ).V) (fun i => @id ((applyClosure X ξ).V i) (v (Fin.castAdd m i))) :=
  PiTensorProduct.lift.tprod v

private lemma kronInter_tprod {K : Type} [Field K] {d : ℕ}
    (X Y : MME.TensorObj K d) (v : ∀ i, X.V i) (w : ∀ i, Y.V i) :
    kronInter X Y (tprod K v) (tprod K w) =
      tprod K (s := (MME.TensorObj.kron X Y).V)
        (fun i => @id ((MME.TensorObj.kron X Y).V i) (v i ⊗ₜ[K] w i)) :=
  interchange_tprod v w

private lemma addInl_tprod {K : Type} [Field K] {d : ℕ}
    (X Y : MME.TensorObj K d) (v : ∀ i, X.V i) :
    addInl X Y (tprod K v) =
      tprod K (s := (MME.TensorObj.add X Y).V)
        (fun i => @id ((MME.TensorObj.add X Y).V i) (v i, (0 : Y.V i))) :=
  PiTensorProduct.map_tprod (fun s => LinearMap.inl K (X.V s) (Y.V s)) v

private lemma addInr_tprod {K : Type} [Field K] {d : ℕ}
    (X Y : MME.TensorObj K d) (w : ∀ i, Y.V i) :
    addInr X Y (tprod K w) =
      tprod K (s := (MME.TensorObj.add X Y).V)
        (fun i => @id ((MME.TensorObj.add X Y).V i) ((0 : X.V i), w i)) :=
  PiTensorProduct.map_tprod (fun s => LinearMap.inr K (X.V s) (Y.V s)) w

/-- Every nonzero tensor on `d + m` sites admits a closure on the last `m` sites with nonzero output. -/
private lemma exists_closure_ne_zero {K : Type} [Field K] {d m : ℕ}
    (X : MME.TensorObj K (d + m)) (hX : X.t ≠ 0) :
    ∃ ξ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K, (applyClosure X ξ).t ≠ 0 := by
  let κ : Fin (d + m) → Type := fun s => Module.Free.ChooseBasisIndex K (X.V s)
  let b : ∀ s : Fin (d + m), Module.Basis (κ s) K (X.V s) := fun s => Module.Free.chooseBasis K (X.V s)
  let B := Basis.piTensorProduct b
  have hne : B.repr X.t ≠ 0 := fun h => hX (by
    have := B.sum_repr X.t; rw [h] at this; simpa using this.symm)
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp hne
  rw [Finsupp.coe_zero, Pi.zero_apply] at hp
  let ξ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K :=
    fun r => (b (Fin.natAdd d r)).coord (p (Fin.natAdd d r))
  refine ⟨ξ, ?_⟩
  let coordF : ∀ i : Fin d, (applyClosure X ξ).V i →ₗ[K] K :=
    fun i => (b (Fin.castAdd m i)).coord (p (Fin.castAdd m i))
  let L : PiTensorProduct K (applyClosure X ξ).V →ₗ[K] K :=
    (constantBaseRingEquiv (Fin d) K).toLinearMap ∘ₗ PiTensorProduct.map coordF
  have hcomp : L ∘ₗ closureLift X ξ = B.coord p := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, closureLift_tprod,
      map_smul, L, PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply,
      constantBaseRingEquiv_tprod, smul_eq_mul, Module.Basis.coord_apply]
    rw [Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_add, mul_comm]
    rfl
  intro h0
  have hval := LinearMap.congr_fun hcomp X.t
  simp only [LinearMap.coe_comp, Function.comp_apply, Module.Basis.coord_apply] at hval
  change L (applyClosure X ξ).t = B.repr X.t p at hval
  rw [h0, map_zero] at hval
  exact hp hval.symm

/-- Closures are functorial under restriction. -/
private lemma applyClosure_restrict {K : Type} [Field K] {d m : ℕ}
    {X Y : MME.TensorObj K (d + m)} (h : MME.TensorObj.Restrict X Y)
    (ξ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K) :
    ∃ ξ' : ∀ r : Fin m, Y.V (Fin.natAdd d r) →ₗ[K] K,
      MME.TensorObj.Restrict (applyClosure X ξ) (applyClosure Y ξ') := by
  obtain ⟨f, hf⟩ := h
  let ξ' : ∀ r : Fin m, Y.V (Fin.natAdd d r) →ₗ[K] K := fun r => ξ r ∘ₗ f (Fin.natAdd d r)
  let f' : ∀ i : Fin d, (applyClosure Y ξ').V i →ₗ[K] (applyClosure X ξ).V i :=
    fun i => f (Fin.castAdd m i)
  refine ⟨ξ', f', ?_⟩
  show PiTensorProduct.map f' (closureLift Y ξ' Y.t) = closureLift X ξ X.t
  rw [← hf]
  have hcomp : PiTensorProduct.map f' ∘ₗ closureLift Y ξ' =
      closureLift X ξ ∘ₗ PiTensorProduct.map f := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, closureLift_tprod, map_smul]
    rfl
  exact LinearMap.congr_fun hcomp Y.t

/-- Applying a closure on the last `m` sites and embedding back into `d + m` sites restricts to `X`. -/
private lemma restrict_relabel_applyClosure {K : Type} [Field K] {d m : ℕ}
    (X : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K) :
    MME.TensorObj.Restrict (relabelObj K (Fin.castAdd m) (applyClosure X ξ)) X := by
  let Y := applyClosure X ξ
  let fiber (s : Fin (d + m)) := { i : Fin d // Fin.castAdd m i = s }
  have hsub : ∀ s : Fin (d + m), Subsingleton (fiber s) := fun s =>
    ⟨fun a b => Subtype.ext (Fin.castAdd_injective d m (a.2.trans b.2.symm))⟩
  let gL (i₀ : Fin d) : X.V (Fin.castAdd m i₀) →ₗ[K] (relabelObj K (Fin.castAdd m) Y).V (Fin.castAdd m i₀) :=
    haveI : Subsingleton (fiber (Fin.castAdd m i₀)) := hsub _
    (PiTensorProduct.subsingletonEquiv (R := K) (s := fun i : fiber (Fin.castAdd m i₀) => Y.V i.1)
      ⟨i₀, rfl⟩).symm.toLinearMap
  let gR (r₀ : Fin m) : X.V (Fin.natAdd d r₀) →ₗ[K] (relabelObj K (Fin.castAdd m) Y).V (Fin.natAdd d r₀) :=
    have hempty : IsEmpty (fiber (Fin.natAdd d r₀)) := ⟨fun ⟨i, hi⟩ => by
      have := congrArg Fin.val hi; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega⟩
    LinearMap.smulRight (ξ r₀)
      (tprod K (s := fun i : fiber (Fin.natAdd d r₀) => Y.V i.1) (fun i => hempty.elim i))
  let g : ∀ s : Fin (d + m), X.V s →ₗ[K] (relabelObj K (Fin.castAdd m) Y).V s :=
    Fin.addCases (m := d) (n := m) gL gR
  refine ⟨g, ?_⟩
  show PiTensorProduct.map g X.t = relabelLift (Fin.castAdd m) Y (closureLift X ξ X.t)
  have hcomp : PiTensorProduct.map g = relabelLift (Fin.castAdd m) Y ∘ₗ closureLift X ξ := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod]
    rw [closureLift_tprod, map_smul, relabelLift_tprod]
    let sc : Fin (d + m) → K :=
      Fin.addCases (m := d) (n := m) (fun _ => (1 : K)) (fun r => ξ r (v (Fin.natAdd d r)))
    let w : ∀ s : Fin (d + m), (relabelObj K (Fin.castAdd m) Y).V s :=
      fun s => tprod K (s := fun i : fiber s => Y.V i.1) (fun i => v (Fin.castAdd m i.1))
    have hgv : (fun s : Fin (d + m) => g s (v s)) = fun s => sc s • w s := by
      funext s
      refine Fin.addCases (m := d) (n := m) ?_ ?_ s
      · intro i₀
        have hg_l : g (Fin.castAdd m i₀) = gL i₀ := Fin.addCases_left i₀
        have hc_l : sc (Fin.castAdd m i₀) = 1 := Fin.addCases_left i₀
        rw [hg_l, hc_l, one_smul]
        have : Subsingleton (fiber (Fin.castAdd m i₀)) := hsub _
        apply (PiTensorProduct.subsingletonEquiv (R := K)
          (s := fun i : fiber (Fin.castAdd m i₀) => Y.V i.1) ⟨i₀, rfl⟩).injective
        exact (LinearEquiv.apply_symm_apply
          (PiTensorProduct.subsingletonEquiv (R := K)
            (s := fun i : fiber (Fin.castAdd m i₀) => Y.V i.1) ⟨i₀, rfl⟩)
          (v (Fin.castAdd m i₀))).trans
          (PiTensorProduct.subsingletonEquiv_apply_tprod (R := K)
            (s := fun i : fiber (Fin.castAdd m i₀) => Y.V i.1) ⟨i₀, rfl⟩
            (fun i => v (Fin.castAdd m i.1))).symm
      · intro r₀
        have hg_r : g (Fin.natAdd d r₀) = gR r₀ := Fin.addCases_right r₀
        have hc_r : sc (Fin.natAdd d r₀) = ξ r₀ (v (Fin.natAdd d r₀)) := Fin.addCases_right r₀
        rw [hg_r, hc_r]
        show ξ r₀ (v (Fin.natAdd d r₀)) •
            tprod K (s := fun i : fiber (Fin.natAdd d r₀) => Y.V i.1) _ =
          ξ r₀ (v (Fin.natAdd d r₀)) •
            tprod K (s := fun i : fiber (Fin.natAdd d r₀) => Y.V i.1) _
        congr 2
        funext ⟨i, hi⟩
        have := congrArg Fin.val hi; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
    have hprod_c : ∏ s : Fin (d + m), sc s = ∏ r : Fin m, ξ r (v (Fin.natAdd d r)) := by
      rw [Fin.prod_univ_add]; simp [sc]
    rw [hgv, MultilinearMap.map_smul_univ, hprod_c]
    rfl
  exact LinearMap.congr_fun hcomp X.t

/-- Closure of a Kronecker product via tensor-product functionals. -/
private lemma applyClosure_kron {K : Type} [Field K] {d m : ℕ}
    (X Y : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K)
    (η : ∀ r : Fin m, Y.V (Fin.natAdd d r) →ₗ[K] K) :
    ∃ ζ : ∀ r : Fin m, (MME.TensorObj.kron X Y).V (Fin.natAdd d r) →ₗ[K] K,
      MME.TensorObj.Isomorphic
        (applyClosure (MME.TensorObj.kron X Y) ζ)
        (MME.TensorObj.kron (applyClosure X ξ) (applyClosure Y η)) := by
  let bζ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] Y.V (Fin.natAdd d r) →ₗ[K] K := fun r =>
    { toFun := fun x => ξ r x • η r
      map_add' := fun x₁ x₂ => by ext y; simp [add_mul]
      map_smul' := fun c x => by ext y; simp [mul_assoc] }
  let ζ : ∀ r : Fin m, (MME.TensorObj.kron X Y).V (Fin.natAdd d r) →ₗ[K] K :=
    fun r => TensorProduct.lift (bζ r)
  refine ⟨ζ, ?_⟩
  have hgen : ∀ (tx : PiTensorProduct K X.V) (ty : PiTensorProduct K Y.V),
      closureLift (MME.TensorObj.kron X Y) ζ (kronInter X Y tx ty) =
        kronInter (applyClosure X ξ) (applyClosure Y η)
          (closureLift X ξ tx) (closureLift Y η ty) := by
    intro tx ty
    induction tx using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      induction ty using PiTensorProduct.induction_on with
      | smul_tprod c' w =>
        simp only [map_smul, LinearMap.smul_apply]
        congr 2
        rw [kronInter_tprod, closureLift_tprod, closureLift_tprod, closureLift_tprod,
          map_smul, map_smul, LinearMap.smul_apply, kronInter_tprod, smul_smul]
        congr 1
        rw [mul_comm, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        change TensorProduct.lift (bζ r) (v (Fin.natAdd d r) ⊗ₜ[K] w (Fin.natAdd d r)) = _
        exact TensorProduct.lift.tmul (v (Fin.natAdd d r)) (w (Fin.natAdd d r))
      | add y₁ y₂ ih1 ih2 =>
        rw [map_add, map_add, map_add, map_add, ih1, ih2]
        rfl
    | add x₁ x₂ ih1 ih2 =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, ih1, ih2]
      rfl
  exact iso_of_equivs (fun _ => LinearEquiv.refl K _)
    (by
      change PiTensorProduct.map (fun _ => LinearMap.id) _ = _
      rw [PiTensorProduct.map_id]; exact hgen X.t Y.t)

/-- Iterated closure of a Kronecker power `kronPow X n`. -/
private lemma applyClosure_kronPow {K : Type} [Field K] {d m : ℕ}
    (X : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K)
    (n : ℕ) :
    ∃ ζ : ∀ r : Fin m, (kronPow X n).V (Fin.natAdd d r) →ₗ[K] K,
      MME.TensorObj.Isomorphic (applyClosure (kronPow X n) ζ) (kronPow (applyClosure X ξ) n) := by
  induction n with
  | zero =>
    let idξ : ∀ r : Fin m, (MME.TensorObj.oneObj : MME.TensorObj K (d + m)).V (Fin.natAdd d r) →ₗ[K] K :=
      fun _ => LinearMap.id
    refine ⟨idξ, ?_⟩
    have ht : (applyClosure (MME.TensorObj.oneObj : MME.TensorObj K (d + m)) idξ).t =
        (MME.TensorObj.oneObj : MME.TensorObj K d).t := by
      show closureLift (MME.TensorObj.oneObj : MME.TensorObj K (d + m)) idξ
          (tprod K (s := (MME.TensorObj.oneObj : MME.TensorObj K (d + m)).V)
            (fun i => @id ((MME.TensorObj.oneObj : MME.TensorObj K (d + m)).V i) (1 : K))) =
        tprod K (fun _ => (1 : K))
      rw [closureLift_tprod]
      have h1 : (∏ r : Fin m, idξ r (@id ((MME.TensorObj.oneObj : MME.TensorObj K (d + m)).V (Fin.natAdd d r)) (1 : K))) = 1 :=
        Finset.prod_eq_one fun _ _ => rfl
      rw [h1, one_smul]
      rfl
    exact iso_of_equivs (fun _ => LinearEquiv.refl K _)
      (by
        change PiTensorProduct.map (fun _ => LinearMap.id) _ = _
        rw [PiTensorProduct.map_id]; exact ht)
  | succ n ih =>
    obtain ⟨ζn, hζn⟩ := ih
    obtain ⟨ζ, hζ⟩ := applyClosure_kron (kronPow X n) X ζn ξ
    refine ⟨ζ, ?_⟩
    exact hζ.trans (MME.TensorQ.mul_respects_iso hζn (MME.TensorObj.Isomorphic.refl _))

/-- A closure applied to a direct sum `add X Y` splits as `add (applyClosure X ξ₁) (applyClosure Y ξ₂)`. -/
private lemma applyClosure_add {K : Type} [Field K] {d m : ℕ}
    (X Y : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, (MME.TensorObj.add X Y).V (Fin.natAdd d r) →ₗ[K] K) :
    ∃ (ξ₁ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K)
      (ξ₂ : ∀ r : Fin m, Y.V (Fin.natAdd d r) →ₗ[K] K),
      MME.TensorObj.Isomorphic
        (applyClosure (MME.TensorObj.add X Y) ξ)
        (MME.TensorObj.add (applyClosure X ξ₁) (applyClosure Y ξ₂)) := by
  let ξ₁ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K :=
    fun r => ξ r ∘ₗ LinearMap.inl K (X.V (Fin.natAdd d r)) (Y.V (Fin.natAdd d r))
  let ξ₂ : ∀ r : Fin m, Y.V (Fin.natAdd d r) →ₗ[K] K :=
    fun r => ξ r ∘ₗ LinearMap.inr K (X.V (Fin.natAdd d r)) (Y.V (Fin.natAdd d r))
  refine ⟨ξ₁, ξ₂, ?_⟩
  have hL1 : closureLift (MME.TensorObj.add X Y) ξ ∘ₗ addInl X Y =
      addInl (applyClosure X ξ₁) (applyClosure Y ξ₂) ∘ₗ closureLift X ξ₁ := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    change closureLift (MME.TensorObj.add X Y) ξ (addInl X Y (tprod K v)) =
      addInl (applyClosure X ξ₁) (applyClosure Y ξ₂) (closureLift X ξ₁ (tprod K v))
    rw [addInl_tprod, closureLift_tprod, closureLift_tprod, map_smul, addInl_tprod]
    rfl
  have hL2 : closureLift (MME.TensorObj.add X Y) ξ ∘ₗ addInr X Y =
      addInr (applyClosure X ξ₁) (applyClosure Y ξ₂) ∘ₗ closureLift Y ξ₂ := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    change closureLift (MME.TensorObj.add X Y) ξ (addInr X Y (tprod K v)) =
      addInr (applyClosure X ξ₁) (applyClosure Y ξ₂) (closureLift Y ξ₂ (tprod K v))
    rw [addInr_tprod, closureLift_tprod, closureLift_tprod, map_smul, addInr_tprod]
    rfl
  have ht : (applyClosure (MME.TensorObj.add X Y) ξ).t =
      (MME.TensorObj.add (applyClosure X ξ₁) (applyClosure Y ξ₂)).t := by
    show closureLift (MME.TensorObj.add X Y) ξ (addInl X Y X.t + addInr X Y Y.t) =
      addInl (applyClosure X ξ₁) (applyClosure Y ξ₂) (closureLift X ξ₁ X.t) +
      addInr (applyClosure X ξ₁) (applyClosure Y ξ₂) (closureLift Y ξ₂ Y.t)
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, hL1, hL2]; rfl
  exact iso_of_equivs (fun _ => LinearEquiv.refl K _)
    (by
      change PiTensorProduct.map (fun _ => LinearMap.id) _ = _
      rw [PiTensorProduct.map_id]; exact ht)

/-- Any closure of `diagObj K (d + m) q` restricts to `diagObj K d q`. -/
private lemma applyClosure_diagObj_restrict {K : Type} [Field K] {d m : ℕ} (hd : 1 < d) (q : ℕ)
    (ξ : ∀ r : Fin m, (MME.TensorObj.diagObj K (d + m) q).V (Fin.natAdd d r) →ₗ[K] K) :
    MME.TensorObj.Restrict (applyClosure (MME.TensorObj.diagObj K (d + m) q) ξ)
      (MME.TensorObj.diagObj K d q) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let scaleAt : Fin q → K := fun j => ∏ r : Fin m, ξ r (Pi.single j (1 : K))
  let diagMap : (Fin q → K) →ₗ[K] (Fin q → K) :=
    { toFun := fun v j => scaleAt j * v j
      map_add' := fun u v => by ext j; simp [mul_add]
      map_smul' := fun c v => by ext j; simp; ring }
  let f : ∀ i : Fin d, (MME.TensorObj.diagObj K d q).V i →ₗ[K]
      (applyClosure (MME.TensorObj.diagObj K (d + m) q) ξ).V i :=
    fun i => if i = i₀ then diagMap else LinearMap.id
  refine ⟨f, ?_⟩
  show PiTensorProduct.map f
      (∑ j : Fin q, tprod K (s := (MME.TensorObj.diagObj K d q).V)
        (fun i => @id ((MME.TensorObj.diagObj K d q).V i) (Pi.single j (1 : K)))) =
    closureLift (MME.TensorObj.diagObj K (d + m) q) ξ
      (∑ j : Fin q, tprod K (s := (MME.TensorObj.diagObj K (d + m) q).V)
        (fun i => @id ((MME.TensorObj.diagObj K (d + m) q).V i) (Pi.single j (1 : K))))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiTensorProduct.map_tprod, closureLift_tprod]
  let e_j (i : Fin d) : (applyClosure (MME.TensorObj.diagObj K (d + m) q) ξ).V i :=
    @id ((applyClosure (MME.TensorObj.diagObj K (d + m) q) ξ).V i) (Pi.single j (1 : K))
  have hf_eq : (fun i : Fin d => f i (@id ((MME.TensorObj.diagObj K d q).V i) (Pi.single j (1 : K)))) =
      Function.update e_j i₀ (scaleAt j • e_j i₀) := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self]
      change (diagMap (Pi.single j (1 : K)) : Fin q → K) = scaleAt j • (Pi.single j (1 : K) : Fin q → K)
      ext k
      simp only [diagMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne hkj]
    · rw [Function.update_of_ne hi]
      change (if i = i₀ then diagMap else LinearMap.id) (Pi.single j (1 : K)) = Pi.single j (1 : K)
      simp [hi]
  rw [hf_eq, MultilinearMap.map_update_smul, Function.update_eq_self]
  rfl

/-- The all-ones closure sends `diagObj K (d + m) q` to an object isomorphic to `diagObj K d q`. -/
private lemma exists_closure_diagObj_iso {K : Type} [Field K] {d m : ℕ} (q : ℕ) :
    ∃ ξ : ∀ r : Fin m, (MME.TensorObj.diagObj K (d + m) q).V (Fin.natAdd d r) →ₗ[K] K,
      MME.TensorObj.Isomorphic
        (applyClosure (MME.TensorObj.diagObj K (d + m) q) ξ)
        (MME.TensorObj.diagObj K d q) := by
  let sumLin : (Fin q → K) →ₗ[K] K :=
    { toFun := fun v => ∑ j : Fin q, v j
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  let ξ : ∀ r : Fin m, (MME.TensorObj.diagObj K (d + m) q).V (Fin.natAdd d r) →ₗ[K] K :=
    fun _ => sumLin
  refine ⟨ξ, ?_⟩
  have ht : (applyClosure (MME.TensorObj.diagObj K (d + m) q) ξ).t =
      (MME.TensorObj.diagObj K d q).t := by
    show closureLift (MME.TensorObj.diagObj K (d + m) q) ξ
        (∑ j : Fin q, tprod K (s := (MME.TensorObj.diagObj K (d + m) q).V)
          (fun i => @id ((MME.TensorObj.diagObj K (d + m) q).V i) (Pi.single j (1 : K)))) =
      ∑ j : Fin q, tprod K (s := (MME.TensorObj.diagObj K d q).V)
        (fun i => @id ((MME.TensorObj.diagObj K d q).V i) (Pi.single j (1 : K)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [closureLift_tprod]
    have hprod : (∏ r : Fin m, ξ r (@id ((MME.TensorObj.diagObj K (d + m) q).V (Fin.natAdd d r))
        (Pi.single j (1 : K)))) = 1 :=
      Finset.prod_eq_one fun _ _ => by
        change sumLin (Pi.single j (1 : K)) = 1
        simp [sumLin]
    rw [hprod, one_smul]
    rfl
  exact iso_of_equivs (fun _ => LinearEquiv.refl K _)
    (by
      change PiTensorProduct.map (fun _ => LinearMap.id) _ = _
      rw [PiTensorProduct.map_id]; exact ht)

/-- `relabelObj` along an injective map commutes with `kron` up to isomorphism. -/
private lemma relabel_kron_iso_of_injective {K : Type} [Field K] {d₁ d₂ : ℕ}
    {f : Fin d₁ → Fin d₂} (hf : Function.Injective f)
    (X Y : MME.TensorObj K d₁) :
    MME.TensorObj.Isomorphic (relabelObj K f (MME.TensorObj.kron X Y))
      (MME.TensorObj.kron (relabelObj K f X) (relabelObj K f Y)) := by
  let fiber (j : Fin d₂) := { i : Fin d₁ // f i = j }
  have hsub : ∀ j : Fin d₂, Subsingleton (fiber j) := fun j =>
    ⟨fun a b => Subtype.ext (hf (a.2.trans b.2.symm))⟩
  let bwdRaw : ∀ j : Fin d₂,
      ((PiTensorProduct K fun i : fiber j => X.V i.1) ⊗[K]
       (PiTensorProduct K fun i : fiber j => Y.V i.1)) →ₗ[K]
      (PiTensorProduct K fun i : fiber j => X.V i.1 ⊗[K] Y.V i.1) := fun j =>
    TensorProduct.lift (MME.interchange (K := K)
      (V := fun i : fiber j => X.V i.1) (W := fun i : fiber j => Y.V i.1))
  let fwdRaw : ∀ j : Fin d₂,
      (PiTensorProduct K fun i : fiber j => X.V i.1 ⊗[K] Y.V i.1) →ₗ[K]
      ((PiTensorProduct K fun i : fiber j => X.V i.1) ⊗[K]
       (PiTensorProduct K fun i : fiber j => Y.V i.1)) := fun j =>
    if hne : Nonempty (fiber j) then
      haveI : Subsingleton (fiber j) := hsub j
      let i₀ := Classical.choice hne
      TensorProduct.map
        (PiTensorProduct.subsingletonEquiv (R := K) (s := fun i : fiber j => X.V i.1) i₀).symm.toLinearMap
        (PiTensorProduct.subsingletonEquiv (R := K) (s := fun i : fiber j => Y.V i.1) i₀).symm.toLinearMap ∘ₗ
      (PiTensorProduct.subsingletonEquiv (R := K) (s := fun i : fiber j => X.V i.1 ⊗[K] Y.V i.1) i₀).toLinearMap
    else
      haveI : IsEmpty (fiber j) := not_nonempty_iff.mp hne
      TensorProduct.map
        (PiTensorProduct.isEmptyEquiv (fiber j) (R := K) (s := fun i : fiber j => X.V i.1)).symm.toLinearMap
        (PiTensorProduct.isEmptyEquiv (fiber j) (R := K) (s := fun i : fiber j => Y.V i.1)).symm.toLinearMap ∘ₗ
      (TensorProduct.lid K K).symm.toLinearMap ∘ₗ
      (PiTensorProduct.isEmptyEquiv (fiber j) (R := K) (s := fun i : fiber j => X.V i.1 ⊗[K] Y.V i.1)).toLinearMap
  have hfwd_bwd : ∀ j : Fin d₂, fwdRaw j ∘ₗ bwdRaw j = LinearMap.id := fun j => by
    apply TensorProduct.ext'
    intro tx ty
    change fwdRaw j (bwdRaw j (tx ⊗ₜ[K] ty)) = tx ⊗ₜ[K] ty
    induction tx using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      induction ty using PiTensorProduct.induction_on with
      | smul_tprod c' w =>
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, map_smul,
          map_smul]
        congr 2
        change fwdRaw j (MME.interchange (tprod K v) (tprod K w)) = tprod K v ⊗ₜ[K] tprod K w
        rw [interchange_tprod]
        by_cases hne : Nonempty (fiber j)
        · have : Subsingleton (fiber j) := hsub j
          let i₀ := Classical.choice hne
          have hfwd_pos : fwdRaw j (tprod K (fun i : fiber j => v i ⊗ₜ[K] w i)) =
              (PiTensorProduct.subsingletonEquiv (R := K) (s := fun i : fiber j => X.V i.1) i₀).symm (v i₀) ⊗ₜ[K]
              (PiTensorProduct.subsingletonEquiv (R := K) (s := fun i : fiber j => Y.V i.1) i₀).symm (w i₀) := by
            simp only [fwdRaw, dif_pos hne, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              PiTensorProduct.subsingletonEquiv_apply_tprod, TensorProduct.map_tmul]
            rfl
          rw [hfwd_pos]
          congr 1
          · apply (PiTensorProduct.subsingletonEquiv (R := K) (s := fun i : fiber j => X.V i.1) i₀).injective
            rw [LinearEquiv.apply_symm_apply, PiTensorProduct.subsingletonEquiv_apply_tprod]
          · apply (PiTensorProduct.subsingletonEquiv (R := K) (s := fun i : fiber j => Y.V i.1) i₀).injective
            rw [LinearEquiv.apply_symm_apply, PiTensorProduct.subsingletonEquiv_apply_tprod]
        · have : IsEmpty (fiber j) := not_nonempty_iff.mp hne
          have hfwd_neg : fwdRaw j (tprod K (fun i : fiber j => v i ⊗ₜ[K] w i)) =
              (PiTensorProduct.isEmptyEquiv (fiber j) (R := K) (s := fun i : fiber j => X.V i.1)).symm 1 ⊗ₜ[K]
              (PiTensorProduct.isEmptyEquiv (fiber j) (R := K) (s := fun i : fiber j => Y.V i.1)).symm 1 := by
            simp only [fwdRaw, dif_neg hne, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.lid_symm_apply,
              TensorProduct.map_tmul]
          rw [hfwd_neg]
          congr 1
          · apply (PiTensorProduct.isEmptyEquiv (fiber j) (R := K) (s := fun i : fiber j => X.V i.1)).injective
            rw [LinearEquiv.apply_symm_apply, PiTensorProduct.isEmptyEquiv_apply_tprod]
          · apply (PiTensorProduct.isEmptyEquiv (fiber j) (R := K) (s := fun i : fiber j => Y.V i.1)).injective
            rw [LinearEquiv.apply_symm_apply, PiTensorProduct.isEmptyEquiv_apply_tprod]
      | add y₁ y₂ ih1 ih2 =>
        rw [TensorProduct.tmul_add, map_add, map_add, ih1, ih2]
    | add x₁ x₂ ih1 ih2 =>
      rw [TensorProduct.add_tmul, map_add, map_add, ih1, ih2]
  let bwd : ∀ j : Fin d₂,
      (MME.TensorObj.kron (relabelObj K f X) (relabelObj K f Y)).V j →ₗ[K]
      (relabelObj K f (MME.TensorObj.kron X Y)).V j := bwdRaw
  let fwd : ∀ j : Fin d₂,
      (relabelObj K f (MME.TensorObj.kron X Y)).V j →ₗ[K]
      (MME.TensorObj.kron (relabelObj K f X) (relabelObj K f Y)).V j := fwdRaw
  have hbwd_t : PiTensorProduct.map bwd
      (MME.TensorObj.kron (relabelObj K f X) (relabelObj K f Y)).t =
      (relabelObj K f (MME.TensorObj.kron X Y)).t := by
    have hgen : ∀ (tx : PiTensorProduct K X.V) (ty : PiTensorProduct K Y.V),
        PiTensorProduct.map bwd
          (kronInter (relabelObj K f X) (relabelObj K f Y)
            (relabelLift f X tx) (relabelLift f Y ty)) =
        relabelLift f (MME.TensorObj.kron X Y) (kronInter X Y tx ty) := by
      intro tx ty
      induction tx using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        induction ty using PiTensorProduct.induction_on with
        | smul_tprod c' w =>
          simp only [map_smul, LinearMap.smul_apply]
          congr 2
          rw [relabelLift_tprod, relabelLift_tprod, kronInter_tprod, PiTensorProduct.map_tprod,
            kronInter_tprod, relabelLift_tprod]
          congr 1; funext j
          change bwdRaw j ((tprod K fun i : fiber j => v i.1) ⊗ₜ[K] (tprod K fun i : fiber j => w i.1)) = _
          simp only [bwdRaw, TensorProduct.lift.tmul, interchange_tprod]
          rfl
        | add y₁ y₂ ih1 ih2 =>
          rw [map_add, map_add, map_add, map_add, map_add, ih1, ih2]
      | add x₁ x₂ ih1 ih2 =>
        rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply,
          map_add, ih1, ih2]
    exact hgen X.t Y.t
  exact (iso_of_maps bwd fwd hfwd_bwd hbwd_t).symm

/-- `relabelObj` sends `oneObj` to an object isomorphic to `oneObj`. -/
private lemma relabel_oneObj_iso_of_injective {K : Type} [Field K] {d₁ d₂ : ℕ}
    (f : Fin d₁ → Fin d₂) :
    MME.TensorObj.Isomorphic (relabelObj K f (MME.TensorObj.oneObj : MME.TensorObj K d₁))
      (MME.TensorObj.oneObj : MME.TensorObj K d₂) := by
  let fiber (j : Fin d₂) := { i : Fin d₁ // f i = j }
  let eqv : ∀ j : Fin d₂,
      (relabelObj K f (MME.TensorObj.oneObj : MME.TensorObj K d₁)).V j ≃ₗ[K]
        (MME.TensorObj.oneObj : MME.TensorObj K d₂).V j :=
    fun j => (constantBaseRingEquiv (fiber j) K).toLinearEquiv
  refine iso_of_equivs eqv ?_
  show PiTensorProduct.map (fun j => (eqv j).toLinearMap)
      (relabelLift f (MME.TensorObj.oneObj : MME.TensorObj K d₁)
        (tprod K (s := (MME.TensorObj.oneObj : MME.TensorObj K d₁).V)
          (fun i => @id ((MME.TensorObj.oneObj : MME.TensorObj K d₁).V i) (1 : K)))) =
    tprod K (fun _ => (1 : K))
  rw [relabelLift_tprod, PiTensorProduct.map_tprod]
  congr 1; funext j
  change (constantBaseRingEquiv (fiber j) K) (tprod K fun _ => (1 : K)) = 1
  simp [constantBaseRingEquiv_tprod]

/-- `relabelObj` along an injective map commutes with `kronPow` up to isomorphism. -/
private lemma relabel_kronPow_iso_of_injective {K : Type} [Field K] {d₁ d₂ : ℕ}
    {f : Fin d₁ → Fin d₂} (hf : Function.Injective f) (X : MME.TensorObj K d₁) (n : ℕ) :
    MME.TensorObj.Isomorphic (relabelObj K f (kronPow X n)) (kronPow (relabelObj K f X) n) := by
  induction n with
  | zero => exact relabel_oneObj_iso_of_injective f
  | succ n ih =>
    simp only [kronPow]
    exact (relabel_kron_iso_of_injective hf (kronPow X n) X).trans
      (MME.TensorQ.mul_respects_iso ih (MME.TensorObj.Isomorphic.refl _))

/-- The canonical closure on `relabelObj K (Fin.castAdd m) X` recovers `X` up to isomorphism. -/
private lemma exists_closure_relabel_castAdd_iso {K : Type} [Field K] {d m : ℕ}
    (X : MME.TensorObj K d) :
    let Z := relabelObj K (Fin.castAdd m) X
    ∃ ξ : ∀ r : Fin m, Z.V (Fin.natAdd d r) →ₗ[K] K,
      MME.TensorObj.Isomorphic (applyClosure Z ξ) X := by
  let Z := relabelObj K (Fin.castAdd m) X
  let fiber (s : Fin (d + m)) := { i : Fin d // Fin.castAdd m i = s }
  have hsub : ∀ i : Fin d, Subsingleton (fiber (Fin.castAdd m i)) := fun i =>
    ⟨fun a b => Subtype.ext (Fin.castAdd_injective d m (a.2.trans b.2.symm))⟩
  have hempty : ∀ r : Fin m, IsEmpty (fiber (Fin.natAdd d r)) := fun r =>
    ⟨fun ⟨i, hi⟩ => by
      have := congrArg Fin.val hi; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega⟩
  let ξ : ∀ r : Fin m, Z.V (Fin.natAdd d r) →ₗ[K] K := fun r =>
    haveI := hempty r
    (PiTensorProduct.isEmptyEquiv (fiber (Fin.natAdd d r)) (R := K)
      (s := fun i : fiber (Fin.natAdd d r) => X.V i.1)).toLinearMap
  let eqv : ∀ i : Fin d, (applyClosure Z ξ).V i ≃ₗ[K] X.V i := fun i =>
    haveI := hsub i
    PiTensorProduct.subsingletonEquiv (R := K)
      (s := fun j : fiber (Fin.castAdd m i) => X.V j.1) ⟨i, rfl⟩
  refine ⟨ξ, iso_of_equivs eqv ?_⟩
  show PiTensorProduct.map (fun i => (eqv i).toLinearMap)
      (closureLift Z ξ (relabelLift (Fin.castAdd m) X X.t)) = X.t
  have hcomp : PiTensorProduct.map (fun i => (eqv i).toLinearMap) ∘ₗ
      closureLift Z ξ ∘ₗ relabelLift (Fin.castAdd m) X = LinearMap.id := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [relabelLift_tprod, closureLift_tprod, map_smul, PiTensorProduct.map_tprod]
    have hprod : (∏ r : Fin m, ξ r (@id (Z.V (Fin.natAdd d r))
        (tprod K (fun j : fiber (Fin.natAdd d r) => v j.1)))) = 1 := by
      refine Finset.prod_eq_one fun r _ => ?_
      have : IsEmpty (fiber (Fin.natAdd d r)) := hempty r
      exact PiTensorProduct.isEmptyEquiv_apply_tprod _ _
    rw [hprod, one_smul]
    congr 1; funext i
    have : Subsingleton (fiber (Fin.castAdd m i)) := hsub i
    exact PiTensorProduct.subsingletonEquiv_apply_tprod (⟨i, rfl⟩ : fiber (Fin.castAdd m i)) _
  exact LinearMap.congr_fun hcomp X.t

/-- Any closure on `kron (relabelObj K (Fin.castAdd m) X) Y` factors as `kron X (applyClosure Y η)`. -/
private lemma applyClosure_kron_relabel_castAdd {K : Type} [Field K] {d m : ℕ}
    (X : MME.TensorObj K d) (Y : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, (MME.TensorObj.kron (relabelObj K (Fin.castAdd m) X) Y).V (Fin.natAdd d r) →ₗ[K] K) :
    ∃ η : ∀ r : Fin m, Y.V (Fin.natAdd d r) →ₗ[K] K,
      MME.TensorObj.Isomorphic
        (applyClosure (MME.TensorObj.kron (relabelObj K (Fin.castAdd m) X) Y) ξ)
        (MME.TensorObj.kron X (applyClosure Y η)) := by
  let Z := relabelObj K (Fin.castAdd m) X
  let fiber (s : Fin (d + m)) := { i : Fin d // Fin.castAdd m i = s }
  have hsub : ∀ i : Fin d, Subsingleton (fiber (Fin.castAdd m i)) := fun i =>
    ⟨fun a b => Subtype.ext (Fin.castAdd_injective d m (a.2.trans b.2.symm))⟩
  have hempty : ∀ r : Fin m, IsEmpty (fiber (Fin.natAdd d r)) := fun r =>
    ⟨fun ⟨i, hi⟩ => by
      have := congrArg Fin.val hi; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega⟩
  let e0 : ∀ r : Fin m, Z.V (Fin.natAdd d r) := fun r =>
    tprod K (s := fun i : fiber (Fin.natAdd d r) => X.V i.1) (fun i => (hempty r).elim i)
  let η : ∀ r : Fin m, Y.V (Fin.natAdd d r) →ₗ[K] K := fun r =>
    { toFun := fun w => ξ r (e0 r ⊗ₜ[K] w)
      map_add' := fun w₁ w₂ => by rw [TensorProduct.tmul_add]; exact LinearMap.map_add (ξ r) _ _
      map_smul' := fun c w => by rw [TensorProduct.tmul_smul]; exact LinearMap.map_smul (ξ r) c _ }
  let eqv : ∀ i : Fin d, Z.V (Fin.castAdd m i) ≃ₗ[K] X.V i := fun i =>
    haveI := hsub i
    PiTensorProduct.subsingletonEquiv (R := K)
      (s := fun j : fiber (Fin.castAdd m i) => X.V j.1) ⟨i, rfl⟩
  let eqv_all : ∀ i : Fin d,
      (applyClosure (MME.TensorObj.kron Z Y) ξ).V i ≃ₗ[K]
        (MME.TensorObj.kron X (applyClosure Y η)).V i :=
    fun i => TensorProduct.congr (eqv i) (LinearEquiv.refl K _)
  refine ⟨η, iso_of_equivs eqv_all ?_⟩
  show PiTensorProduct.map (fun i => (eqv_all i).toLinearMap)
      (closureLift (MME.TensorObj.kron Z Y) ξ (kronInter Z Y (relabelLift (Fin.castAdd m) X X.t) Y.t)) =
    kronInter X (applyClosure Y η) X.t (closureLift Y η Y.t)
  have hgen : ∀ (tx : PiTensorProduct K X.V) (ty : PiTensorProduct K Y.V),
      PiTensorProduct.map (fun i => (eqv_all i).toLinearMap)
        (closureLift (MME.TensorObj.kron Z Y) ξ
          (kronInter Z Y (relabelLift (Fin.castAdd m) X tx) ty)) =
      kronInter X (applyClosure Y η) tx (closureLift Y η ty) := by
    intro tx ty
    induction tx using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      induction ty using PiTensorProduct.induction_on with
      | smul_tprod c' w =>
        simp only [map_smul, LinearMap.smul_apply]
        congr 2
        rw [relabelLift_tprod, kronInter_tprod, closureLift_tprod, closureLift_tprod,
          map_smul, PiTensorProduct.map_tprod, map_smul, kronInter_tprod]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          change ξ r ((tprod K (s := fun i : fiber (Fin.natAdd d r) => X.V i.1) (fun i => v i.1)) ⊗ₜ[K]
            w (Fin.natAdd d r)) = ξ r (e0 r ⊗ₜ[K] w (Fin.natAdd d r))
          congr 2; dsimp only [e0]; congr 1; funext i; exact (hempty r).elim i
        · congr 1; funext i
          change (eqv i) (tprod K (fun j : fiber (Fin.castAdd m i) => v j.1)) ⊗ₜ[K] w (Fin.castAdd m i) =
            v i ⊗ₜ[K] w (Fin.castAdd m i)
          congr 1
          have : Subsingleton (fiber (Fin.castAdd m i)) := hsub i
          exact PiTensorProduct.subsingletonEquiv_apply_tprod (⟨i, rfl⟩ : fiber (Fin.castAdd m i)) _
      | add y₁ y₂ ih1 ih2 =>
        rw [map_add, map_add, map_add, map_add, map_add, ih1, ih2]
    | add x₁ x₂ ih1 ih2 =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, map_add, map_add,
        LinearMap.add_apply, ih1, ih2]
  exact hgen X.t Y.t

/-- Helper: injectivity of the amalgamation relabeling map `f2 : Fin (d + b) → Fin (d + a + b)`. -/
private lemma f2_injective (d a b : ℕ) :
    Function.Injective
      (Fin.addCases (m := d) (n := b)
        (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)) := by
  intro x y
  refine Fin.addCases (m := d) (n := b) ?_ ?_ x
  · intro i
    refine Fin.addCases (m := d) (n := b) ?_ ?_ y
    · intro i' hxy
      simp only [Fin.addCases_left] at hxy
      exact congrArg (Fin.castAdd b) (Fin.castAdd_injective d a (Fin.castAdd_injective (d + a) b hxy))
    · intro j' hxy
      simp only [Fin.addCases_left, Fin.addCases_right] at hxy
      have := congrArg Fin.val hxy
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
  · intro j
    refine Fin.addCases (m := d) (n := b) ?_ ?_ y
    · intro i' hxy
      simp only [Fin.addCases_left, Fin.addCases_right] at hxy
      have := congrArg Fin.val hxy
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
    · intro j' hxy
      simp only [Fin.addCases_right] at hxy
      have := congrArg Fin.val hxy
      simp only [Fin.val_natAdd] at this
      exact congrArg (Fin.natAdd d) (Fin.ext (by omega))

/-- Closure at the last `b` sites of `relabelObj K f2 Y` lands in `relabelObj K (Fin.castAdd a)`
of a closure of `Y`. -/
private lemma applyClosure_relabel_f2 {K : Type} [Field K] {d a b : ℕ}
    (Y : MME.TensorObj K (d + b))
    (ξ : ∀ r : Fin b,
      let f2 : Fin (d + b) → Fin (d + a + b) :=
        Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
      (relabelObj K f2 Y).V (Fin.natAdd (d + a) r) →ₗ[K] K) :
    let f2 : Fin (d + b) → Fin (d + a + b) :=
      Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
    ∃ η : ∀ r : Fin b, Y.V (Fin.natAdd d r) →ₗ[K] K,
      MME.TensorObj.Isomorphic
        (applyClosure (relabelObj K f2 Y) ξ)
        (relabelObj K (Fin.castAdd a) (applyClosure Y η)) := by
  let f2 : Fin (d + b) → Fin (d + a + b) :=
    Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
  have hf2_inj : Function.Injective f2 := f2_injective d a b
  have hsub_r : ∀ r : Fin b, Subsingleton { p : Fin (d + b) // f2 p = Fin.natAdd (d + a) r } :=
    fun r => ⟨fun x y => Subtype.ext (hf2_inj (x.2.trans y.2.symm))⟩
  let eqv_r : ∀ r : Fin b,
      Y.V (Fin.natAdd d r) ≃ₗ[K] (relabelObj K f2 Y).V (Fin.natAdd (d + a) r) := fun r =>
    haveI := hsub_r r
    (PiTensorProduct.subsingletonEquiv (R := K)
      (s := fun p : { p : Fin (d + b) // f2 p = Fin.natAdd (d + a) r } => Y.V p.1)
      ⟨Fin.natAdd d r, by simp [f2]⟩).symm
  let η : ∀ r : Fin b, Y.V (Fin.natAdd d r) →ₗ[K] K := fun r => ξ r ∘ₗ (eqv_r r).toLinearMap
  have hsub_L : ∀ s : Fin (d + a), Subsingleton { p : Fin (d + b) // f2 p = Fin.castAdd b s } :=
    fun s => ⟨fun x y => Subtype.ext (hf2_inj (x.2.trans y.2.symm))⟩
  have hsub_R : ∀ s : Fin (d + a), Subsingleton { i : Fin d // Fin.castAdd a i = s } :=
    fun s => ⟨fun x y => Subtype.ext (Fin.castAdd_injective d a (x.2.trans y.2.symm))⟩
  have hempty_L : ∀ j₀ : Fin a,
      IsEmpty { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.natAdd d j₀) } := fun j₀ =>
    ⟨fun ⟨p, hp⟩ => by
      revert hp
      refine Fin.addCases (m := d) (n := b) ?_ ?_ p
      · intro i hp
        simp only [f2, Fin.addCases_left] at hp
        have := congrArg Fin.val hp
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega
      · intro r hp
        simp only [f2, Fin.addCases_right] at hp
        have := congrArg Fin.val hp
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega⟩
  have hempty_R : ∀ j₀ : Fin a,
      IsEmpty { i : Fin d // Fin.castAdd a i = Fin.natAdd d j₀ } := fun j₀ =>
    ⟨fun ⟨i, hi⟩ => by
      have := congrArg Fin.val hi
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega⟩
  let eqv_L (i₀ : Fin d) :
      (applyClosure (relabelObj K f2 Y) ξ).V (Fin.castAdd a i₀) ≃ₗ[K]
        (relabelObj K (Fin.castAdd a) (applyClosure Y η)).V (Fin.castAdd a i₀) :=
    haveI := hsub_L (Fin.castAdd a i₀)
    haveI := hsub_R (Fin.castAdd a i₀)
    (PiTensorProduct.subsingletonEquiv (R := K)
      (s := fun p : { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.castAdd a i₀) } => Y.V p.1)
      ⟨Fin.castAdd b i₀, by simp [f2]⟩).trans
    (PiTensorProduct.subsingletonEquiv (R := K)
      (s := fun i : { i : Fin d // Fin.castAdd a i = Fin.castAdd a i₀ } => (applyClosure Y η).V i.1)
      ⟨i₀, rfl⟩).symm
  let eqv_R (j₀ : Fin a) :
      (applyClosure (relabelObj K f2 Y) ξ).V (Fin.natAdd d j₀) ≃ₗ[K]
        (relabelObj K (Fin.castAdd a) (applyClosure Y η)).V (Fin.natAdd d j₀) :=
    haveI := hempty_L j₀
    haveI := hempty_R j₀
    (PiTensorProduct.isEmptyEquiv { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.natAdd d j₀) }
      (R := K) (s := fun p => Y.V p.1)).trans
    (PiTensorProduct.isEmptyEquiv { i : Fin d // Fin.castAdd a i = Fin.natAdd d j₀ }
      (R := K) (s := fun i => (applyClosure Y η).V i.1)).symm
  let eqv_s : ∀ s : Fin (d + a),
      (applyClosure (relabelObj K f2 Y) ξ).V s ≃ₗ[K]
        (relabelObj K (Fin.castAdd a) (applyClosure Y η)).V s :=
    Fin.addCases (m := d) (n := a) eqv_L eqv_R
  refine ⟨η, iso_of_equivs eqv_s ?_⟩
  show PiTensorProduct.map (fun s => (eqv_s s).toLinearMap)
      (closureLift (relabelObj K f2 Y) ξ (relabelLift f2 Y Y.t)) =
    relabelLift (Fin.castAdd a) (applyClosure Y η) (closureLift Y η Y.t)
  have hcomp : PiTensorProduct.map (fun s => (eqv_s s).toLinearMap) ∘ₗ
      closureLift (relabelObj K f2 Y) ξ ∘ₗ relabelLift f2 Y =
    relabelLift (Fin.castAdd a) (applyClosure Y η) ∘ₗ closureLift Y η := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      relabelLift_tprod, closureLift_tprod, map_smul, PiTensorProduct.map_tprod]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      change ξ r (tprod K (fun p : { p : Fin (d + b) // f2 p = Fin.natAdd (d + a) r } => v p.1)) =
        ξ r ((eqv_r r) (v (Fin.natAdd d r)))
      congr 1
      have : Subsingleton { p : Fin (d + b) // f2 p = Fin.natAdd (d + a) r } := hsub_r r
      apply (PiTensorProduct.subsingletonEquiv (R := K)
        (s := fun p : { p : Fin (d + b) // f2 p = Fin.natAdd (d + a) r } => Y.V p.1)
        ⟨Fin.natAdd d r, by simp [f2]⟩).injective
      exact (PiTensorProduct.subsingletonEquiv_apply_tprod
        (⟨Fin.natAdd d r, by simp [f2]⟩ : { p : Fin (d + b) // f2 p = Fin.natAdd (d + a) r }) _).trans
        (LinearEquiv.apply_symm_apply
          (PiTensorProduct.subsingletonEquiv (R := K)
            (s := fun p : { p : Fin (d + b) // f2 p = Fin.natAdd (d + a) r } => Y.V p.1)
            ⟨Fin.natAdd d r, by simp [f2]⟩)
          (v (Fin.natAdd d r))).symm
    · congr 1; funext s
      refine Fin.addCases (m := d) (n := a) ?_ ?_ s
      · intro i₀
        have heq_s : eqv_s (Fin.castAdd a i₀) = eqv_L i₀ := Fin.addCases_left i₀
        rw [heq_s]
        have : Subsingleton { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.castAdd a i₀) } :=
          hsub_L (Fin.castAdd a i₀)
        have : Subsingleton { i : Fin d // Fin.castAdd a i = Fin.castAdd a i₀ } :=
          hsub_R (Fin.castAdd a i₀)
        apply (PiTensorProduct.subsingletonEquiv (R := K)
          (s := fun i : { i : Fin d // Fin.castAdd a i = Fin.castAdd a i₀ } => (applyClosure Y η).V i.1)
          ⟨i₀, rfl⟩).injective
        change (PiTensorProduct.subsingletonEquiv (R := K)
            (s := fun i : { i : Fin d // Fin.castAdd a i = Fin.castAdd a i₀ } => (applyClosure Y η).V i.1)
            ⟨i₀, rfl⟩)
          ((PiTensorProduct.subsingletonEquiv (R := K)
            (s := fun i : { i : Fin d // Fin.castAdd a i = Fin.castAdd a i₀ } => (applyClosure Y η).V i.1)
            ⟨i₀, rfl⟩).symm
            ((PiTensorProduct.subsingletonEquiv (R := K)
              (s := fun p : { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.castAdd a i₀) } => Y.V p.1)
              ⟨Fin.castAdd b i₀, by simp [f2]⟩)
              (tprod K fun p : { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.castAdd a i₀) } => v p.1))) =
          (PiTensorProduct.subsingletonEquiv (R := K)
            (s := fun i : { i : Fin d // Fin.castAdd a i = Fin.castAdd a i₀ } => (applyClosure Y η).V i.1)
            ⟨i₀, rfl⟩)
            (tprod K fun i : { i : Fin d // Fin.castAdd a i = Fin.castAdd a i₀ } =>
              @id ((applyClosure Y η).V i.1) (v (Fin.castAdd b i.1)))
        exact (LinearEquiv.apply_symm_apply
          (PiTensorProduct.subsingletonEquiv (R := K)
            (s := fun i : { i : Fin d // Fin.castAdd a i = Fin.castAdd a i₀ } => (applyClosure Y η).V i.1)
            ⟨i₀, rfl⟩)
          ((PiTensorProduct.subsingletonEquiv (R := K)
            (s := fun p : { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.castAdd a i₀) } => Y.V p.1)
            ⟨Fin.castAdd b i₀, by simp [f2]⟩)
            (tprod K fun p : { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.castAdd a i₀) } => v p.1))).trans <|
          (PiTensorProduct.subsingletonEquiv_apply_tprod
            (⟨Fin.castAdd b i₀, by simp [f2]⟩ :
              { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.castAdd a i₀) })
            (fun p => v p.1)).trans <|
          (PiTensorProduct.subsingletonEquiv_apply_tprod
            (⟨i₀, rfl⟩ : { i : Fin d // Fin.castAdd a i = Fin.castAdd a i₀ })
            (fun i => @id ((applyClosure Y η).V i.1) (v (Fin.castAdd b i.1)))).symm
      · intro j₀
        have heq_s : eqv_s (Fin.natAdd d j₀) = eqv_R j₀ := Fin.addCases_right j₀
        rw [heq_s]
        have : IsEmpty { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.natAdd d j₀) } := hempty_L j₀
        have : IsEmpty { i : Fin d // Fin.castAdd a i = Fin.natAdd d j₀ } := hempty_R j₀
        apply (PiTensorProduct.isEmptyEquiv { i : Fin d // Fin.castAdd a i = Fin.natAdd d j₀ }
          (R := K) (s := fun i => (applyClosure Y η).V i.1)).injective
        change (PiTensorProduct.isEmptyEquiv { i : Fin d // Fin.castAdd a i = Fin.natAdd d j₀ }
            (R := K) (s := fun i => (applyClosure Y η).V i.1))
          ((PiTensorProduct.isEmptyEquiv { i : Fin d // Fin.castAdd a i = Fin.natAdd d j₀ }
            (R := K) (s := fun i => (applyClosure Y η).V i.1)).symm
            ((PiTensorProduct.isEmptyEquiv { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.natAdd d j₀) }
              (R := K) (s := fun p => Y.V p.1))
              (tprod K fun p : { p : Fin (d + b) // f2 p = Fin.castAdd b (Fin.natAdd d j₀) } => v p.1))) =
          (PiTensorProduct.isEmptyEquiv { i : Fin d // Fin.castAdd a i = Fin.natAdd d j₀ }
            (R := K) (s := fun i => (applyClosure Y η).V i.1))
            (tprod K fun i : { i : Fin d // Fin.castAdd a i = Fin.natAdd d j₀ } =>
              @id ((applyClosure Y η).V i.1) (v (Fin.castAdd b i.1)))
        rw [LinearEquiv.apply_symm_apply, PiTensorProduct.isEmptyEquiv_apply_tprod,
          PiTensorProduct.isEmptyEquiv_apply_tprod]
  exact LinearMap.congr_fun hcomp Y.t

/-! ## Section 2: `Price.betaLower` algebra and exponential closure bounds -/

private lemma betaLower_set_nonempty {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {X : MME.TensorObj K (d + m)} (hX : X.t ≠ 0) :
    { r : ℝ | ∃ (n : ℕ) (_ : 0 < n),
      let Xn := kronPow X n
      ∃ ξ : ∀ j : Fin m, Xn.V (Fin.natAdd d j) →ₗ[K] K,
        (applyClosure Xn ξ).t ≠ 0 ∧ r = P.eval (applyClosure Xn ξ) / (n : ℝ) }.Nonempty := by
  have hX1 : (kronPow X 1).t ≠ 0 := kronPow_t_ne_zero (by omega) hX 1
  obtain ⟨ξ, hξ⟩ := exists_closure_ne_zero (kronPow X 1) hX1
  exact ⟨P.eval (applyClosure (kronPow X 1) ξ) / (1 : ℝ), 1, Nat.one_pos, ξ, hξ, by simp⟩

private lemma betaLower_set_bddAbove_of_restrict_diag {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) (X : MME.TensorObj K (d + m)) {N : ℕ} (_ : 0 < N)
    (hXN : MME.TensorObj.Restrict X (MME.TensorObj.diagObj K (d + m) N)) :
    ∀ r ∈ { r : ℝ | ∃ (n : ℕ) (_ : 0 < n),
      let Xn := kronPow X n
      ∃ ξ : ∀ j : Fin m, Xn.V (Fin.natAdd d j) →ₗ[K] K,
        (applyClosure Xn ξ).t ≠ 0 ∧ r = P.eval (applyClosure Xn ξ) / (n : ℝ) },
      r ≤ P.scale * Real.log (N : ℝ) := by
  have hd' : 1 < d + m := by omega
  rintro r ⟨n, hn, ξ, hξ, rfl⟩
  have hpow_le : (MME.TensorQ.tensorStrassen K (d + m) hd').le
      (MME.TensorQ.toQ (kronPow X n)) (MME.TensorQ.toQ (MME.TensorObj.diagObj K (d + m) (N ^ n))) := by
    rw [kronPow_toQ]
    have hle1 : (MME.TensorQ.tensorStrassen K (d + m) hd').le
        (MME.TensorQ.toQ X) ((N : ℕ) : MME.TensorQ K (d + m)) := hXN
    have hpow : ∀ k : ℕ, (MME.TensorQ.tensorStrassen K (d + m) hd').le
        ((MME.TensorQ.toQ X) ^ k) (((N : ℕ) : MME.TensorQ K (d + m)) ^ k) := by
      intro k
      induction k with
      | zero => exact (MME.TensorQ.tensorStrassen K (d + m) hd').le_refl 1
      | succ k ih =>
        rw [pow_succ, pow_succ]
        refine (MME.TensorQ.tensorStrassen K (d + m) hd').le_trans _ _ _
          ((MME.TensorQ.tensorStrassen K (d + m) hd').mul_right _ _ ih _) ?_
        rw [mul_comm (((N : ℕ) : MME.TensorQ K (d + m)) ^ k),
          mul_comm (((N : ℕ) : MME.TensorQ K (d + m)) ^ k)]
        exact (MME.TensorQ.tensorStrassen K (d + m) hd').mul_right _ _ hle1 _
    have hcast : (((N : ℕ) : MME.TensorQ K (d + m)) ^ n) = ((N ^ n : ℕ) : MME.TensorQ K (d + m)) := by
      rw [Nat.cast_pow]
    rw [toQ_diagObj, ← hcast]
    exact hpow n
  obtain ⟨ξ', hξ'⟩ := applyClosure_restrict hpow_le ξ
  have hres : MME.TensorObj.Restrict (applyClosure (kronPow X n) ξ) (MME.TensorObj.diagObj K d (N ^ n)) :=
    hξ'.trans (applyClosure_diagObj_restrict hd (N ^ n) ξ')
  have heval : P.eval (applyClosure (kronPow X n) ξ) ≤ (n : ℝ) * (P.scale * Real.log (N : ℝ)) := by
    calc P.eval (applyClosure (kronPow X n) ξ)
        ≤ P.eval (MME.TensorObj.diagObj K d (N ^ n)) := price_eval_mono P hres hξ
      _ = P.scale * Real.log ((N ^ n : ℕ) : ℝ) := price_eval_diagObj P (N ^ n)
      _ = P.scale * ((n : ℝ) * Real.log (N : ℝ)) := by rw [Nat.cast_pow, Real.log_pow]
      _ = (n : ℝ) * (P.scale * Real.log (N : ℝ)) := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

private lemma betaLower_set_bddAbove {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) (X : MME.TensorObj K (d + m)) :
    BddAbove { r : ℝ | ∃ (n : ℕ) (_ : 0 < n),
      let Xn := kronPow X n
      ∃ ξ : ∀ j : Fin m, Xn.V (Fin.natAdd d j) →ₗ[K] K,
        (applyClosure Xn ξ).t ≠ 0 ∧ r = P.eval (applyClosure Xn ξ) / (n : ℝ) } := by
  have hd' : 1 < d + m := by omega
  by_cases hX : X.t = 0
  · refine ⟨0, ?_⟩
    rintro r ⟨n, hn, ξ, hξ, rfl⟩
    exfalso
    have h0 : MME.TensorQ.toQ (kronPow X n) = 0 := by
      rw [kronPow_toQ, (toQ_eq_zero_iff hd' X).mpr hX, zero_pow (Nat.ne_of_gt hn)]
    have ht0 : (kronPow X n).t = 0 := (toQ_eq_zero_iff hd' _).mp h0
    apply hξ
    show closureLift (kronPow X n) ξ (kronPow X n).t = 0
    rw [ht0, map_zero]
  · let N := MME.StrassenPreorder.rank (MME.TensorQ.tensorStrassen K (d + m) hd') (MME.TensorQ.toQ X)
    have hN : 0 < N := MME.StrassenPreorder.one_le_rank_of_ne_zero _ ((toQ_ne_zero_iff hd' X).mpr hX)
    have hXN : MME.TensorObj.Restrict X (MME.TensorObj.diagObj K (d + m) N) :=
      MME.StrassenPreorder.le_rank (MME.TensorQ.tensorStrassen K (d + m) hd') (MME.TensorQ.toQ X)
    exact ⟨P.scale * Real.log (N : ℝ), betaLower_set_bddAbove_of_restrict_diag hd P X hN hXN⟩

private lemma betaLower_nonneg {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {X : MME.TensorObj K (d + m)} (hX : X.t ≠ 0) :
    0 ≤ P.betaLower X := by
  obtain ⟨r, hr⟩ := betaLower_set_nonempty hd P hX
  obtain ⟨n, hn, ξ, hξ, rfl⟩ := hr
  have hge : 0 ≤ P.eval (applyClosure (kronPow X n) ξ) / (n : ℝ) :=
    div_nonneg (price_eval_nonneg P hξ) (Nat.cast_nonneg n)
  exact le_trans hge (le_csSup (betaLower_set_bddAbove hd P X) ⟨n, hn, ξ, hξ, rfl⟩)

private lemma betaLower_le_rank {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {X : MME.TensorObj K (d + m)} (hX : X.t ≠ 0) :
    P.betaLower X ≤
      P.scale * Real.log (MME.StrassenPreorder.rank
        (MME.TensorQ.tensorStrassen K (d + m) (by omega)) (MME.TensorQ.toQ X) : ℝ) := by
  have hd' : 1 < d + m := by omega
  let N := MME.StrassenPreorder.rank (MME.TensorQ.tensorStrassen K (d + m) hd') (MME.TensorQ.toQ X)
  have hN : 0 < N := MME.StrassenPreorder.one_le_rank_of_ne_zero _ ((toQ_ne_zero_iff hd' X).mpr hX)
  have hXN : MME.TensorObj.Restrict X (MME.TensorObj.diagObj K (d + m) N) :=
    MME.StrassenPreorder.le_rank (MME.TensorQ.tensorStrassen K (d + m) hd') (MME.TensorQ.toQ X)
  exact csSup_le (betaLower_set_nonempty hd P hX)
    (betaLower_set_bddAbove_of_restrict_diag hd P X hN hXN)

private lemma betaLower_none {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    {X : MME.TensorObj K (d + m)} (hX : X.t ≠ 0) :
    Price.betaLower (none : Price K d hd) X = 0 := by
  apply le_antisymm
  · refine csSup_le (betaLower_set_nonempty hd none hX) ?_
    rintro r ⟨n, _, ξ, _, rfl⟩
    simp [Price.eval]
  · exact betaLower_nonneg hd none hX

private lemma betaLower_mono {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {X Y : MME.TensorObj K (d + m)}
    (hXY : MME.TensorObj.Restrict X Y) (hX : X.t ≠ 0) :
    P.betaLower X ≤ P.betaLower Y := by
  have hd' : 1 < d + m := by omega
  refine csSup_le (betaLower_set_nonempty hd P hX) ?_
  rintro r ⟨n, hn, ξ, hξ, rfl⟩
  have hpow : MME.TensorObj.Restrict (kronPow X n) (kronPow Y n) := by
    change (MME.TensorQ.tensorStrassen K (d + m) hd').le
      (MME.TensorQ.toQ (kronPow X n)) (MME.TensorQ.toQ (kronPow Y n))
    rw [kronPow_toQ, kronPow_toQ]
    have hle : (MME.TensorQ.tensorStrassen K (d + m) hd').le
        (MME.TensorQ.toQ X) (MME.TensorQ.toQ Y) := hXY
    have hpow_k : ∀ k : ℕ, (MME.TensorQ.tensorStrassen K (d + m) hd').le
        ((MME.TensorQ.toQ X) ^ k) ((MME.TensorQ.toQ Y) ^ k) := by
      intro k
      induction k with
      | zero => exact (MME.TensorQ.tensorStrassen K (d + m) hd').le_refl 1
      | succ k ih =>
        rw [pow_succ, pow_succ]
        refine (MME.TensorQ.tensorStrassen K (d + m) hd').le_trans _ _ _
          ((MME.TensorQ.tensorStrassen K (d + m) hd').mul_right _ _ ih _) ?_
        rw [mul_comm ((MME.TensorQ.toQ Y) ^ k), mul_comm ((MME.TensorQ.toQ Y) ^ k)]
        exact (MME.TensorQ.tensorStrassen K (d + m) hd').mul_right _ _ hle _
    exact hpow_k n
  obtain ⟨ξ', hξ'⟩ := applyClosure_restrict hpow ξ
  have hξ'_ne : (applyClosure (kronPow Y n) ξ').t ≠ 0 := t_ne_zero_of_restrict hξ' hξ
  have hev : P.eval (applyClosure (kronPow X n) ξ) ≤ P.eval (applyClosure (kronPow Y n) ξ') :=
    price_eval_mono P hξ' hξ
  have hdiv : P.eval (applyClosure (kronPow X n) ξ) / (n : ℝ) ≤
      P.eval (applyClosure (kronPow Y n) ξ') / (n : ℝ) :=
    div_le_div_of_nonneg_right hev (Nat.cast_nonneg n)
  exact le_trans hdiv (le_csSup (betaLower_set_bddAbove hd P Y) ⟨n, hn, ξ', hξ'_ne, rfl⟩)

private lemma betaLower_congr_toQ {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {X Y : MME.TensorObj K (d + m)}
    (h : MME.TensorQ.toQ X = MME.TensorQ.toQ Y) : P.betaLower X = P.betaLower Y := by
  have hd' : 1 < d + m := by omega
  by_cases hX : X.t = 0
  · have hY : Y.t = 0 := (toQ_eq_zero_iff hd' Y).mp (h.symm.trans ((toQ_eq_zero_iff hd' X).mpr hX))
    have hset : ∀ Z : MME.TensorObj K (d + m), Z.t = 0 → P.betaLower Z = 0 := fun Z hZ => by
      unfold Price.betaLower
      have hempty : { r : ℝ | ∃ (n : ℕ) (_ : 0 < n),
          let Xn := kronPow Z n
          ∃ ξ : ∀ j : Fin m, Xn.V (Fin.natAdd d j) →ₗ[K] K,
            (applyClosure Xn ξ).t ≠ 0 ∧ r = P.eval (applyClosure Xn ξ) / (n : ℝ) } = ∅ := by
        ext r; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨n, hn, ξ, hξ, _⟩
        have h0 : (kronPow Z n).t = 0 := (toQ_eq_zero_iff hd' _).mp (by
          rw [kronPow_toQ, (toQ_eq_zero_iff hd' Z).mpr hZ, zero_pow (Nat.ne_of_gt hn)])
        apply hξ
        show closureLift (kronPow Z n) ξ (kronPow Z n).t = 0
        rw [h0, map_zero]
      rw [hempty, Real.sSup_empty]
    rw [hset X hX, hset Y hY]
  · have hY : Y.t ≠ 0 := (toQ_ne_zero_iff hd' Y).mp (h ▸ (toQ_ne_zero_iff hd' X).mpr hX)
    have hiso : MME.TensorObj.Isomorphic X Y := Quotient.exact h
    exact le_antisymm (betaLower_mono hd P hiso.1 hX) (betaLower_mono hd P hiso.2 hY)

private lemma eval_closure_le_betaLower {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) (X : MME.TensorObj K (d + m))
    (ξ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K)
    (hξ : (applyClosure X ξ).t ≠ 0) :
    P.eval (applyClosure X ξ) ≤ P.betaLower X := by
  have hiso : MME.TensorObj.Isomorphic X (kronPow X 1) :=
    MME.TensorQ.toQ_eq_iff.mp (by rw [kronPow_toQ, pow_one])
  obtain ⟨ξ', hξ'⟩ := applyClosure_restrict hiso.1 ξ
  have hξ'_ne : (applyClosure (kronPow X 1) ξ').t ≠ 0 := t_ne_zero_of_restrict hξ' hξ
  have hev : P.eval (applyClosure X ξ) ≤ P.eval (applyClosure (kronPow X 1) ξ') / (1 : ℝ) := by
    rw [div_one]; exact price_eval_mono P hξ' hξ
  exact le_trans hev (le_csSup (betaLower_set_bddAbove hd P X) ⟨1, Nat.one_pos, ξ', hξ'_ne, by simp⟩)

private lemma betaLower_le_eval_of_extends {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) (P_ext : Price K (d + m) (by omega)) (hExt : P.Extends P_ext)
    {X : MME.TensorObj K (d + m)} (hX : X.t ≠ 0) :
    P.betaLower X ≤ P_ext.eval X := by
  refine csSup_le (betaLower_set_nonempty hd P hX) ?_
  rintro r ⟨n, hn, ξ, hξ, rfl⟩
  have hrel_ne : (relabelObj K (Fin.castAdd m) (applyClosure (kronPow X n) ξ)).t ≠ 0 := by
    obtain ⟨η, hη⟩ := exists_closure_relabel_castAdd_iso (m := m) (applyClosure (kronPow X n) ξ)
    intro h0
    apply hξ
    have hcl0 : (applyClosure (relabelObj K (Fin.castAdd m) (applyClosure (kronPow X n) ξ)) η).t = 0 := by
      show closureLift _ η (relabelObj K (Fin.castAdd m) (applyClosure (kronPow X n) ξ)).t = 0
      rw [h0, map_zero]
    obtain ⟨g, hg⟩ := hη.2
    rw [hcl0, map_zero] at hg
    exact hg.symm
  have hle : P.eval (applyClosure (kronPow X n) ξ) ≤ (n : ℝ) * P_ext.eval X := by
    calc P.eval (applyClosure (kronPow X n) ξ)
        = P_ext.eval (relabelObj K (Fin.castAdd m) (applyClosure (kronPow X n) ξ)) :=
          (hExt _ hξ).symm
      _ ≤ P_ext.eval (kronPow X n) :=
          price_eval_mono P_ext (restrict_relabel_applyClosure (kronPow X n) ξ) hrel_ne
      _ = (n : ℝ) * P_ext.eval X := price_eval_kronPow P_ext X n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

private lemma betaLower_oneObj {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) : P.betaLower (MME.TensorObj.oneObj : MME.TensorObj K (d + m)) = 0 := by
  have hd' : 1 < d + m := by omega
  have h1ne : (MME.TensorObj.oneObj : MME.TensorObj K (d + m)).t ≠ 0 := oneObj_t_ne_zero hd'
  apply le_antisymm
  · have h := betaLower_le_rank hd P h1ne
    have hr : MME.StrassenPreorder.rank (MME.TensorQ.tensorStrassen K (d + m) hd')
        (MME.TensorQ.toQ (MME.TensorObj.oneObj : MME.TensorObj K (d + m))) = 1 :=
      MME.StrassenPreorder.rank_one _
    rw [hr] at h
    simpa using h
  · exact betaLower_nonneg hd P h1ne

private lemma betaLower_diagObj {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {q : ℕ} (hq : 0 < q) :
    P.betaLower (MME.TensorObj.diagObj K (d + m) q) = P.scale * Real.log (q : ℝ) := by
  have hd' : 1 < d + m := by omega
  have hqne : (MME.TensorObj.diagObj K (d + m) q).t ≠ 0 := diagObj_t_ne_zero hd' hq
  have hqne_d : (MME.TensorObj.diagObj K d q).t ≠ 0 := diagObj_t_ne_zero hd hq
  apply le_antisymm
  · exact csSup_le (betaLower_set_nonempty hd P hqne)
      (betaLower_set_bddAbove_of_restrict_diag hd P _ hq (MME.TensorObj.Restrict.refl _))
  · obtain ⟨ξ, hξ_iso⟩ := exists_closure_diagObj_iso (K := K) (d := d) (m := m) q
    have hξ_ne : (applyClosure (MME.TensorObj.diagObj K (d + m) q) ξ).t ≠ 0 :=
      t_ne_zero_of_restrict hξ_iso.2 hqne_d
    have heq : P.eval (applyClosure (MME.TensorObj.diagObj K (d + m) q) ξ) = P.scale * Real.log (q : ℝ) := by
      rw [price_eval_congr_toQ P (Quotient.sound hξ_iso), price_eval_diagObj P q]
    rw [← heq]
    exact eval_closure_le_betaLower hd P _ ξ hξ_ne

/-- Superadditivity of `betaLower` under Kronecker product. -/
private lemma betaLower_kron_ge {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {X Y : MME.TensorObj K (d + m)} (hX : X.t ≠ 0) (hY : Y.t ≠ 0) :
    P.betaLower X + P.betaLower Y ≤ P.betaLower (MME.TensorObj.kron X Y) := by
  have hd' : 1 < d + m := by omega
  have hmono := fun (A B : MME.TensorObj K d) h h1 => price_eval_mono P (X := A) (Y := B) h h1
  have hkron := fun (A B : MME.TensorObj K d) h1 h2 => price_eval_kron P (X := A) (Y := B) h1 h2
  have hpow := fun (A : MME.TensorObj K d) n (_ : A.t ≠ 0) => price_eval_kronPow P A n
  have hpair : ∀ (r₁ : ℝ),
      r₁ ∈ { r : ℝ | ∃ (n : ℕ) (_ : 0 < n), let Xn := kronPow X n;
        ∃ ξ : ∀ j : Fin m, Xn.V (Fin.natAdd d j) →ₗ[K] K,
          (applyClosure Xn ξ).t ≠ 0 ∧ r = P.eval (applyClosure Xn ξ) / (n : ℝ) } →
      ∀ (r₂ : ℝ),
      r₂ ∈ { r : ℝ | ∃ (n : ℕ) (_ : 0 < n), let Xn := kronPow Y n;
        ∃ ξ : ∀ j : Fin m, Xn.V (Fin.natAdd d j) →ₗ[K] K,
          (applyClosure Xn ξ).t ≠ 0 ∧ r = P.eval (applyClosure Xn ξ) / (n : ℝ) } →
      r₁ + r₂ ≤ P.betaLower (MME.TensorObj.kron X Y) := by
    rintro _ ⟨n₁, hn₁, ξ₁, hξ₁, rfl⟩ _ ⟨n₂, hn₂, ξ₂, hξ₂, rfl⟩
    obtain ⟨ζ₁, hζ₁⟩ := applyClosure_kronPow (kronPow X n₁) ξ₁ n₂
    obtain ⟨ζ₂, hζ₂⟩ := applyClosure_kronPow (kronPow Y n₂) ξ₂ n₁
    obtain ⟨ζ, hζ⟩ := applyClosure_kron (kronPow (kronPow X n₁) n₂) (kronPow (kronPow Y n₂) n₁) ζ₁ ζ₂
    have hZ₁_ne : (applyClosure (kronPow (kronPow X n₁) n₂) ζ₁).t ≠ 0 :=
      t_ne_zero_of_restrict hζ₁.2 (kronPow_t_ne_zero hd hξ₁ n₂)
    have hZ₂_ne : (applyClosure (kronPow (kronPow Y n₂) n₁) ζ₂).t ≠ 0 :=
      t_ne_zero_of_restrict hζ₂.2 (kronPow_t_ne_zero hd hξ₂ n₁)
    have hZ_ne : (applyClosure (MME.TensorObj.kron (kronPow (kronPow X n₁) n₂) (kronPow (kronPow Y n₂) n₁)) ζ).t ≠ 0 :=
      t_ne_zero_of_restrict hζ.2 (kron_t_ne_zero hd hZ₁_ne hZ₂_ne)
    have hiso_pow : MME.TensorObj.Isomorphic
        (MME.TensorObj.kron (kronPow (kronPow X n₁) n₂) (kronPow (kronPow Y n₂) n₁))
        (kronPow (MME.TensorObj.kron X Y) (n₁ * n₂)) := by
      apply MME.TensorQ.toQ_eq_iff.mp
      rw [← MME.TensorQ.toQ_mul, kronPow_toQ, kronPow_toQ, kronPow_toQ, kronPow_toQ,
        kronPow_toQ, ← MME.TensorQ.toQ_mul, ← pow_mul, ← pow_mul, mul_comm n₂ n₁, mul_pow]
    obtain ⟨ξ', hξ'⟩ := applyClosure_restrict hiso_pow.1 ζ
    have hξ'_ne : (applyClosure (kronPow (MME.TensorObj.kron X Y) (n₁ * n₂)) ξ').t ≠ 0 :=
      t_ne_zero_of_restrict hξ' hZ_ne
    have hev : (n₂ : ℝ) * P.eval (applyClosure (kronPow X n₁) ξ₁) +
        (n₁ : ℝ) * P.eval (applyClosure (kronPow Y n₂) ξ₂) ≤
        P.eval (applyClosure (kronPow (MME.TensorObj.kron X Y) (n₁ * n₂)) ξ') := by
      have h1 : P.eval (applyClosure (kronPow (kronPow X n₁) n₂) ζ₁) =
          (n₂ : ℝ) * P.eval (applyClosure (kronPow X n₁) ξ₁) := by
        rw [price_eval_congr_toQ P (Quotient.sound hζ₁), hpow _ n₂ hξ₁]
      have h2 : P.eval (applyClosure (kronPow (kronPow Y n₂) n₁) ζ₂) =
          (n₁ : ℝ) * P.eval (applyClosure (kronPow Y n₂) ξ₂) := by
        rw [price_eval_congr_toQ P (Quotient.sound hζ₂), hpow _ n₁ hξ₂]
      have h3 : P.eval (applyClosure
          (MME.TensorObj.kron (kronPow (kronPow X n₁) n₂) (kronPow (kronPow Y n₂) n₁)) ζ) =
          (n₂ : ℝ) * P.eval (applyClosure (kronPow X n₁) ξ₁) +
          (n₁ : ℝ) * P.eval (applyClosure (kronPow Y n₂) ξ₂) := by
        rw [price_eval_congr_toQ P (Quotient.sound hζ), hkron _ _ hZ₁_ne hZ₂_ne, h1, h2]
      rw [← h3]
      exact hmono _ _ hξ' hZ_ne
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
    have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
    have hsum : P.eval (applyClosure (kronPow X n₁) ξ₁) / (n₁ : ℝ) +
        P.eval (applyClosure (kronPow Y n₂) ξ₂) / (n₂ : ℝ) ≤
        P.eval (applyClosure (kronPow (MME.TensorObj.kron X Y) (n₁ * n₂)) ξ') / ((n₁ * n₂ : ℕ) : ℝ) := by
      rw [Nat.cast_mul, div_add_div _ _ (ne_of_gt hn₁_pos) (ne_of_gt hn₂_pos)]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg (le_of_lt hn₁_pos) (le_of_lt hn₂_pos))
      linarith
    exact le_trans hsum (le_csSup (betaLower_set_bddAbove hd P (MME.TensorObj.kron X Y))
      ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ξ', hξ'_ne, rfl⟩)
  rw [← le_sub_iff_add_le]
  refine csSup_le (betaLower_set_nonempty hd P hX) fun r₁ hr₁ => ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine csSup_le (betaLower_set_nonempty hd P hY) fun r₂ hr₂ => ?_
  rw [le_sub_iff_add_le, add_comm]
  exact hpair r₁ hr₁ r₂ hr₂

/-- Power homogeneity of `betaLower`: `β_P(X^{⊗ k}) = k * β_P(X)` for all `k : ℕ`. -/
private lemma betaLower_kronPow {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {X : MME.TensorObj K (d + m)} (hX : X.t ≠ 0) (k : ℕ) :
    P.betaLower (kronPow X k) = (k : ℝ) * P.betaLower X := by
  have hd' : 1 < d + m := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [kronPow, betaLower_oneObj]
  apply le_antisymm
  · have hXk : (kronPow X k).t ≠ 0 := kronPow_t_ne_zero hd' hX k
    refine csSup_le (betaLower_set_nonempty hd P hXk) ?_
    rintro r ⟨n, hn, ξ, hξ, rfl⟩
    have hiso : MME.TensorObj.Isomorphic (kronPow (kronPow X k) n) (kronPow X (k * n)) := by
      apply MME.TensorQ.toQ_eq_iff.mp
      rw [kronPow_toQ, kronPow_toQ, kronPow_toQ, ← pow_mul]
    obtain ⟨ξ', hξ'⟩ := applyClosure_restrict hiso.1 ξ
    have hξ'_ne : (applyClosure (kronPow X (k * n)) ξ').t ≠ 0 := t_ne_zero_of_restrict hξ' hξ
    have hev : P.eval (applyClosure (kronPow (kronPow X k) n) ξ) ≤
        P.eval (applyClosure (kronPow X (k * n)) ξ') := price_eval_mono P hξ' hξ
    have hmem : P.eval (applyClosure (kronPow X (k * n)) ξ') / ((k * n : ℕ) : ℝ) ≤ P.betaLower X :=
      le_csSup (betaLower_set_bddAbove hd P X) ⟨k * n, Nat.mul_pos hk hn, ξ', hξ'_ne, rfl⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc P.eval (applyClosure (kronPow (kronPow X k) n) ξ) / (n : ℝ)
        ≤ P.eval (applyClosure (kronPow X (k * n)) ξ') / (n : ℝ) :=
          div_le_div_of_nonneg_right hev (le_of_lt hn_pos)
      _ = (k : ℝ) * (P.eval (applyClosure (kronPow X (k * n)) ξ') / ((k * n : ℕ) : ℝ)) := by
          rw [Nat.cast_mul]; field_simp
      _ ≤ (k : ℝ) * P.betaLower X := mul_le_mul_of_nonneg_left hmem (le_of_lt hk_pos)
  · clear hk
    induction k with
    | zero => simp [kronPow, betaLower_oneObj]
    | succ k ih =>
      rw [kronPow, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact le_trans (add_le_add ih le_rfl)
        (betaLower_kron_ge hd P (kronPow_t_ne_zero hd' hX k) hX)

/-- Exponential closure bound for direct sums `add X Y` under a positive-scale price `H`. -/
private lemma exp_closure_add_bound {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) (X Y : MME.TensorObj K (d + m)) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hX : ∀ ξ₁ : ∀ r : Fin m, X.V (Fin.natAdd d r) →ₗ[K] K,
      (applyClosure X ξ₁).t ≠ 0 → Real.exp (Price.eval (some H) (applyClosure X ξ₁) / H.scale) ≤ c₁)
    (hY : ∀ ξ₂ : ∀ r : Fin m, Y.V (Fin.natAdd d r) →ₗ[K] K,
      (applyClosure Y ξ₂).t ≠ 0 → Real.exp (Price.eval (some H) (applyClosure Y ξ₂) / H.scale) ≤ c₂)
    (ξ : ∀ r : Fin m, (MME.TensorObj.add X Y).V (Fin.natAdd d r) →ₗ[K] K)
    (hξ : (applyClosure (MME.TensorObj.add X Y) ξ).t ≠ 0) :
    Real.exp (Price.eval (some H) (applyClosure (MME.TensorObj.add X Y) ξ) / H.scale) ≤ c₁ + c₂ := by
  obtain ⟨ξ₁, ξ₂, hiso⟩ := applyClosure_add X Y ξ
  rw [price_eval_congr_toQ (some H) (Quotient.sound hiso)]
  have hD : 0 < H.scale := H.scale_pos
  have hadd_ne : (MME.TensorObj.add (applyClosure X ξ₁) (applyClosure Y ξ₂)).t ≠ 0 :=
    t_ne_zero_of_restrict hiso.1 hξ
  by_cases h1 : (applyClosure X ξ₁).t = 0
  · by_cases h2 : (applyClosure Y ξ₂).t = 0
    · exfalso
      apply hadd_ne
      exact (toQ_eq_zero_iff hd _).mp (by
        rw [← MME.TensorQ.toQ_add, (toQ_eq_zero_iff hd _).mpr h1, (toQ_eq_zero_iff hd _).mpr h2,
          zero_add])
    · have htoQ : MME.TensorQ.toQ (MME.TensorObj.add (applyClosure X ξ₁) (applyClosure Y ξ₂)) =
          MME.TensorQ.toQ (applyClosure Y ξ₂) := by
        rw [← MME.TensorQ.toQ_add, (toQ_eq_zero_iff hd _).mpr h1, zero_add]
      rw [price_eval_congr_toQ (some H) htoQ]
      linarith [hY ξ₂ h2]
  · by_cases h2 : (applyClosure Y ξ₂).t = 0
    · have htoQ : MME.TensorQ.toQ (MME.TensorObj.add (applyClosure X ξ₁) (applyClosure Y ξ₂)) =
          MME.TensorQ.toQ (applyClosure X ξ₁) := by
        rw [← MME.TensorQ.toQ_add, (toQ_eq_zero_iff hd _).mpr h2, add_zero]
      rw [price_eval_congr_toQ (some H) htoQ]
      linarith [hX ξ₁ h1]
    · have hadd_eq := scalePrice_eval_add H h1 h2
      rw [hadd_eq, mul_div_cancel_left₀ _ (ne_of_gt hD), Real.exp_log (by positivity)]
      exact add_le_add (hX ξ₁ h1) (hY ξ₂ h2)

/-- Exponential closure bound for any finite sum in `TensorQ`. -/
private lemma exp_closure_sum_bound {K : Type} [Field K] {d m k : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) (W : Fin k → MME.TensorObj K (d + m)) (c : Fin k → ℝ)
    (hc : ∀ r, 0 ≤ c r)
    (hW : ∀ r (η : ∀ j : Fin m, (W r).V (Fin.natAdd d j) →ₗ[K] K),
      (applyClosure (W r) η).t ≠ 0 → Real.exp (Price.eval (some H) (applyClosure (W r) η) / H.scale) ≤ c r)
    {Z : MME.TensorObj K (d + m)} (hZ : MME.TensorQ.toQ Z = ∑ r : Fin k, MME.TensorQ.toQ (W r))
    (ξ : ∀ j : Fin m, Z.V (Fin.natAdd d j) →ₗ[K] K)
    (hξ : (applyClosure Z ξ).t ≠ 0) :
    Real.exp (Price.eval (some H) (applyClosure Z ξ) / H.scale) ≤ ∑ r : Fin k, c r := by
  have hd' : 1 < d + m := by omega
  have hD : 0 < H.scale := H.scale_pos
  induction k generalizing Z with
  | zero =>
    exfalso
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hZ
    have hZ0 : Z.t = 0 := (toQ_eq_zero_iff hd' Z).mp hZ
    apply hξ
    show closureLift Z ξ Z.t = 0
    rw [hZ0, map_zero]
  | succ k ih =>
    let Wrest := MME.TensorObj.bigAdd (fun i : Fin k => W i.succ)
    have hZ_eq : MME.TensorQ.toQ Z = MME.TensorQ.toQ (MME.TensorObj.add (W 0) Wrest) := by
      rw [hZ, Fin.sum_univ_succ, ← MME.TensorQ.toQ_add, bigAdd_toQ]
    have hiso : MME.TensorObj.Isomorphic Z (MME.TensorObj.add (W 0) Wrest) := Quotient.exact hZ_eq
    obtain ⟨ξ', hξ'⟩ := applyClosure_restrict hiso.1 ξ
    have hξ'_ne : (applyClosure (MME.TensorObj.add (W 0) Wrest) ξ').t ≠ 0 :=
      t_ne_zero_of_restrict hξ' hξ
    have hle : Real.exp (Price.eval (some H) (applyClosure Z ξ) / H.scale) ≤
        Real.exp (Price.eval (some H) (applyClosure (MME.TensorObj.add (W 0) Wrest) ξ') / H.scale) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (price_eval_mono (some H) hξ' hξ) (le_of_lt hD))
    refine le_trans hle ?_
    rw [Fin.sum_univ_succ]
    refine exp_closure_add_bound hd H (W 0) Wrest (hc 0)
      (Finset.sum_nonneg fun i _ => hc i.succ) (hW 0) ?_ ξ' hξ'_ne
    intro η hη
    exact ih (fun i => W i.succ) (fun i => c i.succ) (fun i => hc i.succ) (fun i => hW i.succ)
      (bigAdd_toQ (fun i => W i.succ)) η hη

/-- Exponential closure bound for a natural-number multiple `(q : TensorQ) * toQ U`. -/
private lemma exp_closure_natMul_bound {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) (q : ℕ) (U : MME.TensorObj K (d + m))
    {Z : MME.TensorObj K (d + m)} (hZ : MME.TensorQ.toQ Z = (q : MME.TensorQ K (d + m)) * MME.TensorQ.toQ U)
    (ξ : ∀ j : Fin m, Z.V (Fin.natAdd d j) →ₗ[K] K) (hξ : (applyClosure Z ξ).t ≠ 0) :
    Real.exp (Price.eval (some H) (applyClosure Z ξ) / H.scale) ≤
      (q : ℝ) * Real.exp (Price.betaLower (some H) U / H.scale) := by
  have hsum : MME.TensorQ.toQ Z = ∑ _ : Fin q, MME.TensorQ.toQ U := by
    rw [hZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbound := exp_closure_sum_bound hd H (fun _ : Fin q => U)
    (fun _ => Real.exp (Price.betaLower (some H) U / H.scale))
    (fun _ => le_of_lt (Real.exp_pos _))
    (fun _ η hη => Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (eval_closure_le_betaLower hd (some H) U η hη) (le_of_lt H.scale_pos)))
    hsum ξ hξ
  simpa [Finset.sum_const, nsmul_eq_mul] using hbound

/-- Exponential closure bound for a `ℕ`-linear combination `∑ r, (m_r r : TensorQ) * toQ (W r)`. -/
private lemma exp_closure_linComb_bound {K : Type} [Field K] {d m k : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) (m_r : Fin k → ℕ) (W : Fin k → MME.TensorObj K (d + m))
    {Z : MME.TensorObj K (d + m)}
    (hZ : MME.TensorQ.toQ Z = ∑ r : Fin k, (m_r r : MME.TensorQ K (d + m)) * MME.TensorQ.toQ (W r))
    (ξ : ∀ j : Fin m, Z.V (Fin.natAdd d j) →ₗ[K] K) (hξ : (applyClosure Z ξ).t ≠ 0) :
    Real.exp (Price.eval (some H) (applyClosure Z ξ) / H.scale) ≤
      ∑ r : Fin k, (m_r r : ℝ) * Real.exp (Price.betaLower (some H) (W r) / H.scale) := by
  let W' : Fin k → MME.TensorObj K (d + m) :=
    fun r => MME.TensorObj.kron (MME.TensorObj.diagObj K (d + m) (m_r r)) (W r)
  have hZ' : MME.TensorQ.toQ Z = ∑ r : Fin k, MME.TensorQ.toQ (W' r) := by
    rw [hZ]; refine Finset.sum_congr rfl fun r _ => rfl
  refine exp_closure_sum_bound hd H W'
    (fun r => (m_r r : ℝ) * Real.exp (Price.betaLower (some H) (W r) / H.scale))
    (fun r => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))) ?_ hZ' ξ hξ
  intro r η hη
  exact exp_closure_natMul_bound hd H (m_r r) (W r) rfl η hη

/-- Exact `betaLower` of a scalar diagonal multiple `diagObj q ⊗ Y`. -/
private lemma betaLower_natMul {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) {q : ℕ} (hq : 0 < q) {Y : MME.TensorObj K (d + m)} (hY : Y.t ≠ 0) :
    Price.betaLower (some H) (MME.TensorObj.kron (MME.TensorObj.diagObj K (d + m) q) Y) =
      H.scale * Real.log (q : ℝ) + Price.betaLower (some H) Y := by
  have hd' : 1 < d + m := by omega
  have hD : 0 < H.scale := H.scale_pos
  have hqne : (MME.TensorObj.diagObj K (d + m) q).t ≠ 0 := diagObj_t_ne_zero hd' hq
  apply le_antisymm
  · refine csSup_le (betaLower_set_nonempty hd (some H) (kron_t_ne_zero hd' hqne hY)) ?_
    rintro r ⟨n, hn, ξ, hξ, rfl⟩
    have hZ : MME.TensorQ.toQ (kronPow (MME.TensorObj.kron (MME.TensorObj.diagObj K (d + m) q) Y) n) =
        ((q ^ n : ℕ) : MME.TensorQ K (d + m)) * MME.TensorQ.toQ (kronPow Y n) := by
      rw [kronPow_toQ, ← MME.TensorQ.toQ_mul, mul_pow, kronPow_toQ, Nat.cast_pow]; rfl
    have hexp := exp_closure_natMul_bound hd H (q ^ n) (kronPow Y n) hZ ξ hξ
    rw [betaLower_kronPow hd (some H) hY n] at hexp
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp,
      Nat.cast_pow, Real.log_pow] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hD)
    rw [mul_div_cancel₀ _ (ne_of_gt hD), mul_add, mul_div_cancel₀ _ (ne_of_gt hD)] at hmul
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  · change Price.scale (some H) * Real.log (q : ℝ) + _ ≤ _
    rw [← betaLower_diagObj hd (some H) hq]
    exact betaLower_kron_ge hd (some H) hqne hY

/-- Exact `betaLower` of `kron (relabelObj K (Fin.castAdd m) X) Y`. -/
private lemma betaLower_kron_relabel_castAdd {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {X : MME.TensorObj K d} (hX : X.t ≠ 0)
    {Y : MME.TensorObj K (d + m)} (hY : Y.t ≠ 0) :
    P.betaLower (MME.TensorObj.kron (relabelObj K (Fin.castAdd m) X) Y) =
      P.eval X + P.betaLower Y := by
  have hd' : 1 < d + m := by omega
  have hmono := fun (A B : MME.TensorObj K d) h h1 => price_eval_mono P (X := A) (Y := B) h h1
  have hkron := fun (A B : MME.TensorObj K d) h1 h2 => price_eval_kron P (X := A) (Y := B) h1 h2
  have hpow := fun (A : MME.TensorObj K d) n (_ : A.t ≠ 0) => price_eval_kronPow P A n
  obtain ⟨ξ₀, hξ₀_iso⟩ := exists_closure_relabel_castAdd_iso (m := m) X
  have hrel_ne : (relabelObj K (Fin.castAdd m) X).t ≠ 0 := by
    intro h0
    apply hX
    have hcl0 : (applyClosure (relabelObj K (Fin.castAdd m) X) ξ₀).t = 0 := by
      show closureLift _ ξ₀ (relabelObj K (Fin.castAdd m) X).t = 0
      rw [h0, map_zero]
    obtain ⟨g, hg⟩ := hξ₀_iso.2
    rw [hcl0, map_zero] at hg
    exact hg.symm
  apply le_antisymm
  · refine csSup_le (betaLower_set_nonempty hd P (kron_t_ne_zero hd' hrel_ne hY)) ?_
    rintro r ⟨n, hn, ξ, hξ, rfl⟩
    have hiso : MME.TensorObj.Isomorphic
        (kronPow (MME.TensorObj.kron (relabelObj K (Fin.castAdd m) X) Y) n)
        (MME.TensorObj.kron (relabelObj K (Fin.castAdd m) (kronPow X n)) (kronPow Y n)) := by
      have hrel_pow := relabel_kronPow_iso_of_injective (Fin.castAdd_injective d m) X n
      apply MME.TensorQ.toQ_eq_iff.mp
      rw [kronPow_toQ, ← MME.TensorQ.toQ_mul, mul_pow, ← kronPow_toQ, ← kronPow_toQ,
        ← MME.TensorQ.toQ_mul, MME.TensorQ.toQ_eq_iff.mpr hrel_pow]
    obtain ⟨ξ₁, hξ₁⟩ := applyClosure_restrict hiso.1 ξ
    obtain ⟨η, hη_iso⟩ := applyClosure_kron_relabel_castAdd (kronPow X n) (kronPow Y n) ξ₁
    have hres : MME.TensorObj.Restrict
        (applyClosure (kronPow (MME.TensorObj.kron (relabelObj K (Fin.castAdd m) X) Y) n) ξ)
        (MME.TensorObj.kron (kronPow X n) (applyClosure (kronPow Y n) η)) :=
      hξ₁.trans hη_iso.1
    have hprod_ne : (MME.TensorObj.kron (kronPow X n) (applyClosure (kronPow Y n) η)).t ≠ 0 :=
      t_ne_zero_of_restrict hres hξ
    have hη_ne : (applyClosure (kronPow Y n) η).t ≠ 0 := by
      intro h0
      apply hprod_ne
      exact (toQ_eq_zero_iff hd _).mp (by
        rw [← MME.TensorQ.toQ_mul, (toQ_eq_zero_iff hd _).mpr h0, mul_zero])
    have hev : P.eval (applyClosure (kronPow (MME.TensorObj.kron (relabelObj K (Fin.castAdd m) X) Y) n) ξ) ≤
        (n : ℝ) * P.eval X + P.eval (applyClosure (kronPow Y n) η) := by
      calc P.eval _
          ≤ P.eval (MME.TensorObj.kron (kronPow X n) (applyClosure (kronPow Y n) η)) :=
            hmono _ _ hres hξ
        _ = P.eval (kronPow X n) + P.eval (applyClosure (kronPow Y n) η) :=
            hkron _ _ (kronPow_t_ne_zero hd hX n) hη_ne
        _ = (n : ℝ) * P.eval X + P.eval (applyClosure (kronPow Y n) η) := by
            rw [hpow X n hX]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmem : P.eval (applyClosure (kronPow Y n) η) / (n : ℝ) ≤ P.betaLower Y :=
      le_csSup (betaLower_set_bddAbove hd P Y) ⟨n, hn, η, hη_ne, rfl⟩
    calc P.eval (applyClosure (kronPow (MME.TensorObj.kron (relabelObj K (Fin.castAdd m) X) Y) n) ξ) / (n : ℝ)
        ≤ ((n : ℝ) * P.eval X + P.eval (applyClosure (kronPow Y n) η)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hev (le_of_lt hn_pos)
      _ = P.eval X + P.eval (applyClosure (kronPow Y n) η) / (n : ℝ) := by
          rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)]
      _ ≤ P.eval X + P.betaLower Y := add_le_add le_rfl hmem
  · have hξ₀_ne : (applyClosure (relabelObj K (Fin.castAdd m) X) ξ₀).t ≠ 0 :=
      t_ne_zero_of_restrict hξ₀_iso.2 hX
    have hlow : P.eval X ≤ P.betaLower (relabelObj K (Fin.castAdd m) X) := by
      rw [← price_eval_congr_toQ P (Quotient.sound hξ₀_iso)]
      exact eval_closure_le_betaLower hd P _ ξ₀ hξ₀_ne
    exact le_trans (add_le_add hlow le_rfl) (betaLower_kron_ge hd P hrel_ne hY)

/-! ## Section 3: Concave support, finite-list supergradients, and Part (1a) via compactness -/

/-- Supergradient existence at a strictly positive point for a continuous, positively homogeneous,
superadditive function on `Fin s → ℝ`. -/
private lemma supergradient_of_concave_homog {s : ℕ} (b : (Fin s → ℝ) → ℝ)
    (hcont : Continuous b)
    (hhom : ∀ (c : ℝ), 0 ≤ c → ∀ y : Fin s → ℝ, (∀ i, 0 ≤ y i) → b (c • y) = c * b y)
    (hsup : ∀ y z : Fin s → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) → b y + b z ≤ b (y + z))
    (x : Fin s → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ u : Fin s → ℝ, b x = ∑ i : Fin s, u i * x i ∧
      ∀ y : Fin s → ℝ, (∀ i, 0 ≤ y i) → b y ≤ ∑ i : Fin s, u i * y i := by
  let S : Set ((Fin s → ℝ) × ℝ) := { p | (∀ i : Fin s, 0 < p.1 i) ∧ p.2 < b p.1 }
  have hS_open : IsOpen S := by
    have h1 : IsOpen { p : (Fin s → ℝ) × ℝ | ∀ i : Fin s, 0 < p.1 i } := by
      have heq : { p : (Fin s → ℝ) × ℝ | ∀ i : Fin s, 0 < p.1 i } =
          ⋂ i : Fin s, { p : (Fin s → ℝ) × ℝ | (0 : ℝ) < p.1 i } := by
        ext p; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)
    have h2 : IsOpen { p : (Fin s → ℝ) × ℝ | p.2 < b p.1 } :=
      isOpen_lt continuous_snd (hcont.comp continuous_fst)
    exact h1.inter h2
  have hS_conv : Convex ℝ S := by
    intro p₁ hp₁ p₂ hp₂ a c ha hc hac
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hc1 : c = 1 := by linarith
        rw [hc1, zero_mul, zero_add, one_mul]; exact hp₂.1 i
      · nlinarith [hp₁.1 i, hp₂.1 i]
    · simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      have hlt : a * p₁.2 + c * p₂.2 < a * b p₁.1 + c * b p₂.1 := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hc1 : c = 1 := by linarith
          rw [hc1, zero_mul, zero_add, zero_mul, zero_add, one_mul, one_mul]; exact hp₂.2
        · nlinarith [hp₁.2, hp₂.2]
      have hconc : a * b p₁.1 + c * b p₂.1 ≤ b (a • p₁.1 + c • p₂.1) := by
        rw [← hhom a ha p₁.1 (fun i => le_of_lt (hp₁.1 i)),
          ← hhom c hc p₂.1 (fun i => le_of_lt (hp₂.1 i))]
        exact hsup (a • p₁.1) (c • p₂.1)
          (fun i => mul_nonneg ha (le_of_lt (hp₁.1 i)))
          (fun i => mul_nonneg hc (le_of_lt (hp₂.1 i)))
      exact lt_of_lt_of_le hlt hconc
  have hx_not : (x, b x) ∉ S := fun h => lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS_conv hS_open hx_not
  let α : ℝ := f (0, 1)
  have hα_pos : 0 < α := by
    have hmem : (x, b x - 1) ∈ S := ⟨hx, by linarith⟩
    have hlt := hf (x, b x - 1) hmem
    have hsplit : (x, b x) = (x, b x - 1) + (0, 1) := by ext <;> simp
    rw [hsplit, map_add] at hlt
    linarith
  let u : Fin s → ℝ := fun i => - f (Pi.single i (1 : ℝ), 0) / α
  have hf_eq : ∀ (y : Fin s → ℝ) (t : ℝ), f (y, t) = α * (t - ∑ i : Fin s, u i * y i) := by
    intro y t
    have hdecomp : (y, t) = (∑ i : Fin s, y i • (Pi.single i (1 : ℝ), (0 : ℝ))) + t • (0, 1) := by
      apply Prod.ext
      · funext j
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply,
          Finset.sum_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Pi.single_apply,
          mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
          Finset.sum_const_zero, zero_add, mul_one]
    rw [hdecomp, map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul]
    have hterm : ∀ i : Fin s, y i * f (Pi.single i (1 : ℝ), 0) = - (α * (u i * y i)) := fun i => by
      dsimp only [u]; field_simp [ne_of_gt hα_pos]
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
    change -(α * ∑ i : Fin s, u i * y i) + t * α = α * (t - ∑ i : Fin s, u i * y i)
    ring
  have hdiff : ∀ y : Fin s → ℝ, (∀ i, 0 ≤ y i) →
      b y - ∑ i : Fin s, u i * y i ≤ b x - ∑ i : Fin s, u i * x i := by
    intro y hy
    let yseq : ℕ → (Fin s → ℝ) := fun n i => y i + 1 / ((n : ℝ) + 1)
    let pseq : ℕ → (Fin s → ℝ) × ℝ := fun n => (yseq n, b (yseq n) - 1 / ((n : ℝ) + 1))
    have hinv_tend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hy_tend : Tendsto yseq atTop (𝓝 y) := by
      rw [tendsto_pi_nhds]
      intro i
      simpa [yseq] using (tendsto_const_nhds (x := y i)).add hinv_tend
    have hp_tend : Tendsto pseq atTop (𝓝 (y, b y)) := by
      refine hy_tend.prodMk_nhds ?_
      simpa using (hcont.tendsto y |>.comp hy_tend).sub hinv_tend
    have hf_tend : Tendsto (fun n => f (pseq n)) atTop (𝓝 (f (y, b y))) :=
      (f.continuous.tendsto _).comp hp_tend
    have hf_le : f (y, b y) ≤ f (x, b x) := by
      refine le_of_tendsto hf_tend (Filter.Eventually.of_forall fun n => le_of_lt (hf (pseq n) ?_))
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨fun i => by dsimp only [pseq, yseq]; linarith [hy i], by dsimp only [pseq]; linarith⟩
    rw [hf_eq y (b y), hf_eq x (b x)] at hf_le
    exact le_of_mul_le_mul_left hf_le hα_pos
  have hb0 : b 0 = 0 := by
    have := hhom 0 le_rfl 0 (fun _ => le_rfl)
    simpa using this
  have hle0 : 0 ≤ b x - ∑ i : Fin s, u i * x i := by
    have := hdiff 0 (fun _ => le_rfl)
    simpa [hb0] using this
  have hge0 : b x - ∑ i : Fin s, u i * x i ≤ 0 := by
    have h2 := hdiff ((2 : ℝ) • x) (fun i => by simp [Pi.smul_apply]; linarith [hx i])
    rw [hhom 2 (by norm_num) x (fun i => le_of_lt (hx i))] at h2
    have hsum2 : ∑ i : Fin s, u i * ((2 : ℝ) • x) i = 2 * ∑ i : Fin s, u i * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
    rw [hsum2] at h2
    linarith
  have hzero : b x - ∑ i : Fin s, u i * x i = 0 := le_antisymm hge0 hle0
  refine ⟨u, by linarith, fun y hy => ?_⟩
  linarith [hdiff y hy]

/-- Descended `betaLower` on `MME.TensorQ K (d + m)`. -/
private noncomputable def betaQ {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) (a : MME.TensorQ K (d + m)) : ℝ :=
  P.betaLower a.out

private lemma betaQ_toQ {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) (X : MME.TensorObj K (d + m)) :
    betaQ hd P (MME.TensorQ.toQ X) = P.betaLower X :=
  betaLower_congr_toQ hd P (toQ_out _)

private lemma betaQ_nonneg {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {a : MME.TensorQ K (d + m)} (ha : a ≠ 0) :
    0 ≤ betaQ hd P a := by
  have hd' : 1 < d + m := by omega
  have hout : a.out.t ≠ 0 := (toQ_ne_zero_iff hd' a.out).mp (by rw [toQ_out]; exact ha)
  exact betaLower_nonneg hd P hout

private lemma betaQ_one {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) : betaQ hd P (1 : MME.TensorQ K (d + m)) = 0 := by
  rw [MME.TensorQ.toQ_one, betaQ_toQ, betaLower_oneObj]

private lemma betaQ_mono {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {a b : MME.TensorQ K (d + m)} (ha : a ≠ 0)
    (hab : (MME.TensorQ.tensorStrassen K (d + m) (by omega)).le a b) :
    betaQ hd P a ≤ betaQ hd P b := by
  have hd' : 1 < d + m := by omega
  have hout : a.out.t ≠ 0 := (toQ_ne_zero_iff hd' a.out).mp (by rw [toQ_out]; exact ha)
  have hres : MME.TensorObj.Restrict a.out b.out := by
    rw [← MME.TensorQ.le_toQ, toQ_out, toQ_out]; exact hab
  exact betaLower_mono hd P hres hout

private lemma betaQ_mul_ge {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {a b : MME.TensorQ K (d + m)} (ha : a ≠ 0) (hb : b ≠ 0) :
    betaQ hd P a + betaQ hd P b ≤ betaQ hd P (a * b) := by
  have hd' : 1 < d + m := by omega
  have ha' : a.out.t ≠ 0 := (toQ_ne_zero_iff hd' a.out).mp (by rw [toQ_out]; exact ha)
  have hb' : b.out.t ≠ 0 := (toQ_ne_zero_iff hd' b.out).mp (by rw [toQ_out]; exact hb)
  have hmul : a * b = MME.TensorQ.toQ (MME.TensorObj.kron a.out b.out) := by
    rw [← MME.TensorQ.toQ_mul, toQ_out, toQ_out]
  rw [hmul, betaQ_toQ]
  exact betaLower_kron_ge hd P ha' hb'

private lemma betaQ_pow {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {a : MME.TensorQ K (d + m)} (ha : a ≠ 0) (k : ℕ) :
    betaQ hd P (a ^ k) = (k : ℝ) * betaQ hd P a := by
  have hd' : 1 < d + m := by omega
  have ha' : a.out.t ≠ 0 := (toQ_ne_zero_iff hd' a.out).mp (by rw [toQ_out]; exact ha)
  have hpow : a ^ k = MME.TensorQ.toQ (kronPow a.out k) := by
    rw [kronPow_toQ, toQ_out]
  rw [hpow, betaQ_toQ]
  exact betaLower_kronPow hd P ha' k

private lemma betaQ_natMul {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) {q : ℕ} (hq : 0 < q) {a : MME.TensorQ K (d + m)} (ha : a ≠ 0) :
    betaQ hd (some H) ((q : MME.TensorQ K (d + m)) * a) =
      H.scale * Real.log (q : ℝ) + betaQ hd (some H) a := by
  have hd' : 1 < d + m := by omega
  have ha' : a.out.t ≠ 0 := (toQ_ne_zero_iff hd' a.out).mp (by rw [toQ_out]; exact ha)
  have hmul : (q : MME.TensorQ K (d + m)) * a =
      MME.TensorQ.toQ (MME.TensorObj.kron (MME.TensorObj.diagObj K (d + m) q) a.out) := by
    rw [← MME.TensorQ.toQ_mul, toQ_out, toQ_diagObj]
  rw [hmul, betaQ_toQ]
  exact betaLower_natMul hd H hq ha'

private lemma betaQ_relabel_castAdd_mul {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {X : MME.TensorObj K d} (hX : X.t ≠ 0)
    {a : MME.TensorQ K (d + m)} (ha : a ≠ 0) :
    betaQ hd P (MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) * a) =
      P.eval X + betaQ hd P a := by
  have hd' : 1 < d + m := by omega
  have ha' : a.out.t ≠ 0 := (toQ_ne_zero_iff hd' a.out).mp (by rw [toQ_out]; exact ha)
  have hmul : MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) * a =
      MME.TensorQ.toQ (MME.TensorObj.kron (relabelObj K (Fin.castAdd m) X) a.out) := by
    rw [← MME.TensorQ.toQ_mul, toQ_out]
  rw [hmul, betaQ_toQ]
  exact betaLower_kron_relabel_castAdd hd P hX ha'

/-- Helper: product of powers of nonzero elements of `TensorQ` is nonzero. -/
private lemma prod_pow_ne_zero {K : Type} [Field K] {d : ℕ} (hd : 1 < d) {s : ℕ}
    {A : Fin s → MME.TensorQ K d} (hA : ∀ i, A i ≠ 0) (v : Fin s → ℕ) :
    (∏ i : Fin s, (A i) ^ (v i)) ≠ 0 := by
  let SP := MME.TensorQ.tensorStrassen K d hd
  let _ := SP.toNoZeroDivisors
  have h1 : (1 : MME.TensorQ K d) ≠ 0 := by
    rw [MME.TensorQ.toQ_one]; exact (toQ_ne_zero_iff hd _).mpr (oneObj_t_ne_zero hd)
  induction s with
  | zero => exact h1
  | succ s ih =>
    rw [Fin.prod_univ_succ]
    exact mul_ne_zero (SP.pow_ne_zero (v 0) (hA 0)) (ih (fun i => hA i.succ) (fun i => v i.succ))

/-- Helper: preorder compatibility with finite products in `StrassenPreorder`. -/
private lemma prod_le_prod_strassen {R : Type*} [CommSemiring R] (SP : MME.StrassenPreorder R)
    {ι : Type*} (t : Finset ι) {f g : ι → R} (h : ∀ i ∈ t, SP.le (f i) (g i)) :
    SP.le (∏ i ∈ t, f i) (∏ i ∈ t, g i) := by
  induction t using Finset.induction_on with
  | empty => exact SP.le_refl 1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := SP.mul_right (f a) (g a) (h a (Finset.mem_insert_self a t)) (∏ i ∈ t, f i)
    have h2 := SP.mul_right (∏ i ∈ t, f i) (∏ i ∈ t, g i)
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (g a)
    rw [mul_comm (∏ i ∈ t, f i), mul_comm (∏ i ∈ t, g i)] at h2
    exact SP.le_trans _ _ _ h1 h2

/-- Helper: finite-sum lower bound `f i₀ ≤ ∑ i ∈ t, f i` in a `StrassenPreorder`. -/
private lemma single_le_sum_strassen {R : Type*} [CommSemiring R] (SP : MME.StrassenPreorder R)
    {ι : Type*} (t : Finset ι) (f : ι → R) {i₀ : ι} (hi₀ : i₀ ∈ t) :
    SP.le (f i₀) (∑ i ∈ t, f i) := by
  rw [← Finset.add_sum_erase t f hi₀]
  have h0 := SP.add_right 0 (∑ i ∈ t.erase i₀, f i) (SP.zero_le _) (f i₀)
  simpa [add_comm] using h0

/-- Coordinate-wise Lipschitz and monotonicity bounds for `v ↦ betaQ (∏ i, (A i)^(v i))`. -/
private lemma bNat_le_and_lipschitz {K : Type} [Field K] {d m s : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) {A : Fin s → MME.TensorQ K (d + m)} (hA : ∀ i, A i ≠ 0) :
    let SP := MME.TensorQ.tensorStrassen K (d + m) (by omega)
    let L : Fin s → ℝ := fun i => H.scale * Real.log (SP.rank (A i) : ℝ)
    let bNat : (Fin s → ℕ) → ℝ := fun v => betaQ hd (some H) (∏ i : Fin s, (A i) ^ (v i))
    (∀ v w : Fin s → ℕ, (∀ i, v i ≤ w i) →
      bNat v ≤ bNat w ∧ bNat w ≤ bNat v + ∑ i : Fin s, ((w i - v i : ℕ) : ℝ) * L i) ∧
    (∀ v w : Fin s → ℕ, |bNat v - bNat w| ≤ ∑ i : Fin s, |(v i : ℝ) - (w i : ℝ)| * L i) := by
  have hd' : 1 < d + m := by omega
  let SP := MME.TensorQ.tensorStrassen K (d + m) hd'
  let L : Fin s → ℝ := fun i => H.scale * Real.log (SP.rank (A i) : ℝ)
  let bNat : (Fin s → ℕ) → ℝ := fun v => betaQ hd (some H) (∏ i : Fin s, (A i) ^ (v i))
  have hL_nonneg : ∀ i, 0 ≤ L i := fun i => by
    have hr : 1 ≤ SP.rank (A i) := SP.one_le_rank_of_ne_zero (hA i)
    exact mul_nonneg (le_of_lt H.scale_pos) (Real.log_nonneg (by exact_mod_cast hr))
  have hmono_lip : ∀ v w : Fin s → ℕ, (∀ i, v i ≤ w i) →
      bNat v ≤ bNat w ∧ bNat w ≤ bNat v + ∑ i : Fin s, ((w i - v i : ℕ) : ℝ) * L i := by
    intro v w hvw
    have hsplit : (∏ i : Fin s, (A i) ^ (w i)) =
        (∏ i : Fin s, (A i) ^ (v i)) * (∏ i : Fin s, (A i) ^ (w i - v i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, Nat.add_sub_of_le (hvw i)]
    have hv_ne : (∏ i : Fin s, (A i) ^ (v i)) ≠ 0 := prod_pow_ne_zero hd' hA v
    have hdiff_ne : (∏ i : Fin s, (A i) ^ (w i - v i)) ≠ 0 := prod_pow_ne_zero hd' hA (fun i => w i - v i)
    constructor
    · have h1le : SP.le (∏ i : Fin s, (A i) ^ (v i)) (∏ i : Fin s, (A i) ^ (w i)) := by
        rw [hsplit]
        have h1 : SP.le 1 (∏ i : Fin s, (A i) ^ (w i - v i)) :=
          (SP.lower_archimedean _).resolve_left hdiff_ne
        have h2 := SP.mul_right 1 _ h1 (∏ i : Fin s, (A i) ^ (v i))
        rw [one_mul, mul_comm] at h2
        exact h2
      exact betaQ_mono hd (some H) hv_ne h1le
    · let Q : ℕ := ∏ i : Fin s, (SP.rank (A i)) ^ (w i - v i)
      have hQ_pos : 0 < Q := Finset.prod_pos fun i _ =>
        pow_pos (SP.one_le_rank_of_ne_zero (hA i)) _
      have hle_Q : SP.le (∏ i : Fin s, (A i) ^ (w i - v i)) (Q : MME.TensorQ K (d + m)) := by
        have hQcast : (Q : MME.TensorQ K (d + m)) = ∏ i : Fin s, ((SP.rank (A i) : MME.TensorQ K (d + m)) ^ (w i - v i)) := by
          simp [Q]
        rw [hQcast]
        refine prod_le_prod_strassen SP Finset.univ fun i _ => ?_
        have h1 : SP.le (A i) (SP.rank (A i) : MME.TensorQ K (d + m)) := SP.le_rank (A i)
        have hpow_k : ∀ k : ℕ, SP.le ((A i) ^ k) ((SP.rank (A i) : MME.TensorQ K (d + m)) ^ k) := by
          intro k
          induction k with
          | zero => exact SP.le_refl 1
          | succ k ih =>
            rw [pow_succ, pow_succ]
            refine SP.le_trans _ _ _ (SP.mul_right _ _ ih _) ?_
            rw [mul_comm ((SP.rank (A i) : MME.TensorQ K (d + m)) ^ k),
              mul_comm ((SP.rank (A i) : MME.TensorQ K (d + m)) ^ k)]
            exact SP.mul_right _ _ h1 _
        exact hpow_k (w i - v i)
      have hw_le : SP.le (∏ i : Fin s, (A i) ^ (w i)) ((Q : MME.TensorQ K (d + m)) * (∏ i : Fin s, (A i) ^ (v i))) := by
        rw [hsplit, mul_comm (Q : MME.TensorQ K (d + m))]
        have h := SP.mul_right _ _ hle_Q (∏ i : Fin s, (A i) ^ (v i))
        rw [mul_comm _ (∏ i : Fin s, (A i) ^ (v i)), mul_comm _ (∏ i : Fin s, (A i) ^ (v i))] at h
        exact h
      have hb_le := betaQ_mono hd (some H) (prod_pow_ne_zero hd' hA w) hw_le
      rw [betaQ_natMul hd H hQ_pos hv_ne] at hb_le
      have hlogQ : H.scale * Real.log (Q : ℝ) = ∑ i : Fin s, ((w i - v i : ℕ) : ℝ) * L i := by
        have hQ_r : (Q : ℝ) = ∏ i : Fin s, ((SP.rank (A i) : ℝ) ^ (w i - v i)) := by
          simp [Q]
        rw [hQ_r, Real.log_prod (fun i _ => ne_of_gt (pow_pos (Nat.cast_pos.mpr (SP.one_le_rank_of_ne_zero (hA i))) _)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.log_pow]; dsimp only [L]; ring
      linarith
  refine ⟨hmono_lip, fun v w => ?_⟩
  let m_vec : Fin s → ℕ := fun i => min (v i) (w i)
  have hmv := hmono_lip m_vec v (fun i => min_le_left _ _)
  have hmw := hmono_lip m_vec w (fun i => min_le_right _ _)
  have hsub_v : ∀ i, ((v i - m_vec i : ℕ) : ℝ) ≤ |(v i : ℝ) - (w i : ℝ)| := fun i => by
    rw [Nat.cast_sub (min_le_left _ _)]
    rcases le_total (v i) (w i) with h | h
    · change (v i : ℝ) - (min (v i) (w i) : ℕ) ≤ _
      rw [min_eq_left h, sub_self]; exact abs_nonneg _
    · change (v i : ℝ) - (min (v i) (w i) : ℕ) ≤ _
      rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  have hsub_w : ∀ i, ((w i - m_vec i : ℕ) : ℝ) ≤ |(v i : ℝ) - (w i : ℝ)| := fun i => by
    rw [Nat.cast_sub (min_le_right _ _)]
    rcases le_total (v i) (w i) with h | h
    · change (w i : ℝ) - (min (v i) (w i) : ℕ) ≤ _
      rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; linarith
    · change (w i : ℝ) - (min (v i) (w i) : ℕ) ≤ _
      rw [min_eq_right h, sub_self]; exact abs_nonneg _
  rw [abs_le]
  constructor
  · have h1 : bNat w - bNat v ≤ ∑ i : Fin s, ((w i - m_vec i : ℕ) : ℝ) * L i := by linarith
    have h2 : ∑ i : Fin s, ((w i - m_vec i : ℕ) : ℝ) * L i ≤
        ∑ i : Fin s, |(v i : ℝ) - (w i : ℝ)| * L i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hsub_w i) (hL_nonneg i)
    linarith
  · have h1 : bNat v - bNat w ≤ ∑ i : Fin s, ((v i - m_vec i : ℕ) : ℝ) * L i := by linarith
    have h2 : ∑ i : Fin s, ((v i - m_vec i : ℕ) : ℝ) * L i ≤
        ∑ i : Fin s, |(v i : ℝ) - (w i : ℝ)| * L i :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hsub_v i) (hL_nonneg i)
    linarith

/-- Build the continuous concave positively homogeneous extension `b : (Fin s → ℝ) → ℝ` of `bNat`,
and extract a supergradient `u : Fin s → ℝ` at `w₀ / (2 * M)`. -/
private lemma exists_supergradient_bNat {K : Type} [Field K] {d m s : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) {A : Fin s → MME.TensorQ K (d + m)} (hA : ∀ i, A i ≠ 0)
    (w₀ : Fin s → ℕ) (hw₀ : ∀ i, 0 < w₀ i) :
    let bNat : (Fin s → ℕ) → ℝ := fun v => betaQ hd (some H) (∏ i : Fin s, (A i) ^ (v i))
    ∃ u : Fin s → ℝ,
      bNat w₀ = ∑ i : Fin s, u i * (w₀ i : ℝ) ∧
      ∀ v : Fin s → ℕ, bNat v ≤ ∑ i : Fin s, u i * (v i : ℝ) := by
  have hd' : 1 < d + m := by omega
  let SP := MME.TensorQ.tensorStrassen K (d + m) hd'
  let L : Fin s → ℝ := fun i => H.scale * Real.log (SP.rank (A i) : ℝ)
  let Ltot : ℝ := ∑ i : Fin s, L i
  let bNat : (Fin s → ℕ) → ℝ := fun v => betaQ hd (some H) (∏ i : Fin s, (A i) ^ (v i))
  have hL_nonneg : ∀ i, 0 ≤ L i := fun i =>
    mul_nonneg (le_of_lt H.scale_pos) (Real.log_nonneg (by exact_mod_cast SP.one_le_rank_of_ne_zero (hA i)))
  have hLtot_nonneg : 0 ≤ Ltot := Finset.sum_nonneg fun i _ => hL_nonneg i
  have ⟨hmono_lip, hlip⟩ := bNat_le_and_lipschitz hd H hA
  have hbNat_hom : ∀ (k : ℕ) (v : Fin s → ℕ), bNat (fun i => k * v i) = (k : ℝ) * bNat v := fun k v => by
    dsimp only [bNat]
    have hprod : (∏ i : Fin s, (A i) ^ (k * v i)) = (∏ i : Fin s, (A i) ^ (v i)) ^ k := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [mul_comm, pow_mul]
    rw [hprod, betaQ_pow hd (some H) (prod_pow_ne_zero hd' hA v) k]
  have hbNat_sup : ∀ v w : Fin s → ℕ, bNat v + bNat w ≤ bNat (fun i => v i + w i) := fun v w => by
    dsimp only [bNat]
    have hprod : (∏ i : Fin s, (A i) ^ (v i + w i)) =
        (∏ i : Fin s, (A i) ^ (v i)) * (∏ i : Fin s, (A i) ^ (w i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => pow_add _ _ _
    rw [hprod]
    exact betaQ_mul_ge hd (some H) (prod_pow_ne_zero hd' hA v) (prod_pow_ne_zero hd' hA w)
  let f : ℕ → (Fin s → ℝ) → ℝ :=
    fun N y => bNat (fun i => Nat.floor ((N : ℝ) * max 0 (y i))) / (N : ℝ)
  have hf_cauchy_step : ∀ (y : Fin s → ℝ) (N M : ℕ), 0 < N → 0 < M →
      |f (N * M) y - f N y| ≤ Ltot / (N : ℝ) := by
    intro y N M hN hM
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hNM_pos : (0 : ℝ) < ((N * M : ℕ) : ℝ) := by positivity
    have hfN_eq : f N y = bNat (fun i => M * Nat.floor ((N : ℝ) * max 0 (y i))) / ((N * M : ℕ) : ℝ) := by
      dsimp only [f]
      rw [hbNat_hom M, Nat.cast_mul]
      field_simp [ne_of_gt hN_pos, ne_of_gt hM_pos]
    rw [hfN_eq]
    dsimp only [f]
    rw [← sub_div, abs_div, abs_of_pos hNM_pos]
    have hbound : |bNat (fun i => Nat.floor (((N * M : ℕ) : ℝ) * max 0 (y i))) -
        bNat (fun i => M * Nat.floor ((N : ℝ) * max 0 (y i)))| ≤ (M : ℝ) * Ltot := by
      refine le_trans (hlip _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcoord : |(Nat.floor (((N * M : ℕ) : ℝ) * max 0 (y i)) : ℝ) -
          ((M * Nat.floor ((N : ℝ) * max 0 (y i)) : ℕ) : ℝ)| ≤ (M : ℝ) := by
        have hnn : 0 ≤ (N : ℝ) * max 0 (y i) := mul_nonneg (le_of_lt hN_pos) (le_max_left _ _)
        have hfl1 : (Nat.floor ((N : ℝ) * max 0 (y i)) : ℝ) ≤ (N : ℝ) * max 0 (y i) := Nat.floor_le hnn
        have hfl2 : (N : ℝ) * max 0 (y i) < (Nat.floor ((N : ℝ) * max 0 (y i)) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hle_fl : M * Nat.floor ((N : ℝ) * max 0 (y i)) ≤ Nat.floor (((N * M : ℕ) : ℝ) * max 0 (y i)) := by
          refine Nat.le_floor ?_
          rw [Nat.cast_mul, Nat.cast_mul]
          nlinarith
        have hlt_fl : (Nat.floor (((N * M : ℕ) : ℝ) * max 0 (y i)) : ℝ) ≤
            (M : ℝ) * ((Nat.floor ((N : ℝ) * max 0 (y i)) : ℝ) + 1) := by
          have h1 : (Nat.floor (((N * M : ℕ) : ℝ) * max 0 (y i)) : ℝ) ≤ ((N * M : ℕ) : ℝ) * max 0 (y i) :=
            Nat.floor_le (mul_nonneg (le_of_lt hNM_pos) (le_max_left _ _))
          have h1' : ((N * M : ℕ) : ℝ) * max 0 (y i) = (M : ℝ) * ((N : ℝ) * max 0 (y i)) := by
            rw [Nat.cast_mul]; ring
          have h2 : (M : ℝ) * ((N : ℝ) * max 0 (y i)) < (M : ℝ) * ((Nat.floor ((N : ℝ) * max 0 (y i)) : ℝ) + 1) :=
            mul_lt_mul_of_pos_left hfl2 hM_pos
          linarith
        have hM_mul : ((M * Nat.floor ((N : ℝ) * max 0 (y i)) : ℕ) : ℝ) =
            (M : ℝ) * (Nat.floor ((N : ℝ) * max 0 (y i)) : ℝ) := Nat.cast_mul _ _
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle_fl)), hM_mul]
        linarith
      exact mul_le_mul_of_nonneg_right hcoord (hL_nonneg i)
    calc |bNat (fun i => Nat.floor (((N * M : ℕ) : ℝ) * max 0 (y i))) -
            bNat (fun i => M * Nat.floor ((N : ℝ) * max 0 (y i)))| / ((N * M : ℕ) : ℝ)
        ≤ ((M : ℝ) * Ltot) / ((N * M : ℕ) : ℝ) := div_le_div_of_nonneg_right hbound (le_of_lt hNM_pos)
      _ = Ltot / (N : ℝ) := by rw [Nat.cast_mul]; field_simp [ne_of_gt hN_pos, ne_of_gt hM_pos]
  have hf_cauchy : ∀ y : Fin s → ℝ, CauchySeq (fun N => f N y) := fun y => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * Ltot / ε + 1)
    refine ⟨max K₀ 1, fun N hN M hM => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hN)
    have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hM)
    have h1 := hf_cauchy_step y N M hN_pos hM_pos
    have h2 := hf_cauchy_step y M N hM_pos hN_pos
    rw [mul_comm M N] at h2
    have htri : |f N y - f M y| ≤ Ltot / (N : ℝ) + Ltot / (M : ℝ) := by
      have := abs_sub_le (f N y) (f (N * M) y) (f M y)
      rw [abs_sub_comm (f N y) (f (N * M) y)] at this
      linarith
    have hK₀_le_N : (K₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
    have hK₀_le_M : (K₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hM
    have hN_gt : 2 * Ltot / ε < (N : ℝ) := by linarith
    have hM_gt : 2 * Ltot / ε < (M : ℝ) := by linarith
    have hdivN : Ltot / (N : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have := (div_lt_iff₀ hε).mp hN_gt; linarith
    have hdivM : Ltot / (M : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hε).mp hM_gt; linarith
    rw [Real.dist_eq]
    linarith
  let b : (Fin s → ℝ) → ℝ := fun y => limUnder atTop (fun N => f N y)
  have hb_tend : ∀ y : Fin s → ℝ, Tendsto (fun N => f N y) atTop (𝓝 (b y)) := fun y => by
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hf_cauchy y)
    have hlim : b y = l := hl.limUnder_eq
    rwa [hlim]
  have hb_lip : ∀ y z : Fin s → ℝ, |b y - b z| ≤ ∑ i : Fin s, |y i - z i| * L i := by
    intro y z
    have htend : Tendsto (fun N : ℕ => |f N y - f N z|) atTop (𝓝 |b y - b z|) :=
      ((hb_tend y).sub (hb_tend z)).abs
    have hbound_tend : Tendsto (fun N : ℕ => (∑ i : Fin s, |y i - z i| * L i) + Ltot / (N : ℝ))
        atTop (𝓝 (∑ i : Fin s, |y i - z i| * L i)) := by
      have h0 : Tendsto (fun N : ℕ => Ltot / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := ∑ i : Fin s, |y i - z i| * L i)).add h0
    refine le_of_tendsto_of_tendsto htend hbound_tend ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    dsimp only [f]
    rw [← sub_div, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
    refine le_trans (hlip _ _) ?_
    have hstep : ∀ i : Fin s,
        |(Nat.floor ((N : ℝ) * max 0 (y i)) : ℝ) - (Nat.floor ((N : ℝ) * max 0 (z i)) : ℝ)| ≤
          (N : ℝ) * |y i - z i| + 1 := fun i => by
      have h1 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_max_left 0 (y i)))
      have h2 := Nat.lt_floor_add_one ((N : ℝ) * max 0 (y i))
      have h3 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_max_left 0 (z i)))
      have h4 := Nat.lt_floor_add_one ((N : ℝ) * max 0 (z i))
      have hmax : |max (0 : ℝ) (y i) - max 0 (z i)| ≤ |y i - z i| := by
        rw [abs_le]
        constructor
        · have := le_abs_self (z i - y i)
          rw [abs_sub_comm] at this
          have h5 : max (0 : ℝ) (z i) ≤ max 0 (y i) + |y i - z i| :=
            max_le (by linarith [le_max_left (0 : ℝ) (y i), abs_nonneg (y i - z i)])
              (by linarith [le_max_right (0 : ℝ) (y i)])
          linarith
        · have := le_abs_self (y i - z i)
          have h5 : max (0 : ℝ) (y i) ≤ max 0 (z i) + |y i - z i| :=
            max_le (by linarith [le_max_left (0 : ℝ) (z i), abs_nonneg (y i - z i)])
              (by linarith [le_max_right (0 : ℝ) (z i)])
          linarith
      rw [abs_le] at hmax ⊢
      constructor <;> nlinarith
    calc ∑ i : Fin s, |(Nat.floor ((N : ℝ) * max 0 (y i)) : ℝ) -
            (Nat.floor ((N : ℝ) * max 0 (z i)) : ℝ)| * L i
        ≤ ∑ i : Fin s, ((N : ℝ) * |y i - z i| + 1) * L i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hstep i) (hL_nonneg i)
      _ = (∑ i : Fin s, |y i - z i| * L i) * (N : ℝ) + Ltot := by
          simp_rw [add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ((∑ i : Fin s, |y i - z i| * L i) + Ltot / (N : ℝ)) * (N : ℝ) := by
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hN_pos)]
  have hb_cont : Continuous b := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / (Ltot + 1), by positivity, fun z hzy => ?_⟩
    rw [Real.dist_eq]
    have hcoord : ∀ i : Fin s, |z i - y i| ≤ dist z y := fun i => by
      simpa [Real.dist_eq] using dist_le_pi_dist z y i
    calc |b z - b y| ≤ ∑ i : Fin s, |z i - y i| * L i := hb_lip z y
      _ ≤ ∑ i : Fin s, dist z y * L i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcoord i) (hL_nonneg i)
      _ = dist z y * Ltot := (Finset.mul_sum ..).symm
      _ < (ε / (Ltot + 1)) * (Ltot + 1) := by
          have hpos : 0 ≤ dist z y := dist_nonneg
          nlinarith
      _ = ε := div_mul_cancel₀ _ (by linarith)
  have hb_sup : ∀ y z : Fin s → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) → b y + b z ≤ b (y + z) := by
    intro y z hy hz
    refine le_of_tendsto_of_tendsto ((hb_tend y).add (hb_tend z)) (hb_tend (y + z)) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    dsimp only [f]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
    have hfl_add : ∀ i : Fin s,
        Nat.floor ((N : ℝ) * max 0 (y i)) + Nat.floor ((N : ℝ) * max 0 (z i)) ≤
        Nat.floor ((N : ℝ) * max 0 (y i + z i)) := fun i => by
      rw [max_eq_right (hy i), max_eq_right (hz i), max_eq_right (add_nonneg (hy i) (hz i)), mul_add]
      exact Nat.le_floor (by
        push_cast
        exact add_le_add (Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (hy i)))
          (Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (hz i))))
    exact le_trans (hbNat_sup _ _) (hmono_lip _ _ hfl_add).1
  have hb_nat : ∀ v : Fin s → ℕ, b (fun i => (v i : ℝ)) = bNat v := fun v => by
    have hconst : ∀ᶠ N : ℕ in atTop, f N (fun i => (v i : ℝ)) = bNat v := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      dsimp only [f]
      have hfl : (fun i : Fin s => Nat.floor ((N : ℝ) * max 0 (v i : ℝ))) = fun i => N * v i := by
        funext i
        rw [max_eq_right (Nat.cast_nonneg (v i)), ← Nat.cast_mul, Nat.floor_natCast]
      rw [hfl, hbNat_hom N v, mul_div_cancel_left₀ _ (ne_of_gt hN_pos)]
    exact tendsto_nhds_unique (hb_tend _) (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm))
  have hb_hom : ∀ (c : ℝ), 0 ≤ c → ∀ y : Fin s → ℝ, (∀ i, 0 ≤ y i) → b (c • y) = c * b y := by
    intro c hc y hy
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have h0 : b 0 = 0 := by
        have h := hb_nat 0
        have h0eq : (fun i : Fin s => ((0 : Fin s → ℕ) i : ℝ)) = (0 : Fin s → ℝ) := by
          funext i; simp
        rw [h0eq] at h
        change b 0 = betaQ hd (some H) (∏ i : Fin s, (A i) ^ (0 : ℕ)) at h
        simp only [pow_zero, Finset.prod_const_one] at h
        rw [h, betaQ_one]
      simp [h0]
    · have hMc_atTop : Tendsto (fun N : ℕ => Nat.floor ((N : ℝ) * c)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro K₀
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K₀ : ℝ) / c + 1)
        refine ⟨N₀, fun N hN => Nat.le_floor ?_⟩
        have hN_r : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have := (div_lt_iff₀ hc_pos).mp (show (K₀ : ℝ) / c < (N : ℝ) by linarith)
        linarith
      have hsub_tend : Tendsto (fun N : ℕ => f (Nat.floor ((N : ℝ) * c)) y) atTop (𝓝 (b y)) :=
        (hb_tend y).comp hMc_atTop
      have hrat_tend : Tendsto (fun N : ℕ => (Nat.floor ((N : ℝ) * c) : ℝ) / (N : ℝ)) atTop (𝓝 c) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (show Tendsto (fun N : ℕ => c - 1 / (N : ℝ)) atTop (𝓝 c) by
            have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
            simpa using (tendsto_const_nhds (x := c)).sub h0)
          tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with N hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have h1 := Nat.lt_floor_add_one ((N : ℝ) * c)
          rw [sub_div' (ne_of_gt hN_pos), div_le_div_iff_of_pos_right hN_pos]; linarith
        · filter_upwards [eventually_gt_atTop 0] with N hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          rw [div_le_iff₀ hN_pos, mul_comm c]
          exact Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_of_lt hc_pos))
      have hprod_tend : Tendsto (fun N : ℕ =>
          ((Nat.floor ((N : ℝ) * c) : ℝ) / (N : ℝ)) * f (Nat.floor ((N : ℝ) * c)) y)
          atTop (𝓝 (c * b y)) := hrat_tend.mul hsub_tend
      have hdiff_zero : Tendsto (fun N : ℕ =>
          f N (c • y) - ((Nat.floor ((N : ℝ) * c) : ℝ) / (N : ℝ)) * f (Nat.floor ((N : ℝ) * c)) y)
          atTop (𝓝 0) := by
        let C : ℝ := ∑ i : Fin s, (y i + 1) * L i
        have hC_tend : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine squeeze_zero_norm' ?_ hC_tend
        filter_upwards [eventually_gt_atTop 0, hMc_atTop.eventually (eventually_gt_atTop 0)] with N hN hM
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hM_pos : (0 : ℝ) < (Nat.floor ((N : ℝ) * c) : ℝ) := Nat.cast_pos.mpr hM
        rw [Real.norm_eq_abs]
        dsimp only [f]
        have hcancel : ((Nat.floor ((N : ℝ) * c) : ℝ) / (N : ℝ)) *
            (bNat (fun i => Nat.floor ((Nat.floor ((N : ℝ) * c) : ℝ) * max 0 (y i))) /
              (Nat.floor ((N : ℝ) * c) : ℝ)) =
            bNat (fun i => Nat.floor ((Nat.floor ((N : ℝ) * c) : ℝ) * max 0 (y i))) / (N : ℝ) := by
          field_simp [ne_of_gt hN_pos, ne_of_gt hM_pos]
        rw [hcancel, ← sub_div, abs_div, abs_of_pos hN_pos]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
        refine le_trans (hlip _ _) (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hL_nonneg i))
        have hcy : max 0 ((c • y) i) = c * y i := max_eq_right (mul_nonneg (le_of_lt hc_pos) (hy i))
        have hyi : max 0 (y i) = y i := max_eq_right (hy i)
        rw [hcy, hyi]
        have hM1 : (Nat.floor ((N : ℝ) * c) : ℝ) ≤ (N : ℝ) * c :=
          Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (le_of_lt hc_pos))
        have hM2 : (N : ℝ) * c < (Nat.floor ((N : ℝ) * c) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hfl1 := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (mul_nonneg (le_of_lt hc_pos) (hy i)))
        have hfl2 := Nat.lt_floor_add_one ((N : ℝ) * (c * y i))
        have hfl3 := Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (hy i))
        have hfl4 := Nat.lt_floor_add_one ((Nat.floor ((N : ℝ) * c) : ℝ) * y i)
        rw [abs_le]
        constructor <;> nlinarith [hy i]
      have hlim2 : Tendsto (fun N => f N (c • y)) atTop (𝓝 (c * b y)) := by
        have := hdiff_zero.add hprod_tend
        simpa using this
      exact tendsto_nhds_unique (hb_tend (c • y)) hlim2
  obtain ⟨u, hu_eq, hu_le⟩ := supergradient_of_concave_homog b hb_cont hb_hom hb_sup
    (fun i => (w₀ i : ℝ)) (fun i => Nat.cast_pos.mpr (hw₀ i))
  refine ⟨u, ?_, fun v => ?_⟩
  · change bNat w₀ = _; rw [← hb_nat w₀]; exact hu_eq
  · change bNat v ≤ _; rw [← hb_nat v]; exact hu_le (fun i => (v i : ℝ)) (fun i => Nat.cast_nonneg (v i))

/-- Finite-list supergradient satisfying all 7 structural conditions on a finite list `A : Fin s → TensorQ`. -/
private lemma exists_finite_list_support {K : Type} [Field K] {d m s : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) (hs : 0 < s) (A : Fin s → MME.TensorQ K (d + m)) (hA : ∀ i, A i ≠ 0)
    (M : ℕ) (hM : 0 < M) :
    let SP := MME.TensorQ.tensorStrassen K (d + m) (by omega)
    let Ltot : ℝ := ∑ i : Fin s, H.scale * Real.log (SP.rank (A i) : ℝ)
    ∃ u : Fin s → ℝ,
      (∀ i, 0 ≤ u i ∧ u i ≤ H.scale * Real.log (SP.rank (A i) : ℝ)) ∧
      (betaQ hd (some H) (A ⟨0, hs⟩) ≤ u ⟨0, hs⟩ ∧
        u ⟨0, hs⟩ ≤ betaQ hd (some H) (A ⟨0, hs⟩) + Ltot / (M : ℝ)) ∧
      (∀ i, A i = 1 → u i = 0) ∧
      (∀ i j, SP.le (A i) (A j) → u i ≤ u j) ∧
      (∀ i j k, A i = A j * A k → u i = u j + u k) ∧
      (∀ (i : Fin s) (X : MME.TensorObj K d), X.t ≠ 0 →
        A i = MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) → u i = Price.eval (some H) X) ∧
      (∀ i j k, A i = A j + A k →
        Real.exp (u i / H.scale) = Real.exp (u j / H.scale) + Real.exp (u k / H.scale)) := by
  have hd' : 1 < d + m := by omega
  let SP := MME.TensorQ.tensorStrassen K (d + m) hd'
  let D : ℝ := H.scale
  have hD : 0 < D := H.scale_pos
  let L : Fin s → ℝ := fun i => D * Real.log (SP.rank (A i) : ℝ)
  let Ltot : ℝ := ∑ i : Fin s, L i
  let bNat : (Fin s → ℕ) → ℝ := fun v => betaQ hd (some H) (∏ i : Fin s, (A i) ^ (v i))
  let i0 : Fin s := ⟨0, hs⟩
  let w₀ : Fin s → ℕ := fun i => if i = i0 then 2 * M else 2
  have hw₀_ge2 : ∀ i, 2 ≤ w₀ i := fun i => by
    dsimp only [w₀]; split_ifs <;> omega
  obtain ⟨u, hu_eq, hu_le⟩ := exists_supergradient_bNat hd H hA w₀ (fun i => by have := hw₀_ge2 i; omega)
  have ⟨hmono_lip, _⟩ := bNat_le_and_lipschitz hd H hA
  have hL_nonneg : ∀ i, 0 ≤ L i := fun i =>
    mul_nonneg (le_of_lt hD) (Real.log_nonneg (by exact_mod_cast SP.one_le_rank_of_ne_zero (hA i)))
  have hsingle_prod : ∀ (i : Fin s) (k : ℕ),
      (∏ ℓ : Fin s, (A ℓ) ^ (if ℓ = i then k else 0)) = (A i) ^ k := fun i k => by
    rw [Finset.prod_eq_single i]
    · simp
    · intro ℓ _ hℓ; simp [hℓ]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsingle_sum : ∀ (i : Fin s) (k : ℕ),
      (∑ ℓ : Fin s, u ℓ * ((if ℓ = i then k else 0 : ℕ) : ℝ)) = (k : ℝ) * u i := fun i k => by
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro ℓ _ hℓ; simp [hℓ]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsum_add : ∀ (v₁ v₂ : Fin s → ℕ),
      (∑ ℓ : Fin s, u ℓ * ((v₁ ℓ + v₂ ℓ : ℕ) : ℝ)) =
        (∑ ℓ : Fin s, u ℓ * (v₁ ℓ : ℝ)) + (∑ ℓ : Fin s, u ℓ * (v₂ ℓ : ℝ)) := fun v₁ v₂ => by
    simp_rw [Nat.cast_add, mul_add, Finset.sum_add_distrib]
  -- (1) Bounds `0 ≤ u i ≤ L i`
  have hu_ge_beta : ∀ i, betaQ hd (some H) (A i) ≤ u i := fun i => by
    have h := hu_le (fun ℓ => if ℓ = i then 1 else 0)
    dsimp only [bNat] at h
    rw [hsingle_prod i 1, pow_one, hsingle_sum i 1, Nat.cast_one, one_mul] at h
    exact h
  have hu_bounds : ∀ i, 0 ≤ u i ∧ u i ≤ L i := fun i => by
    refine ⟨le_trans (betaQ_nonneg hd (some H) (hA i)) (hu_ge_beta i), ?_⟩
    let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
    have hcw : ∀ ℓ, w₀ ℓ = c ℓ + (if ℓ = i then 1 else 0) := fun ℓ => by
      dsimp only [c]; have := hw₀_ge2 ℓ; split_ifs <;> omega
    have hle_c : ∀ ℓ, c ℓ ≤ w₀ ℓ := fun ℓ => by rw [hcw ℓ]; omega
    have hdiff_c : ∀ ℓ, w₀ ℓ - c ℓ = if ℓ = i then 1 else 0 := fun ℓ => by rw [hcw ℓ]; omega
    have hlip_i := (hmono_lip c w₀ hle_c).2
    have hsum_L : ∑ ℓ : Fin s, ((w₀ ℓ - c ℓ : ℕ) : ℝ) * L ℓ = L i := by
      rw [Finset.sum_eq_single i]
      · simp [hdiff_c]
      · intro ℓ _ hℓ; simp [hdiff_c, hℓ]
      · intro h; exact absurd (Finset.mem_univ i) h
    have huc := hu_le c
    have hsum_w : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) = (∑ ℓ : Fin s, u ℓ * (c ℓ : ℝ)) + u i := by
      have h1 := hsum_add c (fun ℓ => if ℓ = i then 1 else 0)
      rw [hsingle_sum i 1, Nat.cast_one, one_mul] at h1
      have h2 : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) =
          ∑ ℓ : Fin s, u ℓ * ((c ℓ + (if ℓ = i then 1 else 0) : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun ℓ _ => by rw [hcw ℓ]
      linarith
    linarith
  -- (2) Target closeness at `i0`
  have hu_target : betaQ hd (some H) (A i0) ≤ u i0 ∧
      u i0 ≤ betaQ hd (some H) (A i0) + Ltot / (M : ℝ) := by
    refine ⟨hu_ge_beta i0, ?_⟩
    let e0 : Fin s → ℕ := fun ℓ => if ℓ = i0 then 2 * M else 0
    have he0_le : ∀ ℓ, e0 ℓ ≤ w₀ ℓ := fun ℓ => by dsimp only [e0, w₀]; split_ifs <;> omega
    have hdiff0 : ∀ ℓ, w₀ ℓ - e0 ℓ = if ℓ = i0 then 0 else 2 := fun ℓ => by
      dsimp only [e0, w₀]; split_ifs <;> omega
    have hlip0 := (hmono_lip e0 w₀ he0_le).2
    have hbe0 : bNat e0 = (2 * M : ℕ) * betaQ hd (some H) (A i0) := by
      dsimp only [bNat, e0]
      rw [hsingle_prod i0 (2 * M), betaQ_pow hd (some H) (hA i0) (2 * M)]
    have hsum_diff : ∑ ℓ : Fin s, ((w₀ ℓ - e0 ℓ : ℕ) : ℝ) * L ℓ ≤ 2 * Ltot := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [hdiff0 ℓ]
      split_ifs
      · simp; linarith [hL_nonneg ℓ]
      · norm_num
    have h2M_u0 : ((2 * M : ℕ) : ℝ) * u i0 ≤ ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) := by
      have hterm : ((2 * M : ℕ) : ℝ) * u i0 = u i0 * (w₀ i0 : ℝ) := by simp [w₀, mul_comm]
      rw [hterm]
      exact Finset.single_le_sum (fun ℓ _ => mul_nonneg (hu_bounds ℓ).1 (Nat.cast_nonneg _))
        (Finset.mem_univ i0)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    have h2M_ineq : 2 * (M : ℝ) * u i0 ≤ 2 * (M : ℝ) * betaQ hd (some H) (A i0) + 2 * Ltot := by
      have h1 : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; rfl
      rw [h1] at h2M_u0 hbe0
      linarith
    have := div_le_div_of_nonneg_right h2M_ineq (le_of_lt h2M_pos)
    have hEq1 : 2 * (M : ℝ) * u i0 / (2 * (M : ℝ)) = u i0 := by field_simp [ne_of_gt hM_pos]
    have hEq2 : (2 * (M : ℝ) * betaQ hd (some H) (A i0) + 2 * Ltot) / (2 * (M : ℝ)) =
        betaQ hd (some H) (A i0) + Ltot / (M : ℝ) := by field_simp [ne_of_gt hM_pos]
    linarith
  -- (3) Unit `A i = 1 → u i = 0`
  have hu_one : ∀ i, A i = 1 → u i = 0 := fun i hi => by
    have ⟨h0, hle⟩ := hu_bounds i
    have hr : SP.rank (A i) = 1 := by rw [hi]; exact SP.rank_one
    have hL0 : L i = 0 := by simp [L, hr]
    linarith
  -- (4) Monotonicity
  have hu_mono : ∀ i j, SP.le (A i) (A j) → u i ≤ u j := fun i j hij => by
    let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
    have hcw : ∀ ℓ, w₀ ℓ = c ℓ + (if ℓ = i then 1 else 0) := fun ℓ => by
      dsimp only [c]; have := hw₀_ge2 ℓ; split_ifs <;> omega
    let w' : Fin s → ℕ := fun ℓ => c ℓ + (if ℓ = j then 1 else 0)
    have hprod_w : (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A i := by
      calc (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ))
          = ∏ ℓ : Fin s, (A ℓ) ^ (c ℓ) * (A ℓ) ^ (if ℓ = i then 1 else 0) :=
            Finset.prod_congr rfl fun ℓ _ => by rw [hcw ℓ, pow_add]
        _ = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A i := by
            rw [Finset.prod_mul_distrib, hsingle_prod i 1, pow_one]
    have hprod_w' : (∏ ℓ : Fin s, (A ℓ) ^ (w' ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A j := by
      calc (∏ ℓ : Fin s, (A ℓ) ^ (w' ℓ))
          = ∏ ℓ : Fin s, (A ℓ) ^ (c ℓ) * (A ℓ) ^ (if ℓ = j then 1 else 0) :=
            Finset.prod_congr rfl fun ℓ _ => pow_add _ _ _
        _ = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A j := by
            rw [Finset.prod_mul_distrib, hsingle_prod j 1, pow_one]
    have hle_prod : SP.le (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ)) (∏ ℓ : Fin s, (A ℓ) ^ (w' ℓ)) := by
      rw [hprod_w, hprod_w', mul_comm _ (A i), mul_comm _ (A j)]
      exact SP.mul_right (A i) (A j) hij _
    have hb_le : bNat w₀ ≤ bNat w' := betaQ_mono hd (some H) (prod_pow_ne_zero hd' hA w₀) hle_prod
    have hsum_w : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) = (∑ ℓ : Fin s, u ℓ * (c ℓ : ℝ)) + u i := by
      have h1 := hsum_add c (fun ℓ => if ℓ = i then 1 else 0)
      rw [hsingle_sum i 1, Nat.cast_one, one_mul] at h1
      have h2 : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) =
          ∑ ℓ : Fin s, u ℓ * ((c ℓ + (if ℓ = i then 1 else 0) : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun ℓ _ => by rw [hcw ℓ]
      linarith
    have hsum_w' : ∑ ℓ : Fin s, u ℓ * (w' ℓ : ℝ) = (∑ ℓ : Fin s, u ℓ * (c ℓ : ℝ)) + u j := by
      have := hsum_add c (fun ℓ => if ℓ = j then 1 else 0)
      rw [hsingle_sum j 1, Nat.cast_one, one_mul] at this
      exact this
    linarith [hu_le w']
  -- (5) Multiplicativity
  have hu_mul : ∀ i j k, A i = A j * A k → u i = u j + u k := fun i j k hijk => by
    apply le_antisymm
    · let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
      have hcw : ∀ ℓ, w₀ ℓ = c ℓ + (if ℓ = i then 1 else 0) := fun ℓ => by
        dsimp only [c]; have := hw₀_ge2 ℓ; split_ifs <;> omega
      let w' : Fin s → ℕ := fun ℓ => c ℓ + (if ℓ = j then 1 else 0) + (if ℓ = k then 1 else 0)
      have hprod_eq : (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (w' ℓ)) := by
        have hL : (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A i := by
          calc _ = ∏ ℓ : Fin s, (A ℓ) ^ (c ℓ) * (A ℓ) ^ (if ℓ = i then 1 else 0) :=
                Finset.prod_congr rfl fun ℓ _ => by rw [hcw ℓ, pow_add]
            _ = _ := by rw [Finset.prod_mul_distrib, hsingle_prod i 1, pow_one]
        have hR : (∏ ℓ : Fin s, (A ℓ) ^ (w' ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A j * A k := by
          calc _ = ∏ ℓ : Fin s, ((A ℓ) ^ (c ℓ) * (A ℓ) ^ (if ℓ = j then 1 else 0)) *
                  (A ℓ) ^ (if ℓ = k then 1 else 0) :=
                Finset.prod_congr rfl fun ℓ _ => by dsimp only [w']; rw [pow_add, pow_add]
            _ = _ := by
                rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
                  hsingle_prod j 1, hsingle_prod k 1, pow_one, pow_one]
        rw [hL, hR, hijk, mul_assoc]
      have hb_eq : bNat w₀ = bNat w' := by dsimp only [bNat]; rw [hprod_eq]
      have hsum_w : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) = (∑ ℓ : Fin s, u ℓ * (c ℓ : ℝ)) + u i := by
        have h1 := hsum_add c (fun ℓ => if ℓ = i then 1 else 0)
        rw [hsingle_sum i 1, Nat.cast_one, one_mul] at h1
        have h2 : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) =
            ∑ ℓ : Fin s, u ℓ * ((c ℓ + (if ℓ = i then 1 else 0) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun ℓ _ => by rw [hcw ℓ]
        linarith
      have hsum_w' : ∑ ℓ : Fin s, u ℓ * (w' ℓ : ℝ) = (∑ ℓ : Fin s, u ℓ * (c ℓ : ℝ)) + u j + u k := by
        have h1 := hsum_add (fun ℓ => c ℓ + (if ℓ = j then 1 else 0)) (fun ℓ => if ℓ = k then 1 else 0)
        have h2 := hsum_add c (fun ℓ => if ℓ = j then 1 else 0)
        rw [hsingle_sum k 1, Nat.cast_one, one_mul] at h1
        rw [hsingle_sum j 1, Nat.cast_one, one_mul] at h2
        linarith
      linarith [hu_le w']
    · let c : Fin s → ℕ := fun ℓ => w₀ ℓ - (if ℓ = j then 1 else 0) - (if ℓ = k then 1 else 0)
      have hcw : ∀ ℓ, w₀ ℓ = c ℓ + (if ℓ = j then 1 else 0) + (if ℓ = k then 1 else 0) := fun ℓ => by
        dsimp only [c]; have := hw₀_ge2 ℓ; split_ifs <;> omega
      let w' : Fin s → ℕ := fun ℓ => c ℓ + (if ℓ = i then 1 else 0)
      have hprod_eq : (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (w' ℓ)) := by
        have hL : (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A j * A k := by
          calc _ = ∏ ℓ : Fin s, ((A ℓ) ^ (c ℓ) * (A ℓ) ^ (if ℓ = j then 1 else 0)) *
                  (A ℓ) ^ (if ℓ = k then 1 else 0) :=
                Finset.prod_congr rfl fun ℓ _ => by rw [hcw ℓ, pow_add, pow_add]
            _ = _ := by
                rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
                  hsingle_prod j 1, hsingle_prod k 1, pow_one, pow_one]
        have hR : (∏ ℓ : Fin s, (A ℓ) ^ (w' ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A i := by
          calc _ = ∏ ℓ : Fin s, (A ℓ) ^ (c ℓ) * (A ℓ) ^ (if ℓ = i then 1 else 0) :=
                Finset.prod_congr rfl fun ℓ _ => pow_add _ _ _
            _ = _ := by rw [Finset.prod_mul_distrib, hsingle_prod i 1, pow_one]
        rw [hL, hR, hijk, mul_assoc]
      have hb_eq : bNat w₀ = bNat w' := by dsimp only [bNat]; rw [hprod_eq]
      have hsum_w : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) = (∑ ℓ : Fin s, u ℓ * (c ℓ : ℝ)) + u j + u k := by
        have h1 := hsum_add (fun ℓ => c ℓ + (if ℓ = j then 1 else 0)) (fun ℓ => if ℓ = k then 1 else 0)
        have h2 := hsum_add c (fun ℓ => if ℓ = j then 1 else 0)
        rw [hsingle_sum k 1, Nat.cast_one, one_mul] at h1
        rw [hsingle_sum j 1, Nat.cast_one, one_mul] at h2
        have h3 : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) =
            ∑ ℓ : Fin s, u ℓ * ((c ℓ + (if ℓ = j then 1 else 0) + (if ℓ = k then 1 else 0) : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun ℓ _ => by rw [hcw ℓ]
        linarith
      have hsum_w' : ∑ ℓ : Fin s, u ℓ * (w' ℓ : ℝ) = (∑ ℓ : Fin s, u ℓ * (c ℓ : ℝ)) + u i := by
        have := hsum_add c (fun ℓ => if ℓ = i then 1 else 0)
        rw [hsingle_sum i 1, Nat.cast_one, one_mul] at this
        exact this
      linarith [hu_le w']
  -- (6) Extension agreement on `relabelObj K (Fin.castAdd m) X`
  have hu_ext : ∀ (i : Fin s) (X : MME.TensorObj K d), X.t ≠ 0 →
      A i = MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) → u i = Price.eval (some H) X := by
    intro i X hX hAi
    apply le_antisymm
    · let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
      have hcw : ∀ ℓ, w₀ ℓ = c ℓ + (if ℓ = i then 1 else 0) := fun ℓ => by
        dsimp only [c]; have := hw₀_ge2 ℓ; split_ifs <;> omega
      have hprod_w : (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ)) =
          MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) * (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) := by
        calc (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ))
            = ∏ ℓ : Fin s, (A ℓ) ^ (c ℓ) * (A ℓ) ^ (if ℓ = i then 1 else 0) :=
              Finset.prod_congr rfl fun ℓ _ => by rw [hcw ℓ, pow_add]
          _ = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A i := by
              rw [Finset.prod_mul_distrib, hsingle_prod i 1, pow_one]
          _ = MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) * (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) := by
              rw [hAi, mul_comm]
      have hb_eq : bNat w₀ = Price.eval (some H) X + bNat c := by
        dsimp only [bNat]
        rw [hprod_w, betaQ_relabel_castAdd_mul hd (some H) hX (prod_pow_ne_zero hd' hA c)]
      have hsum_w : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) = (∑ ℓ : Fin s, u ℓ * (c ℓ : ℝ)) + u i := by
        have h1 := hsum_add c (fun ℓ => if ℓ = i then 1 else 0)
        rw [hsingle_sum i 1, Nat.cast_one, one_mul] at h1
        have h2 : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) =
            ∑ ℓ : Fin s, u ℓ * ((c ℓ + (if ℓ = i then 1 else 0) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun ℓ _ => by rw [hcw ℓ]
        linarith
      linarith [hu_le c]
    · have hlow := hu_ge_beta i
      rw [hAi] at hlow
      have hmul1 : MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) =
          MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) * 1 := (mul_one _).symm
      rw [hmul1, betaQ_relabel_castAdd_mul hd (some H) hX (by
        rw [MME.TensorQ.toQ_one]; exact (toQ_ne_zero_iff hd' _).mpr (oneObj_t_ne_zero hd')),
        betaQ_one, add_zero] at hlow
      exact hlow
  -- (7) Direct-sum additivity: `A i = A j + A k → exp (u i / D) = exp (u j / D) + exp (u k / D)`
  have hu_add : ∀ i j k, A i = A j + A k →
      Real.exp (u i / D) = Real.exp (u j / D) + Real.exp (u k / D) := by
    intro i j k hijk
    apply le_antisymm
    · -- Upper bound via `exp_closure_linComb_bound` on `(A j + A k)^n * Z^n`
      let c : Fin s → ℕ := fun ℓ => w₀ ℓ - if ℓ = i then 1 else 0
      have hcw : ∀ ℓ, w₀ ℓ = c ℓ + (if ℓ = i then 1 else 0) := fun ℓ => by
        dsimp only [c]; have := hw₀_ge2 ℓ; split_ifs <;> omega
      have hsum_c : ∑ ℓ : Fin s, u ℓ * (c ℓ : ℝ) = bNat w₀ - u i := by
        have := hsum_add c (fun ℓ => if ℓ = i then 1 else 0)
        rw [hsingle_sum i 1, Nat.cast_one, one_mul] at this
        have h1 : ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) =
            ∑ ℓ : Fin s, u ℓ * ((c ℓ + (if ℓ = i then 1 else 0) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun ℓ _ => by rw [hcw ℓ]
        linarith
      let P_q : MME.TensorQ K (d + m) := ∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ)
      have hP_ne : P_q ≠ 0 := prod_pow_ne_zero hd' hA w₀
      have hP_out_ne : P_q.out.t ≠ 0 := (toQ_ne_zero_iff hd' P_q.out).mp (by rw [toQ_out]; exact hP_ne)
      have hZ_eq : P_q = (A j + A k) * (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) := by
        dsimp only [P_q]
        calc (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ))
            = ∏ ℓ : Fin s, (A ℓ) ^ (c ℓ) * (A ℓ) ^ (if ℓ = i then 1 else 0) :=
              Finset.prod_congr rfl fun ℓ _ => by rw [hcw ℓ, pow_add]
          _ = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) * A i := by
              rw [Finset.prod_mul_distrib, hsingle_prod i 1, pow_one]
          _ = (A j + A k) * (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) := by rw [hijk, mul_comm]
      have hb_ub : bNat w₀ ≤ (bNat w₀ - u i) + D * Real.log (Real.exp (u j / D) + Real.exp (u k / D)) := by
        change Price.betaLower (some H) P_q.out ≤ _
        refine csSup_le (betaLower_set_nonempty hd (some H) hP_out_ne) ?_
        rintro r ⟨n, hn, ξ, hξ, rfl⟩
        let v_r : Fin (n + 1) → Fin s → ℕ := fun t ℓ =>
          n * c ℓ + (if ℓ = j then t.1 else 0) + (if ℓ = k then n - t.1 else 0)
        let W : Fin (n + 1) → MME.TensorObj K (d + m) := fun t => (∏ ℓ : Fin s, (A ℓ) ^ (v_r t ℓ)).out
        have hW_toQ : ∀ t : Fin (n + 1), MME.TensorQ.toQ (W t) =
            (A j) ^ t.1 * (A k) ^ (n - t.1) * (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) ^ n := fun t => by
          dsimp only [W]
          rw [toQ_out]
          have h1 : (∏ ℓ : Fin s, (A ℓ) ^ (v_r t ℓ)) =
              (∏ ℓ : Fin s, (A ℓ) ^ (n * c ℓ)) * (A j) ^ t.1 * (A k) ^ (n - t.1) := by
            calc _ = ∏ ℓ : Fin s, ((A ℓ) ^ (n * c ℓ) * (A ℓ) ^ (if ℓ = j then t.1 else 0)) *
                    (A ℓ) ^ (if ℓ = k then n - t.1 else 0) :=
                  Finset.prod_congr rfl fun ℓ _ => by dsimp only [v_r]; rw [pow_add, pow_add]
              _ = _ := by
                  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
                    hsingle_prod j t.1, hsingle_prod k (n - t.1)]
          have h2 : (∏ ℓ : Fin s, (A ℓ) ^ (n * c ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) ^ n := by
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun ℓ _ => by rw [mul_comm, pow_mul]
          rw [h1, h2]; ring
        have htoQ_pow : MME.TensorQ.toQ (kronPow P_q.out n) =
            ∑ t : Fin (n + 1), ((n.choose t.1 : ℕ) : MME.TensorQ K (d + m)) * MME.TensorQ.toQ (W t) := by
          simp_rw [hW_toQ]
          rw [Fin.sum_univ_eq_sum_range (fun t => ((n.choose t : ℕ) : MME.TensorQ K (d + m)) *
            ((A j) ^ t * (A k) ^ (n - t) * (∏ ℓ : Fin s, (A ℓ) ^ (c ℓ)) ^ n)),
            kronPow_toQ, toQ_out, hZ_eq, mul_pow, add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
        have hexp := exp_closure_linComb_bound hd H (fun t : Fin (n + 1) => n.choose t.1) W htoQ_pow ξ hξ
        have hterm_le : ∀ t : Fin (n + 1),
            Price.betaLower (some H) (W t) ≤
              (n : ℝ) * (bNat w₀ - u i) + (t.1 : ℝ) * u j + ((n - t.1 : ℕ) : ℝ) * u k := fun t => by
          have hbt : Price.betaLower (some H) (W t) = bNat (v_r t) := rfl
          rw [hbt]
          refine le_trans (hu_le (v_r t)) ?_
          have h1 := hsum_add (fun ℓ => n * c ℓ + (if ℓ = j then t.1 else 0)) (fun ℓ => if ℓ = k then n - t.1 else 0)
          have h2 := hsum_add (fun ℓ => n * c ℓ) (fun ℓ => if ℓ = j then t.1 else 0)
          have h3 : ∑ ℓ : Fin s, u ℓ * ((n * c ℓ : ℕ) : ℝ) = (n : ℝ) * (bNat w₀ - u i) := by
            rw [← hsum_c, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => by rw [Nat.cast_mul]; ring
          rw [hsingle_sum k (n - t.1)] at h1
          rw [hsingle_sum j t.1] at h2
          linarith
        have hsum_exp : ∑ t : Fin (n + 1), (n.choose t.1 : ℝ) *
              Real.exp (Price.betaLower (some H) (W t) / D) ≤
            Real.exp ((n : ℝ) * (bNat w₀ - u i) / D) *
              (Real.exp (u j / D) + Real.exp (u k / D)) ^ n := by
          calc ∑ t : Fin (n + 1), (n.choose t.1 : ℝ) * Real.exp (Price.betaLower (some H) (W t) / D)
              ≤ ∑ t : Fin (n + 1), (n.choose t.1 : ℝ) *
                  Real.exp (((n : ℝ) * (bNat w₀ - u i) + (t.1 : ℝ) * u j + ((n - t.1 : ℕ) : ℝ) * u k) / D) :=
                Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hterm_le t) (le_of_lt hD)))
                  (Nat.cast_nonneg _)
            _ = Real.exp ((n : ℝ) * (bNat w₀ - u i) / D) *
                  ∑ t : Fin (n + 1), (Real.exp (u j / D)) ^ t.1 * (Real.exp (u k / D)) ^ (n - t.1) *
                    (n.choose t.1 : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [add_div, add_div, Real.exp_add, Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
                have e1 : (t.1 : ℝ) * (u j / D) = (t.1 : ℝ) * u j / D := by ring
                have e2 : ((n - t.1 : ℕ) : ℝ) * (u k / D) = ((n - t.1 : ℕ) : ℝ) * u k / D := by ring
                rw [e1, e2]; ring
            _ = Real.exp ((n : ℝ) * (bNat w₀ - u i) / D) *
                  (Real.exp (u j / D) + Real.exp (u k / D)) ^ n := by
                congr 1
                rw [Fin.sum_univ_eq_sum_range (fun t =>
                  (Real.exp (u j / D)) ^ t * (Real.exp (u k / D)) ^ (n - t) * (n.choose t : ℝ)),
                  ← add_pow]
        have hlog := Real.log_le_log (Real.exp_pos _) (le_trans hexp hsum_exp)
        rw [Real.log_exp, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos (by positivity) n)),
          Real.log_exp, Real.log_pow] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hD)
        rw [mul_div_cancel₀ _ (ne_of_gt hD), mul_add, mul_div_cancel₀ _ (ne_of_gt hD)] at hmul
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        exact (div_le_iff₀ hn_pos).mpr (by linarith)
      have hui : u i ≤ D * Real.log (Real.exp (u j / D) + Real.exp (u k / D)) := by linarith
      have hdiv : u i / D ≤ Real.log (Real.exp (u j / D) + Real.exp (u k / D)) :=
        (div_le_iff₀' hD).mpr hui
      simpa [Real.exp_log (show 0 < Real.exp (u j / D) + Real.exp (u k / D) by positivity)] using
        Real.exp_le_exp.mpr hdiv
    · -- Lower bound via binomial expansion inside `(A i)^N` and `N → ∞`
      have hlog_le : Real.log (Real.exp (u j / D) + Real.exp (u k / D)) ≤ u i / D := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlog_tend : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 / δ) ^ 2 + 1)
          refine ⟨max N₀ 1, fun N hN => ?_⟩
          have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
          have h1 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
            have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) + 1))
            rw [Real.log_sqrt (by positivity)] at this; linarith
          have h2 : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt (N : ℝ) := by
            have : (N : ℝ) + 1 ≤ 4 * (N : ℝ) := by
              have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
              linarith
            calc Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt this
              _ = Real.sqrt 4 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt (N : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have hnum : Real.log ((N : ℝ) + 1) ≤ 4 * Real.sqrt (N : ℝ) := by linarith
          have hdiv : Real.log ((N : ℝ) + 1) / (N : ℝ) ≤ 4 / Real.sqrt (N : ℝ) := by
            have hsq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := (Real.mul_self_sqrt (le_of_lt hN_pos)).symm
            rw [div_le_div_iff₀ hN_pos (Real.sqrt_pos.mpr hN_pos)]
            calc Real.log ((N : ℝ) + 1) * Real.sqrt (N : ℝ)
                ≤ (4 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
                  mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)
              _ = 4 * (N : ℝ) := by rw [mul_assoc, ← hsq]
          have hlt : 4 / Real.sqrt (N : ℝ) < δ := by
            rw [div_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)]
            have hN_ge : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hN
            have hsq_gt : 4 / δ < Real.sqrt (N : ℝ) := by
              rw [Real.lt_sqrt (by positivity)]; linarith
            linarith [(div_lt_iff₀ hδ).mp hsq_gt]
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hN_pos))]
          exact lt_of_le_of_lt hdiv hlt
        obtain ⟨N, hN_gt, hN_eps⟩ : ∃ N : ℕ, 0 < N ∧ Real.log ((N : ℝ) + 1) / (N : ℝ) < ε := by
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlog_tend.eventually (gt_mem_nhds hε))
          exact ⟨max N₀ 1, Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _), hN₀ _ (le_max_left _ _)⟩
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_gt
        have hterm_r : ∀ r ∈ Finset.range (N + 1),
            (N.choose r : ℝ) * (Real.exp (u j / D)) ^ r * (Real.exp (u k / D)) ^ (N - r) ≤
              (Real.exp (u i / D)) ^ N := by
          intro r hr
          have hr_le : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hch_pos : 0 < N.choose r := Nat.choose_pos hr_le
          let c_r : Fin s → ℕ := fun ℓ =>
            N * w₀ ℓ - (if ℓ = j then r else 0) - (if ℓ = k then N - r else 0)
          have hcr_add : ∀ ℓ, N * w₀ ℓ =
              c_r ℓ + (if ℓ = j then r else 0) + (if ℓ = k then N - r else 0) := fun ℓ => by
            dsimp only [c_r]
            have h2 := hw₀_ge2 ℓ
            have h2N : 2 * N ≤ N * w₀ ℓ := by nlinarith
            split_ifs <;> omega
          let w'_r : Fin s → ℕ := fun ℓ => c_r ℓ + (if ℓ = i then N else 0)
          have hprod_Nw : (∏ ℓ : Fin s, (A ℓ) ^ (N * w₀ ℓ)) =
              (∏ ℓ : Fin s, (A ℓ) ^ (c_r ℓ)) * (A j) ^ r * (A k) ^ (N - r) := by
            calc _ = ∏ ℓ : Fin s, ((A ℓ) ^ (c_r ℓ) * (A ℓ) ^ (if ℓ = j then r else 0)) *
                    (A ℓ) ^ (if ℓ = k then N - r else 0) :=
                  Finset.prod_congr rfl fun ℓ _ => by rw [hcr_add ℓ, pow_add, pow_add]
              _ = _ := by
                  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
                    hsingle_prod j r, hsingle_prod k (N - r)]
          have hprod_w' : (∏ ℓ : Fin s, (A ℓ) ^ (w'_r ℓ)) =
              (∏ ℓ : Fin s, (A ℓ) ^ (c_r ℓ)) * (A i) ^ N := by
            calc _ = ∏ ℓ : Fin s, (A ℓ) ^ (c_r ℓ) * (A ℓ) ^ (if ℓ = i then N else 0) :=
                  Finset.prod_congr rfl fun ℓ _ => pow_add _ _ _
              _ = _ := by rw [Finset.prod_mul_distrib, hsingle_prod i N]
          have hle_bin : SP.le ((N.choose r : MME.TensorQ K (d + m)) * (∏ ℓ : Fin s, (A ℓ) ^ (N * w₀ ℓ)))
              (∏ ℓ : Fin s, (A ℓ) ^ (w'_r ℓ)) := by
            rw [hprod_Nw, hprod_w', hijk, add_pow]
            have hsing := single_le_sum_strassen SP (Finset.range (N + 1))
              (fun t => (A j) ^ t * (A k) ^ (N - t) * (N.choose t : MME.TensorQ K (d + m))) hr
            have hmul := SP.mul_right _ _ hsing (∏ ℓ : Fin s, (A ℓ) ^ (c_r ℓ))
            simpa only [mul_comm, mul_left_comm, mul_assoc] using hmul
          have hne_lhs : (N.choose r : MME.TensorQ K (d + m)) * (∏ ℓ : Fin s, (A ℓ) ^ (N * w₀ ℓ)) ≠ 0 := by
            let _ := SP.toNoZeroDivisors
            have hch_ne : (N.choose r : MME.TensorQ K (d + m)) ≠ 0 :=
              (toQ_ne_zero_iff hd' _).mpr (diagObj_t_ne_zero hd' hch_pos)
            exact mul_ne_zero hch_ne (prod_pow_ne_zero hd' hA (fun ℓ => N * w₀ ℓ))
          have hb_le := betaQ_mono hd (some H) hne_lhs hle_bin
          rw [betaQ_natMul hd H hch_pos (prod_pow_ne_zero hd' hA (fun ℓ => N * w₀ ℓ))] at hb_le
          have hb_Nw : betaQ hd (some H) (∏ ℓ : Fin s, (A ℓ) ^ (N * w₀ ℓ)) = (N : ℝ) * bNat w₀ := by
            have hprod : (∏ ℓ : Fin s, (A ℓ) ^ (N * w₀ ℓ)) = (∏ ℓ : Fin s, (A ℓ) ^ (w₀ ℓ)) ^ N := by
              rw [← Finset.prod_pow]
              refine Finset.prod_congr rfl fun ℓ _ => by rw [mul_comm, pow_mul]
            rw [hprod, betaQ_pow hd (some H) (prod_pow_ne_zero hd' hA w₀) N]
          rw [hb_Nw] at hb_le
          have hsum_Nw : ∑ ℓ : Fin s, u ℓ * ((N * w₀ ℓ : ℕ) : ℝ) = (N : ℝ) * bNat w₀ := by
            have h1 : bNat w₀ = ∑ ℓ : Fin s, u ℓ * (w₀ ℓ : ℝ) := hu_eq
            rw [h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => by rw [Nat.cast_mul]; ring
          have hsum_cr : (∑ ℓ : Fin s, u ℓ * (c_r ℓ : ℝ)) + (r : ℝ) * u j + ((N - r : ℕ) : ℝ) * u k =
              (N : ℝ) * bNat w₀ := by
            have h1 := hsum_add (fun ℓ => c_r ℓ + (if ℓ = j then r else 0)) (fun ℓ => if ℓ = k then N - r else 0)
            have h2 := hsum_add c_r (fun ℓ => if ℓ = j then r else 0)
            rw [hsingle_sum k (N - r)] at h1
            rw [hsingle_sum j r] at h2
            have h3 : ∑ ℓ : Fin s, u ℓ * ((N * w₀ ℓ : ℕ) : ℝ) =
                ∑ ℓ : Fin s, u ℓ * ((c_r ℓ + (if ℓ = j then r else 0) + (if ℓ = k then N - r else 0) : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun ℓ _ => by rw [hcr_add ℓ]
            linarith
          have hsum_w' : ∑ ℓ : Fin s, u ℓ * (w'_r ℓ : ℝ) = (∑ ℓ : Fin s, u ℓ * (c_r ℓ : ℝ)) + (N : ℝ) * u i := by
            have := hsum_add c_r (fun ℓ => if ℓ = i then N else 0)
            rw [hsingle_sum i N] at this
            exact this
          have hlin : D * Real.log (N.choose r : ℝ) + (r : ℝ) * u j + ((N - r : ℕ) : ℝ) * u k ≤
              (N : ℝ) * u i := by linarith [hu_le w'_r]
          have hdiv_D : Real.log (N.choose r : ℝ) + (r : ℝ) * (u j / D) + ((N - r : ℕ) : ℝ) * (u k / D) ≤
              (N : ℝ) * (u i / D) := by
            have h := div_le_div_of_nonneg_right hlin (le_of_lt hD)
            have eL : (D * Real.log (N.choose r : ℝ) + (r : ℝ) * u j + ((N - r : ℕ) : ℝ) * u k) / D =
                Real.log (N.choose r : ℝ) + (r : ℝ) * (u j / D) + ((N - r : ℕ) : ℝ) * (u k / D) := by
              field_simp [ne_of_gt hD]
            have eR : (N : ℝ) * u i / D = (N : ℝ) * (u i / D) := by ring
            linarith
          have hexp_r := Real.exp_le_exp.mpr hdiv_D
          rw [Real.exp_add, Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hch_pos),
            Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul] at hexp_r
          exact hexp_r
        have hsum_all : (Real.exp (u j / D) + Real.exp (u k / D)) ^ N ≤
            ((N : ℝ) + 1) * (Real.exp (u i / D)) ^ N := by
          rw [add_pow]
          calc ∑ r ∈ Finset.range (N + 1), (Real.exp (u j / D)) ^ r * (Real.exp (u k / D)) ^ (N - r) * (N.choose r : ℝ)
              ≤ ∑ _r ∈ Finset.range (N + 1), (Real.exp (u i / D)) ^ N :=
                Finset.sum_le_sum fun r hr => by linarith [hterm_r r hr]
            _ = ((N : ℝ) + 1) * (Real.exp (u i / D)) ^ N := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have hlog_all := Real.log_le_log (pow_pos (by positivity) N) hsum_all
        rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt (pow_pos (Real.exp_pos _) N)),
          Real.log_pow, Real.log_exp] at hlog_all
        have hdiv_all := div_le_div_of_nonneg_right hlog_all (le_of_lt hN_pos)
        rw [mul_div_cancel_left₀ _ (ne_of_gt hN_pos), add_div, mul_div_cancel_left₀ _ (ne_of_gt hN_pos)] at hdiv_all
        linarith
      simpa [Real.exp_log (show 0 < Real.exp (u j / D) + Real.exp (u k / D) by positivity)] using
        Real.exp_le_exp.mpr hlog_le
  exact ⟨u, hu_bounds, hu_target, hu_one, hu_mono, hu_mul, hu_ext, hu_add⟩

/-- Conditions defining a scale-`D` extension of `H` attaining `betaLower T₀` inside `SpectrumBox`. -/
private inductive ExtCond (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) : Type 1
  | zero
  | one
  | add (a b : MME.TensorQ K (d + m))
  | mul (a b : MME.TensorQ K (d + m))
  | le (a b : MME.TensorQ K (d + m)) (h : (MME.TensorQ.tensorStrassen K (d + m) (by omega)).le a b)
  | ext (X : MME.TensorObj K d) (hX : X.t ≠ 0)
  | target (n : ℕ)

/-- Part (1a) for positive-scale `H`: there exists a scale-`H.scale` extension attaining `betaLower T₀`. -/
private lemma exists_extension_attaining_betaLower_pos {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) (T₀ : MME.TensorObj K (d + m)) (hT₀ : T₀.t ≠ 0) :
    ∃ P_ext : Price K (d + m) (by omega),
      P_ext.scale = H.scale ∧ Price.Extends (some H) P_ext ∧
        P_ext.eval T₀ = Price.betaLower (some H) T₀ := by
  have hd' : 1 < d + m := by omega
  let SP := MME.TensorQ.tensorStrassen K (d + m) hd'
  let D : ℝ := H.scale
  have hD : 0 < D := H.scale_pos
  let t₀ : MME.TensorQ K (d + m) := MME.TensorQ.toQ T₀
  have ht₀ : t₀ ≠ 0 := (toQ_ne_zero_iff hd' T₀).mpr hT₀
  let Box := MME.AsymptoticSpectrumPoint.SpectrumBox SP
  let val (a : MME.TensorQ K (d + m)) (f : Box) : ℝ := (f a : ℝ)
  have hval_cont : ∀ a, Continuous (val a) := fun a => (continuous_apply a).subtype_val
  let condSet : ExtCond K (d := d) (m := m) hd → Set Box
    | .zero => { f | val 0 f = 0 }
    | .one => { f | val 1 f = 1 }
    | .add a b => { f | val (a + b) f = val a f + val b f }
    | .mul a b => { f | val (a * b) f = val a f * val b f }
    | .le a b _ => { f | val a f ≤ val b f }
    | .ext X _ => { f | val (MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X)) f =
        Real.exp (Price.eval (some H) X / D) }
    | .target n => { f | val t₀ f ≤ Real.exp ((Price.betaLower (some H) T₀ + 1 / ((n : ℝ) + 1)) / D) }
  have hclosed : ∀ c, IsClosed (condSet c) := by
    intro c; cases c with
    | zero => exact isClosed_eq (hval_cont 0) continuous_const
    | one => exact isClosed_eq (hval_cont 1) continuous_const
    | add a b => exact isClosed_eq (hval_cont (a + b)) ((hval_cont a).add (hval_cont b))
    | mul a b => exact isClosed_eq (hval_cont (a * b)) ((hval_cont a).mul (hval_cont b))
    | le a b _ => exact isClosed_le (hval_cont a) (hval_cont b)
    | ext X _ => exact isClosed_eq (hval_cont _) continuous_const
    | target n => exact isClosed_le (hval_cont t₀) continuous_const
  -- Finite intersection property via `exists_finite_list_support`
  have hfip : ∀ F : Finset (ExtCond K (d := d) (m := m) hd), (⋂ c ∈ F, condSet c).Nonempty := by
    intro F
    let elemsOf : ExtCond K (d := d) (m := m) hd → Finset (MME.TensorQ K (d + m))
      | .zero => ∅
      | .one => {1}
      | .add a b => ({a, b, a + b} : Finset _).filter (· ≠ 0)
      | .mul a b => ({a, b, a * b} : Finset _).filter (· ≠ 0)
      | .le a b _ => ({a, b} : Finset _).filter (· ≠ 0)
      | .ext X _ => ({MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X)} : Finset _).filter (· ≠ 0)
      | .target _ => {t₀}
    let S : Finset (MME.TensorQ K (d + m)) := insert t₀ (F.biUnion elemsOf)
    have hS_ne : ∀ a ∈ S, a ≠ 0 := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | hmem
      · exact ht₀
      · rcases Finset.mem_biUnion.mp hmem with ⟨c, _, hac⟩
        cases c with
        | zero => simp [elemsOf] at hac
        | one =>
          simp only [elemsOf, Finset.mem_singleton] at hac
          rw [hac, MME.TensorQ.toQ_one]; exact (toQ_ne_zero_iff hd' _).mpr (oneObj_t_ne_zero hd')
        | add _ _ => exact (Finset.mem_filter.mp hac).2
        | mul _ _ => exact (Finset.mem_filter.mp hac).2
        | le _ _ _ => exact (Finset.mem_filter.mp hac).2
        | ext _ _ => exact (Finset.mem_filter.mp hac).2
        | target _ => simp only [elemsOf, Finset.mem_singleton] at hac; rw [hac]; exact ht₀
    let Srest := S.erase t₀
    let k := Srest.card
    let e : Fin k ≃ { x // x ∈ Srest } :=
      (Fintype.equivFinOfCardEq (show Fintype.card { x // x ∈ Srest } = k by simp [k])).symm
    let A : Fin (k + 1) → MME.TensorQ K (d + m) :=
      Fin.cons t₀ (fun i => (e i).1)
    have hA_ne : ∀ i, A i ≠ 0 := fun i => by
      refine Fin.cases ht₀ (fun j => hS_ne _ (Finset.mem_of_mem_erase (e j).2)) i
    have hA_inj : Function.Injective A := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
        exfalso
        simp only [A, Fin.cons_zero, Fin.cons_succ] at hij
        exact (Finset.mem_erase.mp (e j').2).1 hij.symm
      · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
        · exfalso
          simp only [A, Fin.cons_zero, Fin.cons_succ] at hij
          exact (Finset.mem_erase.mp (e i').2).1 hij
        · simp only [A, Fin.cons_succ] at hij
          exact congrArg Fin.succ (e.injective (Subtype.ext hij))
    have hS_range : ∀ a ∈ S, ∃ i : Fin (k + 1), A i = a := fun a ha => by
      by_cases h0 : a = t₀
      · exact ⟨0, by simp [A, h0]⟩
      · have hmem : a ∈ Srest := Finset.mem_erase.mpr ⟨h0, ha⟩
        exact ⟨(e.symm ⟨a, hmem⟩).succ, by simp [A]⟩
    let Ltot : ℝ := ∑ i : Fin (k + 1), D * Real.log (SP.rank (A i) : ℝ)
    let nMax : ℕ := F.sup fun c => match c with | .target n => n | _ => 0
    let M : ℕ := max 1 (Nat.ceil (Ltot * ((nMax : ℝ) + 1)))
    have hM_pos : 0 < M := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
    obtain ⟨u, hu_bd, hu_targ, hu_one, hu_mono, hu_mul, hu_ext, hu_add⟩ :=
      exists_finite_list_support hd H (Nat.succ_pos k) A hA_ne M hM_pos
    let f : Box := fun a =>
      if h : ∃ i : Fin (k + 1), A i = a then
        ⟨Real.exp (u h.choose / D), by
          refine ⟨le_of_lt (Real.exp_pos _), ?_⟩
          have hr_pos : (0 : ℝ) < (SP.rank a : ℝ) :=
            Nat.cast_pos.mpr (SP.one_le_rank_of_ne_zero (h.choose_spec ▸ hA_ne h.choose))
          have hle : u h.choose / D ≤ Real.log (SP.rank a : ℝ) := by
            have hrank : SP.rank a = SP.rank (A h.choose) := congrArg SP.rank h.choose_spec.symm
            rw [hrank]
            exact (div_le_iff₀' hD).mpr (hu_bd h.choose).2
          simpa [Real.exp_log hr_pos] using Real.exp_le_exp.mpr hle⟩
      else ⟨0, ⟨le_rfl, Nat.cast_nonneg _⟩⟩
    have hf_at : ∀ i : Fin (k + 1), val (A i) f = Real.exp (u i / D) := fun i => by
      have hex : ∃ j : Fin (k + 1), A j = A i := ⟨i, rfl⟩
      simp only [val, f, dif_pos hex]
      rw [hA_inj hex.choose_spec]
    have hf_zero : val 0 f = 0 := by
      have hno : ¬ ∃ i : Fin (k + 1), A i = 0 := fun ⟨i, hi⟩ => hA_ne i hi
      simp only [val, f, dif_neg hno]
    refine ⟨f, Set.mem_iInter₂.mpr fun c hc => ?_⟩
    cases c with
    | zero => exact hf_zero
    | one =>
      have h1S : (1 : MME.TensorQ K (d + m)) ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨.one, hc, Finset.mem_singleton_self 1⟩)
      obtain ⟨i, hi⟩ := hS_range 1 h1S
      change val 1 f = 1
      rw [← hi, hf_at i, hu_one i hi, zero_div, Real.exp_zero]
    | add a b =>
      change val (a + b) f = val a f + val b f
      by_cases ha : a = 0
      · rw [ha, zero_add, hf_zero, zero_add]
      · by_cases hb : b = 0
        · rw [hb, add_zero, hf_zero, add_zero]
        · have hab : a + b ≠ 0 := by
            intro h0
            have h1a : SP.le 1 a := (SP.lower_archimedean a).resolve_left ha
            have hab_ge : SP.le a (a + b) := by
              have h := SP.add_right 0 b (SP.zero_le b) a
              rw [zero_add, add_comm b a] at h
              exact h
            exact SP.not_le_one_zero (h0 ▸ SP.le_trans 1 a (a + b) h1a hab_ge)
          have haS : a ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨.add a b, hc, Finset.mem_filter.mpr ⟨by simp, ha⟩⟩)
          have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨.add a b, hc, Finset.mem_filter.mpr ⟨by simp, hb⟩⟩)
          have habS : a + b ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨.add a b, hc, Finset.mem_filter.mpr ⟨by simp, hab⟩⟩)
          obtain ⟨i, hi⟩ := hS_range (a + b) habS
          obtain ⟨j, hj⟩ := hS_range a haS
          obtain ⟨l, hl⟩ := hS_range b hbS
          rw [← hi, ← hj, ← hl, hf_at i, hf_at j, hf_at l]
          exact hu_add i j l (by rw [hi, hj, hl])
    | mul a b =>
      change val (a * b) f = val a f * val b f
      by_cases ha : a = 0
      · rw [ha, zero_mul, hf_zero, zero_mul]
      · by_cases hb : b = 0
        · rw [hb, mul_zero, hf_zero, mul_zero]
        · have hab : a * b ≠ 0 := by let _ := SP.toNoZeroDivisors; exact mul_ne_zero ha hb
          have haS : a ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨.mul a b, hc, Finset.mem_filter.mpr ⟨by simp, ha⟩⟩)
          have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨.mul a b, hc, Finset.mem_filter.mpr ⟨by simp, hb⟩⟩)
          have habS : a * b ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨.mul a b, hc, Finset.mem_filter.mpr ⟨by simp, hab⟩⟩)
          obtain ⟨i, hi⟩ := hS_range (a * b) habS
          obtain ⟨j, hj⟩ := hS_range a haS
          obtain ⟨l, hl⟩ := hS_range b hbS
          rw [← hi, ← hj, ← hl, hf_at i, hf_at j, hf_at l,
            hu_mul i j l (by rw [hi, hj, hl]), add_div, Real.exp_add]
    | le a b hab =>
      change val a f ≤ val b f
      by_cases ha : a = 0
      · rw [ha, hf_zero]; exact (f b).2.1
      · have hb : b ≠ 0 := by
          intro hb0
          exact SP.not_le_one_zero (hb0 ▸ SP.le_trans 1 a b ((SP.lower_archimedean a).resolve_left ha) hab)
        have haS : a ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨.le a b hab, hc, Finset.mem_filter.mpr ⟨by simp, ha⟩⟩)
        have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨.le a b hab, hc, Finset.mem_filter.mpr ⟨by simp, hb⟩⟩)
        obtain ⟨i, hi⟩ := hS_range a haS
        obtain ⟨j, hj⟩ := hS_range b hbS
        rw [← hi, ← hj, hf_at i, hf_at j]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hu_mono i j (by rw [hi, hj]; exact hab)) (le_of_lt hD))
    | ext X hX =>
      change val (MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X)) f =
        Real.exp (Price.eval (some H) X / D)
      have hrel_ne : MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) ≠ 0 := by
        rw [toQ_ne_zero_iff hd']
        obtain ⟨ξ₀, hξ₀⟩ := exists_closure_relabel_castAdd_iso (m := m) X
        intro h0
        apply hX
        have hcl0 : (applyClosure (relabelObj K (Fin.castAdd m) X) ξ₀).t = 0 := by
          show closureLift _ ξ₀ (relabelObj K (Fin.castAdd m) X).t = 0
          rw [h0, map_zero]
        obtain ⟨g, hg⟩ := hξ₀.2
        rw [hcl0, map_zero] at hg; exact hg.symm
      have hXS : MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X) ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨.ext X hX, hc, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hrel_ne⟩⟩)
      obtain ⟨i, hi⟩ := hS_range _ hXS
      rw [← hi, hf_at i, hu_ext i X hX hi]
    | target n =>
      change val t₀ f ≤ Real.exp ((Price.betaLower (some H) T₀ + 1 / ((n : ℝ) + 1)) / D)
      have h0eq : A ⟨0, Nat.succ_pos k⟩ = t₀ := rfl
      rw [← h0eq, hf_at ⟨0, Nat.succ_pos k⟩]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (le_of_lt hD))
      have hbt : betaQ hd (some H) (A ⟨0, Nat.succ_pos k⟩) = Price.betaLower (some H) T₀ := by
        rw [h0eq]; exact betaQ_toQ hd (some H) T₀
      have hn_le : n ≤ nMax := Finset.le_sup (f := fun c => match c with | .target r => r | _ => 0) hc
      have hLM : Ltot / (M : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
        have hM_pos' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        rw [div_le_div_iff₀ hM_pos' (by positivity), one_mul]
        have h1 : Ltot * ((n : ℝ) + 1) ≤ Ltot * ((nMax : ℝ) + 1) := by
          have hLtot_nn : 0 ≤ Ltot := Finset.sum_nonneg fun i _ =>
            mul_nonneg (le_of_lt hD) (Real.log_nonneg (by exact_mod_cast SP.one_le_rank_of_ne_zero (hA_ne i)))
          have hn_r : (n : ℝ) ≤ (nMax : ℝ) := by exact_mod_cast hn_le
          nlinarith
        have h2 : Ltot * ((nMax : ℝ) + 1) ≤ (M : ℝ) := by
          have hceil : Ltot * ((nMax : ℝ) + 1) ≤ (Nat.ceil (Ltot * ((nMax : ℝ) + 1)) : ℝ) := Nat.le_ceil _
          have hmax : (Nat.ceil (Ltot * ((nMax : ℝ) + 1)) : ℝ) ≤ (M : ℝ) :=
            Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (Ltot * ((nMax : ℝ) + 1))))
          linarith
        linarith
      linarith [hu_targ.2]
  -- Compactness gives a global point `f ∈ ⋂ c, condSet c`!
  have hnonempty : (⋂ c : ExtCond K (d := d) (m := m) hd, condSet c).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcov : (Set.univ : Set Box) ⊆ ⋃ c : ExtCond K (d := d) (m := m) hd, (condSet c)ᶜ := by
      intro f _
      by_contra hnot
      have hmem : f ∈ ⋂ c, condSet c := Set.mem_iInter.mpr fun c => by
        by_contra hc; exact hnot (Set.mem_iUnion.mpr ⟨c, hc⟩)
      rw [hempty] at hmem; exact hmem
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun c => (condSet c)ᶜ) (fun c => (hclosed c).isOpen_compl) hcov
    obtain ⟨f, hf⟩ := hfip F
    have hmem := hF (Set.mem_univ f)
    rcases Set.mem_iUnion₂.mp hmem with ⟨c, hcF, hfc⟩
    exact hfc (Set.mem_iInter₂.mp hf c hcF)
  obtain ⟨f, hf⟩ := hnonempty
  have hf_mem : ∀ c, f ∈ condSet c := Set.mem_iInter.mp hf
  let φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K (d + m)) SP :=
    { toRingHom :=
        { toFun := fun a => val a f
          map_zero' := hf_mem .zero
          map_one' := hf_mem .one
          map_add' := fun a b => hf_mem (.add a b)
          map_mul' := fun a b => hf_mem (.mul a b) }
      monotone' := fun {a b} hab => hf_mem (.le a b hab) }
  let H_ext : ScalePrice K (d + m) hd' := ⟨D, hD, φ⟩
  have hExt : Price.Extends (some H) (some H_ext) := by
    intro X hX
    have hrel_ne : (relabelObj K (Fin.castAdd m) X).t ≠ 0 := by
      obtain ⟨ξ₀, hξ₀⟩ := exists_closure_relabel_castAdd_iso (m := m) X
      intro h0
      apply hX
      have hcl0 : (applyClosure (relabelObj K (Fin.castAdd m) X) ξ₀).t = 0 := by
        show closureLift _ ξ₀ (relabelObj K (Fin.castAdd m) X).t = 0
        rw [h0, map_zero]
      obtain ⟨g, hg⟩ := hξ₀.2
      rw [hcl0, map_zero] at hg; exact hg.symm
    exact (scalePrice_eval_eq_iff H_ext hrel_ne (Price.eval (some H) X)).mpr (hf_mem (.ext X hX))
  refine ⟨some H_ext, rfl, hExt, ?_⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hstep : Price.eval (some H_ext) T₀ ≤ Price.betaLower (some H) T₀ + 1 / ((n : ℝ) + 1) :=
      (scalePrice_eval_le_iff H_ext hT₀ _).mpr (hf_mem (.target n))
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hn
      linarith
    linarith
  · exact betaLower_le_eval_of_extends hd (some H) (some H_ext) hExt hT₀

/-! ## Section 4: Main Theorem 3.1 (Parts (0), (1a), (1b), (2)) -/

/-- `relabelObj` is monotone with respect to `MME.TensorObj.Restrict`. -/
private lemma relabel_restrict {K : Type} [Field K] {d₁ d₂ : ℕ}
    (f : Fin d₁ → Fin d₂) {X Y : MME.TensorObj K d₁} (h : MME.TensorObj.Restrict X Y) :
    MME.TensorObj.Restrict (relabelObj K f X) (relabelObj K f Y) := by
  obtain ⟨g, hg⟩ := h
  let G : ∀ s : Fin d₂, (relabelObj K f Y).V s →ₗ[K] (relabelObj K f X).V s := fun s =>
    PiTensorProduct.map (fun i : { i : Fin d₁ // f i = s } => g i.1)
  refine ⟨G, ?_⟩
  show PiTensorProduct.map G (relabelLift f Y Y.t) = relabelLift f X X.t
  rw [← hg]
  have hcomp : PiTensorProduct.map G ∘ₗ relabelLift f Y =
      relabelLift f X ∘ₗ PiTensorProduct.map g := by
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    rw [relabelLift_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, relabelLift_tprod]
    congr 1; funext s
    change PiTensorProduct.map (fun i : { i : Fin d₁ // f i = s } => g i.1)
        (tprod K fun i : { i : Fin d₁ // f i = s } => v i.1) =
      tprod K fun i : { i : Fin d₁ // f i = s } => g i.1 (v i.1)
    exact PiTensorProduct.map_tprod (fun i : { i : Fin d₁ // f i = s } => g i.1) (fun i => v i.1)
  exact LinearMap.congr_fun hcomp Y.t

/-- `relabelObj` preserves nonvanishing of tensors (for `1 < d₁` and `1 < d₂`). -/
private lemma relabel_t_ne_zero {K : Type} [Field K] {d₁ d₂ : ℕ}
    (hd₁ : 1 < d₁) (hd₂ : 1 < d₂) (f : Fin d₁ → Fin d₂)
    {X : MME.TensorObj K d₁} (hX : X.t ≠ 0) :
    (relabelObj K f X).t ≠ 0 := by
  have h1 : MME.TensorObj.Restrict MME.TensorObj.oneObj X :=
    ((MME.TensorQ.tensorStrassen K d₁ hd₁).lower_archimedean (MME.TensorQ.toQ X)).resolve_left
      ((toQ_ne_zero_iff hd₁ X).mpr hX)
  have h2 : MME.TensorObj.Restrict MME.TensorObj.oneObj (relabelObj K f X) :=
    MME.TensorObj.Restrict.trans (relabel_oneObj_iso_of_injective f).2 (relabel_restrict f h1)
  exact t_ne_zero_of_restrict h2 (oneObj_t_ne_zero hd₂)

/-- `relabelObj` along an injective map commutes with finite Kronecker folds up to isomorphism. -/
private lemma relabel_foldl_kron_iso_of_injective {K : Type} [Field K] {d₁ d₂ q : ℕ}
    {f : Fin d₁ → Fin d₂} (hf : Function.Injective f) (g : Fin q → MME.TensorObj K d₁) :
    MME.TensorObj.Isomorphic
      (Fin.foldl q (fun acc r => MME.TensorObj.kron acc (relabelObj K f (g r)))
        MME.TensorObj.oneObj)
      (relabelObj K f
        (Fin.foldl q (fun acc r => MME.TensorObj.kron acc (g r)) MME.TensorObj.oneObj)) := by
  induction q with
  | zero =>
    rw [Fin.foldl_zero, Fin.foldl_zero]
    exact (relabel_oneObj_iso_of_injective f).symm
  | succ q ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    exact (MME.TensorQ.mul_respects_iso (ih fun r => g r.castSucc)
      (MME.TensorObj.Isomorphic.refl _)).trans
        (relabel_kron_iso_of_injective hf _ _).symm

/-- `Price.eval` turns a finite Kronecker fold of nonzero tensors into a finite sum. -/
private lemma price_eval_foldl_kron {K : Type} [Field K] {d k : ℕ} (hd : 1 < d)
    (P : Price K d hd) (f : Fin k → MME.TensorObj K d) (hf : ∀ r : Fin k, (f r).t ≠ 0) :
    P.eval (Fin.foldl k (fun acc r => MME.TensorObj.kron acc (f r)) MME.TensorObj.oneObj) =
      ∑ r : Fin k, P.eval (f r) := by
  induction k with
  | zero =>
    rw [Fin.foldl_zero, Fin.sum_univ_zero]
    have h1 := price_eval_kronPow P MME.TensorObj.oneObj 0
    simpa [kronPow] using h1
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc,
      price_eval_kron P (foldl_kron_t_ne_zero hd fun r => hf r.castSucc) (hf (Fin.last k)),
      ih (fun r => f r.castSucc) (fun r => hf r.castSucc)]

/-- Expanding `(∑ j : Fin s, a j) ^ q` in any commutative semiring as a sum over `Fin q → Fin s`. -/
private lemma sum_pow_fin {R : Type*} [CommSemiring R] {s : ℕ} (a : Fin s → R) (q : ℕ) :
    (∑ j : Fin s, a j) ^ q = ∑ α : Fin q → Fin s, ∏ r : Fin q, a (α r) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    let e : (Fin q → Fin s) × Fin s ≃ (Fin (q + 1) → Fin s) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun α => (Fin.init α, α (Fin.last q))
        left_inv := fun ⟨f, x⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun α => Fin.snoc_init_self α }
    rw [← Fintype.sum_equiv e (fun p => (∏ r : Fin q, a (p.1 r)) * a p.2)
        (fun α => ∏ r : Fin (q + 1), a (α r))]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
    · intro ⟨f, x⟩
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_last]
      congr 1
      refine Finset.prod_congr rfl fun r _ => by rw [Fin.snoc_castSucc]

/-- Part (1a): Attainment of `betaLower` and universal lower bound for extensions. -/
private lemma price_extension_part1a {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) (T : MME.TensorObj K (d + m)) (hT : T.t ≠ 0) :
    (∃ P_ext : Price K (d + m) (by omega),
      P_ext.scale = P.scale ∧ P.Extends P_ext ∧ P_ext.eval T = P.betaLower T) ∧
    (∀ P_ext : Price K (d + m) (by omega), P.Extends P_ext → P.betaLower T ≤ P_ext.eval T) := by
  refine ⟨?_, fun P_ext hExt => betaLower_le_eval_of_extends hd P P_ext hExt hT⟩
  cases P with
  | none =>
    refine ⟨(none : Price K (d + m) (by omega)), rfl, fun _ _ => rfl, ?_⟩
    rw [betaLower_none hd hT]; rfl
  | some H =>
    exact exists_extension_attaining_betaLower_pos hd H T hT

/-- Helper for Part (0): finite-family existence for positive-scale `H` inside `ExtSet`. -/
private lemma exists_extension_finite_pos {K : Type} [Field K] {d m s : ℕ} (hd : 1 < d)
    (H : ScalePrice K d hd) (hs : 0 < s)
    (T' : Fin s → MME.TensorObj K (d + m)) (h' : Fin s → ℝ)
    (hT' : ∀ j : Fin s, (T' j).t ≠ 0)
    (hrhs : ∀ (q : ℕ), 0 < q → ∀ (α : Fin q → Fin s),
      Price.betaLower (some H)
        (Fin.foldl q (fun acc r => MME.TensorObj.kron acc (T' (α r))) MME.TensorObj.oneObj) ≤
        ∑ r : Fin q, h' (α r)) :
    let hd' : 1 < d + m := by omega
    let SP := MME.TensorQ.tensorStrassen K (d + m) hd'
    ∃ φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K (d + m)) SP,
      (∀ X : MME.TensorObj K d, X.t ≠ 0 →
        φ (MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X)) =
          Real.exp (Price.eval (some H) X / H.scale)) ∧
      (∀ j : Fin s, φ (MME.TensorQ.toQ (T' j)) ≤ Real.exp (h' j / H.scale)) := by
  have hd' : 1 < d + m := by omega
  let SP := MME.TensorQ.tensorStrassen K (d + m) hd'
  let D : ℝ := H.scale
  have hD : 0 < D := H.scale_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  let ExtSet : Set (MME.AsymptoticSpectrumPoint (MME.TensorQ K (d + m)) SP) :=
    { φ | ∀ X : MME.TensorObj K d, X.t ≠ 0 →
        φ (MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X)) =
          Real.exp (Price.eval (some H) X / D) }
  have hExtSet_closed : IsClosed ExtSet := by
    have heq : ExtSet = ⋂ (X : MME.TensorObj K d) (_ : X.t ≠ 0),
        { φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K (d + m)) SP |
            φ (MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X)) =
              Real.exp (Price.eval (some H) X / D) } := by
      ext φ; simp [ExtSet]
    rw [heq]
    exact isClosed_iInter fun X => isClosed_iInter fun _ =>
      isClosed_eq (MME.AsymptoticSpectrumPoint.continuous_eval _) continuous_const
  have hExtSet_compact : IsCompact ExtSet := hExtSet_closed.isCompact
  let C : ℝ := (∑ j : Fin s, |h' j|) + 1
  have hC_gt : ∀ j : Fin s, h' j < C := fun j => by
    have h1 : h' j ≤ |h' j| := le_abs_self (h' j)
    have h2 : |h' j| ≤ ∑ l : Fin s, |h' l| :=
      Finset.single_le_sum (fun l _ => abs_nonneg (h' l)) (Finset.mem_univ j)
    dsimp only [C]; linarith
  let c_n : ℕ → Fin s → ℕ := fun n j =>
    Nat.ceil (Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D))
  have hc_pos : ∀ n j, 0 < c_n n j := fun n j =>
    Nat.ceil_pos.mpr (Real.exp_pos _)
  have hc_ge : ∀ n j, Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D) ≤ (c_n n j : ℝ) :=
    fun n j => Nat.le_ceil _
  have hc_le : ∀ n j, (c_n n j : ℝ) ≤ 2 * Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D) :=
    fun n j => by
      have harg : 0 ≤ ((n + 1 : ℕ) : ℝ) * (C - h' j) / D := by
        have := hC_gt j; positivity
      have hexp1 : 1 ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D) := Real.one_le_exp harg
      have hlt := Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos (((n + 1 : ℕ) : ℝ) * (C - h' j) / D)))
      dsimp only [c_n]; linarith
  let U : ℕ → MME.TensorObj K (d + m) := fun n =>
    MME.TensorObj.bigAdd (fun j : Fin s =>
      MME.TensorObj.kron (MME.TensorObj.diagObj K (d + m) (c_n n j)) (kronPow (T' j) (n + 1)))
  have hU_toQ : ∀ n : ℕ, MME.TensorQ.toQ (U n) =
      ∑ j : Fin s, ((c_n n j : ℕ) : MME.TensorQ K (d + m)) * (MME.TensorQ.toQ (T' j)) ^ (n + 1) :=
    fun n => by
      dsimp only [U]
      rw [bigAdd_toQ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← MME.TensorQ.toQ_mul, toQ_diagObj, kronPow_toQ]
  have hU_ge_term : ∀ n j, SP.le
      (((c_n n j : ℕ) : MME.TensorQ K (d + m)) * (MME.TensorQ.toQ (T' j)) ^ (n + 1))
      (MME.TensorQ.toQ (U n)) := fun n j => by
    rw [hU_toQ n]
    exact single_le_sum_strassen SP Finset.univ
      (fun l => ((c_n n l : ℕ) : MME.TensorQ K (d + m)) * (MME.TensorQ.toQ (T' l)) ^ (n + 1))
      (Finset.mem_univ j)
  have hU_ne : ∀ n : ℕ, (U n).t ≠ 0 := fun n => by
    rw [← toQ_ne_zero_iff hd']
    let j₀ : Fin s := ⟨0, hs⟩
    have hterm_ne : (((c_n n j₀ : ℕ) : MME.TensorQ K (d + m)) *
        (MME.TensorQ.toQ (T' j₀)) ^ (n + 1)) ≠ 0 := by
      let _ := SP.toNoZeroDivisors
      refine mul_ne_zero ?_ (SP.pow_ne_zero (n + 1) ((toQ_ne_zero_iff hd' (T' j₀)).mpr (hT' j₀)))
      rw [← toQ_diagObj (d + m) (c_n n j₀)]
      exact (toQ_ne_zero_iff hd' _).mpr (diagObj_t_ne_zero hd' (hc_pos n j₀))
    intro h0
    have h1 : SP.le 1 (((c_n n j₀ : ℕ) : MME.TensorQ K (d + m)) *
        (MME.TensorQ.toQ (T' j₀)) ^ (n + 1)) :=
      (SP.lower_archimedean _).resolve_left hterm_ne
    exact SP.not_le_one_zero (h0 ▸ SP.le_trans _ _ _ h1 (hU_ge_term n j₀))
  -- Upper bound on `betaLower (U n)`
  have hbeta_U : ∀ n : ℕ, Price.betaLower (some H) (U n) ≤
      ((n + 1 : ℕ) : ℝ) * C + D * Real.log (2 * (s : ℝ)) := fun n => by
    refine csSup_le (betaLower_set_nonempty hd (some H) (hU_ne n)) ?_
    rintro r ⟨q, hq, ξ, hξ, rfl⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    let eα : Fin (Fintype.card (Fin q → Fin s)) ≃ (Fin q → Fin s) :=
      (Fintype.equivFin (Fin q → Fin s)).symm
    let W_α : (Fin q → Fin s) → MME.TensorObj K (d + m) := fun α =>
      kronPow (Fin.foldl q (fun acc r => MME.TensorObj.kron acc (T' (α r))) MME.TensorObj.oneObj)
        (n + 1)
    have htoQ_pow : MME.TensorQ.toQ (kronPow (U n) q) =
        ∑ a : Fin (Fintype.card (Fin q → Fin s)),
          ((∏ r : Fin q, c_n n (eα a r) : ℕ) : MME.TensorQ K (d + m)) *
            MME.TensorQ.toQ (W_α (eα a)) := by
      rw [kronPow_toQ, hU_toQ n, sum_pow_fin]
      rw [Fintype.sum_equiv eα
        (fun a => ((∏ r : Fin q, c_n n (eα a r) : ℕ) : MME.TensorQ K (d + m)) *
          MME.TensorQ.toQ (W_α (eα a)))
        (fun α => ∏ r : Fin q,
          (((c_n n (α r) : ℕ) : MME.TensorQ K (d + m)) * (MME.TensorQ.toQ (T' (α r))) ^ (n + 1)))]
      intro a
      dsimp only [W_α]
      rw [kronPow_toQ, foldl_kron_toQ, Finset.prod_mul_distrib, Nat.cast_prod, Finset.prod_pow]
    have hexp := exp_closure_linComb_bound hd H
      (fun a => ∏ r : Fin q, c_n n (eα a r)) (fun a => W_α (eα a)) htoQ_pow ξ hξ
    have hsum_eq :
        ∑ a : Fin (Fintype.card (Fin q → Fin s)),
          ((∏ r : Fin q, c_n n (eα a r) : ℕ) : ℝ) *
            Real.exp (Price.betaLower (some H) (W_α (eα a)) / D) =
        ∑ α : Fin q → Fin s,
          (∏ r : Fin q, (c_n n (α r) : ℝ)) *
            Real.exp (Price.betaLower (some H) (W_α α) / D) := by
      refine Fintype.sum_equiv eα _ _ fun a => ?_
      rw [Nat.cast_prod]
    have hterm_le : ∀ α : Fin q → Fin s,
        (∏ r : Fin q, (c_n n (α r) : ℝ)) *
          Real.exp (Price.betaLower (some H) (W_α α) / D) ≤
        (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) ^ q := fun α => by
      have hfold_ne : (Fin.foldl q (fun acc r => MME.TensorObj.kron acc (T' (α r)))
          MME.TensorObj.oneObj).t ≠ 0 :=
        foldl_kron_t_ne_zero hd' fun r => hT' (α r)
      have hW_beta : Price.betaLower (some H) (W_α α) ≤
          ((n + 1 : ℕ) : ℝ) * ∑ r : Fin q, h' (α r) := by
        dsimp only [W_α]
        rw [betaLower_kronPow hd (some H) hfold_ne (n + 1)]
        exact mul_le_mul_of_nonneg_left (hrhs q hq α) (Nat.cast_nonneg _)
      have hexp_W : Real.exp (Price.betaLower (some H) (W_α α) / D) ≤
          ∏ r : Fin q, Real.exp (((n + 1 : ℕ) : ℝ) * h' (α r) / D) := by
        rw [← Real.exp_sum]
        refine Real.exp_le_exp.mpr ?_
        have hsum_div : (∑ r : Fin q, ((n + 1 : ℕ) : ℝ) * h' (α r) / D) =
            ((n + 1 : ℕ) : ℝ) * (∑ r : Fin q, h' (α r)) / D := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [hsum_div]
        exact div_le_div_of_nonneg_right hW_beta (le_of_lt hD)
      calc (∏ r : Fin q, (c_n n (α r) : ℝ)) * Real.exp (Price.betaLower (some H) (W_α α) / D)
          ≤ (∏ r : Fin q, (c_n n (α r) : ℝ)) *
              (∏ r : Fin q, Real.exp (((n + 1 : ℕ) : ℝ) * h' (α r) / D)) :=
            mul_le_mul_of_nonneg_left hexp_W (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
        _ = ∏ r : Fin q, ((c_n n (α r) : ℝ) * Real.exp (((n + 1 : ℕ) : ℝ) * h' (α r) / D)) :=
            (Finset.prod_mul_distrib).symm
        _ ≤ ∏ _ : Fin q, (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) := by
            refine Finset.prod_le_prod
              (fun r _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
              (fun r _ => ?_)
            calc (c_n n (α r) : ℝ) * Real.exp (((n + 1 : ℕ) : ℝ) * h' (α r) / D)
                ≤ (2 * Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' (α r)) / D)) *
                    Real.exp (((n + 1 : ℕ) : ℝ) * h' (α r) / D) :=
                  mul_le_mul_of_nonneg_right (hc_le n (α r)) (le_of_lt (Real.exp_pos _))
              _ = 2 * Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' (α r)) / D +
                    ((n + 1 : ℕ) : ℝ) * h' (α r) / D) := by rw [mul_assoc, ← Real.exp_add]
              _ = 2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D) := by congr 2; ring
        _ = (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) ^ q := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have htot : Real.exp (Price.eval (some H) (applyClosure (kronPow (U n) q) ξ) / D) ≤
        (2 * (s : ℝ)) ^ q * Real.exp ((q : ℝ) * (((n + 1 : ℕ) : ℝ) * C / D)) := by
      calc Real.exp (Price.eval (some H) (applyClosure (kronPow (U n) q) ξ) / D)
          ≤ ∑ α : Fin q → Fin s,
              (∏ r : Fin q, (c_n n (α r) : ℝ)) *
                Real.exp (Price.betaLower (some H) (W_α α) / D) := by
            rw [← hsum_eq]; exact hexp
        _ ≤ ∑ _ : Fin q → Fin s, (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) ^ q :=
            Finset.sum_le_sum fun α _ => hterm_le α
        _ = (Fintype.card (Fin q → Fin s) : ℝ) *
              (2 * Real.exp (((n + 1 : ℕ) : ℝ) * C / D)) ^ q := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (2 * (s : ℝ)) ^ q * Real.exp ((q : ℝ) * (((n + 1 : ℕ) : ℝ) * C / D)) := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
              mul_pow, ← Real.exp_nat_mul]
            ring
    have hlog := Real.log_le_log (Real.exp_pos _) htot
    rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_pow, Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hD)
    rw [mul_div_cancel₀ _ (ne_of_gt hD)] at hmul
    have hrhs_eq : D * ((q : ℝ) * Real.log (2 * (s : ℝ)) +
        (q : ℝ) * (((n + 1 : ℕ) : ℝ) * C / D)) =
        (q : ℝ) * (((n + 1 : ℕ) : ℝ) * C + D * Real.log (2 * (s : ℝ))) := by
      field_simp [ne_of_gt hD]; ring
    rw [hrhs_eq] at hmul
    exact (div_le_iff₀ hq_pos).mpr (by linarith)
  -- For each `n`, pick a scale-`D` extension attaining `betaLower (U n)`
  have hex_n : ∀ n : ℕ, ∃ φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K (d + m)) SP,
      φ ∈ ExtSet ∧
      ∀ j : Fin s, φ (MME.TensorQ.toQ (T' j)) ≤
        Real.exp (h' j / D + Real.log (2 * (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) := fun n => by
    obtain ⟨P_n, hscale_n, hExt_n, heval_n⟩ :=
      exists_extension_attaining_betaLower_pos hd H (U n) (hU_ne n)
    cases P_n with
    | none =>
      exact absurd hscale_n (ne_of_lt hD)
    | some H_n =>
      have hHn_scale : H_n.scale = D := hscale_n
      refine ⟨H_n.point, ?_, ?_⟩
      · intro X hX
        have hrel_ne := relabel_t_ne_zero hd hd' (Fin.castAdd m) hX
        have heq := (scalePrice_eval_eq_iff H_n hrel_ne (Price.eval (some H) X)).mp (hExt_n X hX)
        rwa [hHn_scale] at heq
      · intro j
        have hφU : H_n.point (MME.TensorQ.toQ (U n)) ≤
            Real.exp ((((n + 1 : ℕ) : ℝ) * C + D * Real.log (2 * (s : ℝ))) / D) := by
          have := (scalePrice_eval_le_iff H_n (hU_ne n)
            (((n + 1 : ℕ) : ℝ) * C + D * Real.log (2 * (s : ℝ)))).mp
            (heval_n ▸ hbeta_U n)
          rwa [hHn_scale] at this
        have hmono : (c_n n j : ℝ) * (H_n.point (MME.TensorQ.toQ (T' j))) ^ (n + 1) ≤
            H_n.point (MME.TensorQ.toQ (U n)) := by
          have h := H_n.point.monotone' (hU_ge_term n j)
          change H_n.point _ ≤ H_n.point _ at h
          simpa [map_mul, map_pow, map_natCast] using h
        have hφT_pos : 0 < H_n.point (MME.TensorQ.toQ (T' j)) :=
          lt_of_lt_of_le zero_lt_one
            (spectrumPoint_ge_one H_n.point ((toQ_ne_zero_iff hd' (T' j)).mpr (hT' j)))
        have hcomb : Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D) *
            (H_n.point (MME.TensorQ.toQ (T' j))) ^ (n + 1) ≤
            Real.exp (((n + 1 : ℕ) : ℝ) * C / D) * (2 * (s : ℝ)) := by
          have hrhs_rew : Real.exp ((((n + 1 : ℕ) : ℝ) * C + D * Real.log (2 * (s : ℝ))) / D) =
              Real.exp (((n + 1 : ℕ) : ℝ) * C / D) * (2 * (s : ℝ)) := by
            rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hD), Real.exp_add,
              Real.exp_log (by positivity)]
          calc Real.exp (((n + 1 : ℕ) : ℝ) * (C - h' j) / D) *
                (H_n.point (MME.TensorQ.toQ (T' j))) ^ (n + 1)
              ≤ (c_n n j : ℝ) * (H_n.point (MME.TensorQ.toQ (T' j))) ^ (n + 1) :=
                mul_le_mul_of_nonneg_right (hc_ge n j) (pow_nonneg (le_of_lt hφT_pos) _)
            _ ≤ H_n.point (MME.TensorQ.toQ (U n)) := hmono
            _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * C / D) * (2 * (s : ℝ)) := hrhs_rew ▸ hφU
        have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos hφT_pos _)) hcomb
        rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos hφT_pos _)),
          Real.log_exp, Real.log_pow,
          Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity), Real.log_exp] at hlog
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hdiff : ((n + 1 : ℕ) : ℝ) * C / D - ((n + 1 : ℕ) : ℝ) * (C - h' j) / D =
            ((n + 1 : ℕ) : ℝ) * (h' j / D) := by ring
        have hlog_le : Real.log (H_n.point (MME.TensorQ.toQ (T' j))) ≤
            h' j / D + Real.log (2 * (s : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
          have h1 : ((n + 1 : ℕ) : ℝ) * Real.log (H_n.point (MME.TensorQ.toQ (T' j))) ≤
              ((n + 1 : ℕ) : ℝ) * (h' j / D) + Real.log (2 * (s : ℝ)) := by linarith
          have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hn1_pos)
          rw [mul_div_cancel_left₀ _ (ne_of_gt hn1_pos), add_div,
            mul_div_cancel_left₀ _ (ne_of_gt hn1_pos)] at h2
          exact h2
        exact (Real.log_le_iff_le_exp hφT_pos).mp hlog_le
  choose φ hφ_mem hφ_le using hex_n
  -- Pass to a cluster point of `φ` in the compact set `ExtSet`
  have hle_prin : Filter.map φ atTop ≤ 𝓟 ExtSet :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hφ_mem))
  obtain ⟨φ₀, hφ₀_mem, hcp⟩ := hExtSet_compact hle_prin
  refine ⟨φ₀, hφ₀_mem, fun j => ?_⟩
  by_contra hgt
  push Not at hgt
  let mid : ℝ := (Real.exp (h' j / D) + φ₀ (MME.TensorQ.toQ (T' j))) / 2
  have hmid1 : Real.exp (h' j / D) < mid := by dsimp only [mid]; linarith
  have hmid2 : mid < φ₀ (MME.TensorQ.toQ (T' j)) := by dsimp only [mid]; linarith
  have hgtend : Tendsto
      (fun n : ℕ => Real.exp (h' j / D + Real.log (2 * (s : ℝ)) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (Real.exp (h' j / D))) := by
    have h0 : Tendsto (fun n : ℕ => Real.log (2 * (s : ℝ)) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have hsucc : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop hsucc
    have harg : Tendsto (fun n : ℕ => h' j / D + Real.log (2 * (s : ℝ)) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (h' j / D)) := by
      simpa using (tendsto_const_nhds (x := h' j / D)).add h0
    exact Real.continuous_exp.continuousAt.tendsto.comp harg
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      Real.exp (h' j / D + Real.log (2 * (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) < mid :=
    (tendsto_order.mp hgtend).2 mid hmid1
  have hnhds : { ψ : MME.AsymptoticSpectrumPoint (MME.TensorQ K (d + m)) SP |
      mid < ψ (MME.TensorQ.toQ (T' j)) } ∈ 𝓝 φ₀ :=
    (isOpen_lt continuous_const (MME.AsymptoticSpectrumPoint.continuous_eval _)).mem_nhds hmid2
  have hfreq : ∃ᶠ n : ℕ in atTop, mid < φ n (MME.TensorQ.toQ (T' j)) := by
    have := (clusterPt_iff_frequently.mp hcp) _ hnhds
    exact Filter.frequently_map.mp this
  obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually hev_lt).exists
  linarith [hφ_le n j]

/-- Part (0) (universe-polymorphic in `ι`): Main extension characterization. -/
private lemma price_extension_main_univ.{u} {K : Type} [Field K] {d m : ℕ} (hd : 1 < d)
    (P : Price K d hd) {ι : Type u} (T : ι → MME.TensorObj K (d + m)) (h : ι → ℝ)
    (hT : ∀ i : ι, (T i).t ≠ 0) :
    (∃ P_ext : Price K (d + m) (by omega),
      P_ext.scale = P.scale ∧ P.Extends P_ext ∧ ∀ i : ι, P_ext.eval (T i) ≤ h i) ↔
    (∀ (k : ℕ), 0 < k → ∀ (idx : Fin k → ι),
      P.betaLower
        (Fin.foldl k (fun acc r => MME.TensorObj.kron acc (T (idx r))) MME.TensorObj.oneObj) ≤
        ∑ r : Fin k, h (idx r)) := by
  have hd' : 1 < d + m := by omega
  constructor
  · rintro ⟨P_ext, _, hExt, hle⟩ k _ idx
    have hfold_ne : (Fin.foldl k (fun acc r => MME.TensorObj.kron acc (T (idx r)))
        MME.TensorObj.oneObj).t ≠ 0 :=
      foldl_kron_t_ne_zero hd' fun r => hT (idx r)
    calc P.betaLower
          (Fin.foldl k (fun acc r => MME.TensorObj.kron acc (T (idx r))) MME.TensorObj.oneObj)
        ≤ P_ext.eval
            (Fin.foldl k (fun acc r => MME.TensorObj.kron acc (T (idx r))) MME.TensorObj.oneObj) :=
          betaLower_le_eval_of_extends hd P P_ext hExt hfold_ne
      _ = ∑ r : Fin k, P_ext.eval (T (idx r)) :=
          price_eval_foldl_kron hd' P_ext (fun r => T (idx r)) (fun r => hT (idx r))
      _ ≤ ∑ r : Fin k, h (idx r) := Finset.sum_le_sum fun r _ => hle (idx r)
  · intro hrhs
    cases P with
    | none =>
      refine ⟨(none : Price K (d + m) hd'), rfl, fun _ _ => rfl, fun i => ?_⟩
      have h1 := hrhs 1 Nat.one_pos (fun _ => i)
      rw [betaLower_none hd (foldl_kron_t_ne_zero hd' fun _ => hT i)] at h1
      simpa [Price.eval] using h1
    | some H =>
      let SP := MME.TensorQ.tensorStrassen K (d + m) hd'
      let D : ℝ := H.scale
      have hD : 0 < D := H.scale_pos
      let ExtSet : Set (MME.AsymptoticSpectrumPoint (MME.TensorQ K (d + m)) SP) :=
        { φ | ∀ X : MME.TensorObj K d, X.t ≠ 0 →
            φ (MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X)) =
              Real.exp (Price.eval (some H) X / D) }
      have hExtSet_closed : IsClosed ExtSet := by
        have heq : ExtSet = ⋂ (X : MME.TensorObj K d) (_ : X.t ≠ 0),
            { φ : MME.AsymptoticSpectrumPoint (MME.TensorQ K (d + m)) SP |
                φ (MME.TensorQ.toQ (relabelObj K (Fin.castAdd m) X)) =
                  Real.exp (Price.eval (some H) X / D) } := by
          ext φ; simp [ExtSet]
        rw [heq]
        exact isClosed_iInter fun X => isClosed_iInter fun _ =>
          isClosed_eq (MME.AsymptoticSpectrumPoint.continuous_eval _) continuous_const
      have hExtSet_compact : IsCompact ExtSet := hExtSet_closed.isCompact
      let K_i : ι → Set (MME.AsymptoticSpectrumPoint (MME.TensorQ K (d + m)) SP) :=
        fun i => { φ | φ (MME.TensorQ.toQ (T i)) ≤ Real.exp (h i / D) }
      have hKi_closed : ∀ i : ι, IsClosed (K_i i) := fun i =>
        isClosed_le (MME.AsymptoticSpectrumPoint.continuous_eval _) continuous_const
      -- Finite intersection property inside `ExtSet`
      have hfip : ∀ F : Finset ι, (ExtSet ∩ ⋂ i ∈ F, K_i i).Nonempty := fun F => by
        by_cases hF : F.Nonempty
        · let s : ℕ := F.card
          have hs : 0 < s := F.card_pos.mpr hF
          let e : Fin s ≃ { i : ι // i ∈ F } :=
            (Fintype.equivFinOfCardEq (show Fintype.card { i : ι // i ∈ F } = s by simp [s])).symm
          obtain ⟨φ, hφ_ext, hφ_le⟩ := exists_extension_finite_pos hd H hs
            (fun j => T (e j).1) (fun j => h (e j).1) (fun j => hT (e j).1)
            (fun q hq α => hrhs q hq (fun r => (e (α r)).1))
          refine ⟨φ, hφ_ext, Set.mem_iInter₂.mpr fun i hi => ?_⟩
          have hjeq : (e (e.symm ⟨i, hi⟩)).1 = i := by simp
          simpa [K_i, hjeq] using hφ_le (e.symm ⟨i, hi⟩)
        · rw [Finset.not_nonempty_iff_eq_empty] at hF
          subst hF
          obtain ⟨P_ext, hscale, hExt, _⟩ :=
            exists_extension_attaining_betaLower_pos hd H MME.TensorObj.oneObj (oneObj_t_ne_zero hd')
          cases P_ext with
          | none => exact absurd hscale (ne_of_lt hD)
          | some H_ext =>
            have hHs : H_ext.scale = D := hscale
            refine ⟨H_ext.point, ?_, by simp⟩
            intro X hX
            have hrel_ne := relabel_t_ne_zero hd hd' (Fin.castAdd m) hX
            have heq := (scalePrice_eval_eq_iff H_ext hrel_ne (Price.eval (some H) X)).mp (hExt X hX)
            rwa [hHs] at heq
      -- Compactness gives a global point `φ ∈ ExtSet ∩ ⋂ i, K_i i`
      have hnonempty : (ExtSet ∩ ⋂ i : ι, K_i i).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hcov : ExtSet ⊆ ⋃ i : ι, (K_i i)ᶜ := by
          intro φ hφ
          by_contra hnot
          have hmem : φ ∈ ExtSet ∩ ⋂ i : ι, K_i i :=
            ⟨hφ, Set.mem_iInter.mpr fun i => by
              by_contra hi; exact hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩
          rw [hempty] at hmem; exact hmem
        obtain ⟨F, hF⟩ := hExtSet_compact.elim_finite_subcover
          (fun i => (K_i i)ᶜ) (fun i => (hKi_closed i).isOpen_compl) hcov
        obtain ⟨φ, hφ_ext, hφ_F⟩ := hfip F
        rcases Set.mem_iUnion₂.mp (hF hφ_ext) with ⟨i, hiF, hφi⟩
        exact hφi (Set.mem_iInter₂.mp hφ_F i hiF)
      obtain ⟨φ, hφ_ext, hφ_all⟩ := hnonempty
      let H_ext : ScalePrice K (d + m) hd' := ⟨D, hD, φ⟩
      refine ⟨some H_ext, rfl, ?_, ?_⟩
      · intro X hX
        exact (scalePrice_eval_eq_iff H_ext (relabel_t_ne_zero hd hd' (Fin.castAdd m) hX)
          (Price.eval (some H) X)).mpr (hφ_ext X hX)
      · intro i
        exact (scalePrice_eval_le_iff H_ext (hT i) (h i)).mpr (Set.mem_iInter.mp hφ_all i)

/-- Part (1b): Finite nonnegative combinations dominating `P` on `d` sites dominate an extension. -/
private lemma price_extension_part1b {K : Type} [Field K] {d m k : ℕ} (hd : 1 < d)
    (P : Price K d hd) (w : Fin k → ℝ) (P_e : Fin k → Price K (d + m) (by omega))
    (hw : ∀ e : Fin k, 0 ≤ w e)
    (hdom : ∀ X : MME.TensorObj K d, X.t ≠ 0 →
      P.eval X ≤ ∑ e : Fin k, w e * (P_e e).eval (relabelObj K (Fin.castAdd m) X)) :
    ∃ P_ext : Price K (d + m) (by omega),
      P_ext.scale = P.scale ∧ P.Extends P_ext ∧
      ∀ X : MME.TensorObj K (d + m), X.t ≠ 0 →
        P_ext.eval X ≤ ∑ e : Fin k, w e * (P_e e).eval X := by
  have hd' : 1 < d + m := by omega
  let ι := { X : MME.TensorObj K (d + m) // X.t ≠ 0 }
  obtain ⟨P_ext, hscale, hExt, hle⟩ :=
    (price_extension_main_univ.{1} hd P (ι := ι) (fun i => i.1)
      (fun i => ∑ e : Fin k, w e * (P_e e).eval i.1) (fun i => i.2)).mpr (by
      intro q _ idx
      let Z := Fin.foldl q (fun acc r => MME.TensorObj.kron acc (idx r).1) MME.TensorObj.oneObj
      have hZ : Z.t ≠ 0 := foldl_kron_t_ne_zero hd' fun r => (idx r).2
      refine csSup_le (betaLower_set_nonempty hd P hZ) ?_
      rintro r ⟨n, hn, ξ, hξ, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : P.eval (applyClosure (kronPow Z n) ξ) ≤
          ∑ e : Fin k, w e * (P_e e).eval (kronPow Z n) := by
        calc P.eval (applyClosure (kronPow Z n) ξ)
            ≤ ∑ e : Fin k, w e * (P_e e).eval
                (relabelObj K (Fin.castAdd m) (applyClosure (kronPow Z n) ξ)) := hdom _ hξ
          _ ≤ ∑ e : Fin k, w e * (P_e e).eval (kronPow Z n) := by
              refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e)
              exact price_eval_mono (P_e e) (restrict_relabel_applyClosure (kronPow Z n) ξ)
                (relabel_t_ne_zero hd hd' (Fin.castAdd m) hξ)
      have h2 : ∑ e : Fin k, w e * (P_e e).eval (kronPow Z n) =
          (n : ℝ) * ∑ r : Fin q, ∑ e : Fin k, w e * (P_e e).eval (idx r).1 := by
        have hstep : ∀ e : Fin k, (P_e e).eval (kronPow Z n) =
            (n : ℝ) * ∑ r : Fin q, (P_e e).eval (idx r).1 := fun e => by
          rw [price_eval_kronPow (P_e e) Z n,
            price_eval_foldl_kron hd' (P_e e) (fun r => (idx r).1) (fun r => (idx r).2)]
        simp_rw [hstep]
        calc ∑ e : Fin k, w e * ((n : ℝ) * ∑ r : Fin q, (P_e e).eval (idx r).1)
            = (n : ℝ) * ∑ e : Fin k, ∑ r : Fin q, w e * (P_e e).eval (idx r).1 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => by ring
          _ = (n : ℝ) * ∑ r : Fin q, ∑ e : Fin k, w e * (P_e e).eval (idx r).1 := by
                rw [Finset.sum_comm]
      exact (div_le_iff₀ hn_pos).mpr (by linarith))
  exact ⟨P_ext, hscale, hExt, fun X hX => hle ⟨X, hX⟩⟩

/-- Part (2): Amalgamation of prices `P1` on `d + a` sites and `P2` on `d + b` sites over `d` sites. -/
private lemma price_amalgamation_part2 {K : Type} [Field K] {d a b : ℕ} (hd : 1 < d)
    (P : Price K d hd)
    (P1 : Price K (d + a) (by omega)) (P2 : Price K (d + b) (by omega))
    (h1 : P.Extends P1) (h2 : P.Extends P2) :
    let f2 : Fin (d + b) → Fin (d + a + b) :=
      Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
    ∃ Q : Price K (d + a + b) (by omega),
      Q.scale = P1.scale ∧ P1.Extends Q ∧
      ∀ X : MME.TensorObj K (d + b), X.t ≠ 0 →
        Q.eval (relabelObj K f2 X) ≤ P2.eval X := by
  have hd_a : 1 < d + a := by omega
  have hd_b : 1 < d + b := by omega
  have hd_ab : 1 < d + a + b := by omega
  let f2 : Fin (d + b) → Fin (d + a + b) :=
    Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
  have hf2_inj : Function.Injective f2 := f2_injective d a b
  let ι := { X : MME.TensorObj K (d + b) // X.t ≠ 0 }
  obtain ⟨Q, hscale, hExt, hle⟩ :=
    (price_extension_main_univ.{1} hd_a P1 (m := b) (ι := ι)
      (fun i => relabelObj K f2 i.1) (fun i => P2.eval i.1)
      (fun i => relabel_t_ne_zero hd_b hd_ab f2 i.2)).mpr (by
      intro q _ idx
      let Z_b := Fin.foldl q (fun acc r => MME.TensorObj.kron acc (idx r).1) MME.TensorObj.oneObj
      let Z_ab := Fin.foldl q (fun acc r => MME.TensorObj.kron acc (relabelObj K f2 (idx r).1))
        MME.TensorObj.oneObj
      have hZ_b : Z_b.t ≠ 0 := foldl_kron_t_ne_zero hd_b fun r => (idx r).2
      have htoQ : MME.TensorQ.toQ Z_ab = MME.TensorQ.toQ (relabelObj K f2 Z_b) :=
        Quotient.sound (relabel_foldl_kron_iso_of_injective hf2_inj (fun r => (idx r).1))
      rw [betaLower_congr_toQ hd_a P1 htoQ]
      refine csSup_le (betaLower_set_nonempty hd_a P1 (relabel_t_ne_zero hd_b hd_ab f2 hZ_b)) ?_
      rintro r ⟨n, hn, ξ, hξ, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hiso_pow : MME.TensorObj.Isomorphic (relabelObj K f2 (kronPow Z_b n))
          (kronPow (relabelObj K f2 Z_b) n) :=
        relabel_kronPow_iso_of_injective hf2_inj Z_b n
      obtain ⟨ξ', hξ'⟩ := applyClosure_restrict hiso_pow.2 ξ
      obtain ⟨η, hη⟩ := applyClosure_relabel_f2 (kronPow Z_b n) ξ'
      let W : MME.TensorObj K d := applyClosure (kronPow Z_b n) η
      have hR : MME.TensorObj.Restrict (applyClosure (kronPow (relabelObj K f2 Z_b) n) ξ)
          (relabelObj K (Fin.castAdd a) W) :=
        MME.TensorObj.Restrict.trans hξ' hη.1
      have hrelW_ne : (relabelObj K (Fin.castAdd a) W).t ≠ 0 := t_ne_zero_of_restrict hR hξ
      have hW_ne : W.t ≠ 0 := by
        intro h0
        apply hrelW_ne
        show relabelLift (Fin.castAdd a) W W.t = 0
        rw [h0, map_zero]
      have hchain : P1.eval (applyClosure (kronPow (relabelObj K f2 Z_b) n) ξ) ≤
          (n : ℝ) * ∑ r : Fin q, P2.eval (idx r).1 := by
        calc P1.eval (applyClosure (kronPow (relabelObj K f2 Z_b) n) ξ)
            ≤ P1.eval (relabelObj K (Fin.castAdd a) W) := price_eval_mono P1 hR hξ
          _ = P.eval W := h1 W hW_ne
          _ = P2.eval (relabelObj K (Fin.castAdd b) W) := (h2 W hW_ne).symm
          _ ≤ P2.eval (kronPow Z_b n) :=
              price_eval_mono P2 (restrict_relabel_applyClosure (kronPow Z_b n) η)
                (relabel_t_ne_zero hd hd_b (Fin.castAdd b) hW_ne)
          _ = (n : ℝ) * P2.eval Z_b := price_eval_kronPow P2 Z_b n
          _ = (n : ℝ) * ∑ r : Fin q, P2.eval (idx r).1 := by
              rw [price_eval_foldl_kron hd_b P2 (fun r => (idx r).1) (fun r => (idx r).2)]
      exact (div_le_iff₀ hn_pos).mpr (by linarith))
  exact ⟨Q, hscale, hExt, fun X hX => hle ⟨X, hX⟩⟩

end SimpleOmega94.PriceExtension

open SimpleOmega94 in
theorem solution :
    -- (0) Main extension characterization
    (∀ (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) (P : Price K d hd)
        {ι : Type} (T : ι → MME.TensorObj K (d + m)) (h : ι → ℝ),
      (∀ i : ι, (T i).t ≠ 0) →
      ((∃ P_ext : Price K (d + m) (by omega),
          P_ext.scale = P.scale ∧ P.Extends P_ext ∧ ∀ i : ι, P_ext.eval (T i) ≤ h i) ↔
        (∀ (k : ℕ), 0 < k → ∀ (idx : Fin k → ι),
          P.betaLower
            (Fin.foldl k (fun acc r => MME.TensorObj.kron acc (T (idx r))) MME.TensorObj.oneObj) ≤
            ∑ r : Fin k, h (idx r)))) ∧
    -- (1a) Attainment of `betaLower` and universal lower bound for extensions
    (∀ (K : Type) [Field K] {d m : ℕ} (hd : 1 < d) (P : Price K d hd)
        (T : MME.TensorObj K (d + m)),
      T.t ≠ 0 →
      (∃ P_ext : Price K (d + m) (by omega),
        P_ext.scale = P.scale ∧ P.Extends P_ext ∧ P_ext.eval T = P.betaLower T) ∧
      (∀ P_ext : Price K (d + m) (by omega), P.Extends P_ext → P.betaLower T ≤ P_ext.eval T)) ∧
    -- (1b) Finite nonnegative combinations dominating `P` on `d` sites dominate an extension
    (∀ (K : Type) [Field K] {d m k : ℕ} (hd : 1 < d) (P : Price K d hd)
        (w : Fin k → ℝ) (P_e : Fin k → Price K (d + m) (by omega)),
      (∀ e : Fin k, 0 ≤ w e) →
      (∀ X : MME.TensorObj K d, X.t ≠ 0 →
        P.eval X ≤ ∑ e : Fin k, w e * (P_e e).eval (relabelObj K (Fin.castAdd m) X)) →
      ∃ P_ext : Price K (d + m) (by omega),
        P_ext.scale = P.scale ∧ P.Extends P_ext ∧
        ∀ X : MME.TensorObj K (d + m), X.t ≠ 0 →
          P_ext.eval X ≤ ∑ e : Fin k, w e * (P_e e).eval X) ∧
    -- (2) Amalgamation of prices `P1` on `d + a` sites and `P2` on `d + b` sites over `d` sites
    (∀ (K : Type) [Field K] {d a b : ℕ} (hd : 1 < d) (P : Price K d hd)
        (P1 : Price K (d + a) (by omega)) (P2 : Price K (d + b) (by omega)),
      P.Extends P1 → P.Extends P2 →
      let f2 : Fin (d + b) → Fin (d + a + b) :=
        Fin.addCases (fun i => Fin.castAdd b (Fin.castAdd a i)) (fun j => Fin.natAdd (d + a) j)
      ∃ Q : Price K (d + a + b) (by omega),
        Q.scale = P1.scale ∧ P1.Extends Q ∧
        ∀ X : MME.TensorObj K (d + b), X.t ≠ 0 →
          Q.eval (relabelObj K f2 X) ≤ P2.eval X) :=
  ⟨fun _ _ _ _ hd P _ T h hT =>
      SimpleOmega94.PriceExtension.price_extension_main_univ.{0} hd P T h hT,
   fun _ _ _ _ hd P T hT =>
      SimpleOmega94.PriceExtension.price_extension_part1a hd P T hT,
   fun _ _ _ _ _ hd P w P_e hw hdom =>
      SimpleOmega94.PriceExtension.price_extension_part1b hd P w P_e hw hdom,
   fun _ _ _ _ _ hd P P1 P2 h1 h2 =>
      SimpleOmega94.PriceExtension.price_amalgamation_part2 hd P P1 P2 h1 h2⟩
