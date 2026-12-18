-- Prove2me | solution 1 for MixedTomoReduction.lemma_3_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:37:10.823502+00:00
-- url     : https://prove2.me/submissions/a7e27294-bbcd-4361-8dbb-1248f56ff2bf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur
import Theorems.hex_5e.hex_08.Thm_MixedTomoReduction_lemma_3_2

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

section L62part
open Classical

namespace MixedTomoReduction

/-- Cells of a diagram in `partitions n d` lie in the box `[0, d) × [0, n)`. -/
lemma l62_cells_box {n d : ℕ} (L : YoungDiagram) (hL : L ∈ partitions n d) :
    ∀ c ∈ L.cells, c.1 < d ∧ c.2 < n := by
  unfold partitions at hL
  rw [Finset.mem_filter] at hL
  have h1 := hL.1
  unfold diagramsInBox at h1
  obtain ⟨S, hS, hLS⟩ := Finset.mem_biUnion.mp h1
  by_cases hs : IsLowerSet (S : Set (ℕ × ℕ))
  · rw [dif_pos hs, Finset.mem_singleton] at hLS
    intro c hc
    have hc' : c ∈ S := by rw [hLS] at hc; exact hc
    have := Finset.mem_powerset.mp hS hc'
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at this
    exact this
  · rw [dif_neg hs] at hLS
    exact absurd hLS (Finset.notMem_empty _)

lemma l62_height_le {n d : ℕ} (L : YoungDiagram) (hL : L ∈ partitions n d) : height L ≤ d := by
  unfold height
  by_contra h
  push Not at h
  have hmem : (d, 0) ∈ L := YoungDiagram.mem_iff_lt_colLen.mpr h
  exact absurd (l62_cells_box L hL (d, 0) hmem).1 (lt_irrefl d)

lemma l62_height_pos {n d : ℕ} (hn : 1 ≤ n) (L : YoungDiagram) (hL : L ∈ partitions n d) :
    1 ≤ height L := by
  unfold partitions at hL
  rw [Finset.mem_filter] at hL
  have hcard : L.cells.card = n := hL.2
  have hne : L.cells.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨c, hc⟩ := hne
  have h00 : (0, 0) ∈ L := L.isLowerSet (show (0, 0) ≤ c from ⟨Nat.zero_le _, Nat.zero_le _⟩) hc
  have := YoungDiagram.mem_iff_lt_colLen.mp h00
  unfold height
  omega

/-- Tracing out the `B` registers after `(U₁ ⊗ U₂)† · X · (U₁ ⊗ U₂)` is `U₁† tr_B(X) U₁`. -/
lemma l62_partialTrace_conj {d ℓ n : ℕ} (T₁ : SchurTransform d n) (T₂ : SchurTransform ℓ n)
    (X : Op (SchurIdx d n × SchurIdx ℓ n)) :
    partialTrace n ((doubleU T₁ T₂).conjTranspose * X * doubleU T₁ T₂) =
      T₁.U.conjTranspose * traceB1 X * T₁.U := by
  have hco : ∀ b b' : SchurIdx ℓ n,
      ∑ z : Word (Fin ℓ) n, star (T₂.U b z) * T₂.U b' z = if b' = b then 1 else 0 := by
    intro b b'
    have h := congrFun (congrFun T₂.coisometry b') b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm]
  ext i j
  rw [partialTrace]
  have hentry : ∀ z : Word (Fin ℓ) n,
      ((doubleU T₁ T₂).conjTranspose * X * doubleU T₁ T₂) (fun t => (i t, z t))
        (fun t => (j t, z t)) =
      ∑ p : SchurIdx d n × SchurIdx ℓ n, ∑ q : SchurIdx d n × SchurIdx ℓ n,
        (star (T₁.U q.1 i) * X q p * T₁.U p.1 j) * (star (T₂.U q.2 z) * T₂.U p.2 z) := by
    intro z
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.conjTranspose_apply]
    show star (T₁.U q.1 i * T₂.U q.2 z) * X q p * (T₁.U p.1 j * T₂.U p.2 z) = _
    rw [star_mul']
    ring
  rw [Finset.sum_congr rfl fun z _ => hentry z]
  rw [Finset.sum_comm]
  have h3 : (∑ p : SchurIdx d n × SchurIdx ℓ n, ∑ z : Word (Fin ℓ) n,
      ∑ q : SchurIdx d n × SchurIdx ℓ n,
        (star (T₁.U q.1 i) * X q p * T₁.U p.1 j) * (star (T₂.U q.2 z) * T₂.U p.2 z)) =
      ∑ p : SchurIdx d n × SchurIdx ℓ n, ∑ q : SchurIdx d n × SchurIdx ℓ n,
        (star (T₁.U q.1 i) * X q p * T₁.U p.1 j) * (if p.2 = q.2 then 1 else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, hco]
  rw [h3]
  -- RHS
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, traceB1]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl, mul_one]
  · intro c _ hc
    rw [if_neg (Ne.symm hc), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma l62_conj_sum {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] (A : Matrix β α ℂ)
    (B : Matrix α β ℂ) (c : ι → ℝ) (X : ι → Matrix α α ℂ) :
    A * (∑ L, c L • X L) * B = ∑ L, c L • (A * X L * B) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma l62_marginal_sum {ι a : Type} [Fintype ι] [Fintype a] {n : ℕ} (k : ℕ) (c : ι → ℝ)
    (X : ι → Op (Word a n)) :
    marginal k (∑ L, c L • X L) = ∑ L, c L • marginal k (X L) := by
  ext i j
  simp only [marginal, Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

/-- `tr_{k+1 … n} ρ^{⊗n} = ρ^{⊗k}` for a trace-one `ρ`. -/
lemma l62_marginal_tensorPower {d n k : ℕ} (hkn : k ≤ n) (ρ : Op (Fin d)) (htr : ρ.trace = 1) :
    marginal k (tensorPower n ρ) = tensorPower k ρ := by
  ext i j
  simp only [marginal, tensorPower]
  have hsplit : ∀ z : Word (Fin d) (n - k),
      (∏ t : Fin n, ρ (joinAt k i z t) (joinAt k j z t)) =
        (∏ t : Fin k, ρ (i t) (j t)) * ∏ s : Fin (n - k), ρ (z s) (z s) := by
    intro z
    let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn))
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      have ha : (e (Sum.inl a)).val = a.val := rfl
      have hlt : (e (Sum.inl a)).val < k := by rw [ha]; exact a.isLt
      simp only [joinAt, dif_pos hlt]
      rfl
    · refine Finset.prod_congr rfl fun b _ => ?_
      have hb : (e (Sum.inr b)).val = k + b.val := rfl
      have hnlt : ¬ (e (Sum.inr b)).val < k := by rw [hb]; omega
      simp only [joinAt, dif_neg hnlt]
      have : (⟨(e (Sum.inr b)).val - k, by have := (e (Sum.inr b)).isLt; omega⟩ : Fin (n - k)) = b := by
        apply Fin.ext
        simp only [hb]
        omega
      rw [this]
  simp_rw [hsplit]
  rw [← Finset.mul_sum]
  have hsum : (∑ z : Word (Fin d) (n - k), ∏ s : Fin (n - k), ρ (z s) (z s)) = 1 := by
    have := Fintype.sum_pow (fun a : Fin d => ρ a a) (n - k)
    rw [← this]
    have htr' : (∑ a : Fin d, ρ a a) = 1 := by rw [← htr]; rfl
    rw [htr', one_pow]
  rw [hsum, mul_one]

end MixedTomoReduction

end L62part

namespace T63

open MixedTomoReduction

lemma syt_code_inj {n : ℕ} {L : YoungDiagram} (S S' : SYT n L) (h : S.code = S'.code) : S = S' := by
  apply Subtype.ext
  funext c
  have := congrFun h c.val
  simp only [SYT.code, dif_pos c.property] at this
  exact Option.some_injective _ this

lemma ssyt_code_inj {L : YoungDiagram} {t : ℕ} (S S' : SSYT L t) (h : S.code = S'.code) : S = S' := by
  apply Subtype.ext
  funext c
  have := congrFun h c.val
  simp only [SSYT.code, dif_pos c.property] at this
  exact Option.some_injective _ this

lemma castSYT_code {n : ℕ} {L L' : YoungDiagram} (h : L = L') (S : SYT n L) :
    (castSYT h S).code = S.code := by
  subst h; rfl

lemma castSSYT_code {t : ℕ} {L L' : YoungDiagram} (h : L = L') (S : SSYT L t) :
    (castSSYT h S).code = S.code := by
  subst h; rfl

lemma schurIdx_ext {d n : ℕ} (x x' : SchurIdx d n) (h1 : x.1.val = x'.1.val)
    (h2 : x.2.1.code = x'.2.1.code) (h3 : x.2.2.code = x'.2.2.code) : x = x' := by
  obtain ⟨L, S, Q⟩ := x
  obtain ⟨L', S', Q'⟩ := x'
  have hL : L = L' := Subtype.ext h1
  subst hL
  have hS : S = S' := syt_code_inj S S' h2
  have hQ : Q = Q' := ssyt_code_inj Q Q' h3
  subst hS; subst hQ; rfl

lemma doubleU_iso {d r n : ℕ} (T₁ : SchurTransform d n) (T₂ : SchurTransform r n) :
    (doubleU T₁ T₂).conjTranspose * doubleU T₁ T₂ = 1 := by
  ext w w'
  have h1 := congrFun (congrFun T₁.isometry (fun t => (w t).1)) (fun t => (w' t).1)
  have h2 := congrFun (congrFun T₂.isometry (fun t => (w t).2)) (fun t => (w' t).2)
  rw [mul_apply, one_apply] at h1 h2
  rw [mul_apply, one_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, doubleU, star_mul']
  have e : ∀ x1 : SchurIdx d n, ∑ x2 : SchurIdx r n,
      star (T₁.U x1 fun t => (w t).1) * star (T₂.U x2 fun t => (w t).2) *
        ((T₁.U x1 fun t => (w' t).1) * T₂.U x2 fun t => (w' t).2) =
      (star (T₁.U x1 fun t => (w t).1) * (T₁.U x1 fun t => (w' t).1)) *
        ∑ x2 : SchurIdx r n, star (T₂.U x2 fun t => (w t).2) * T₂.U x2 fun t => (w' t).2 := by
    intro x1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    ring
  simp only [e, ← Finset.sum_mul]
  simp only [conjTranspose_apply] at h1 h2
  rw [h1, h2]
  by_cases hw : w = w'
  · subst hw; simp
  · rw [if_neg hw]
    by_cases ha : (fun t => (w t).1) = (fun t => (w' t).1)
    · have hb : (fun t => (w t).2) ≠ (fun t => (w' t).2) := by
        intro hb; apply hw; funext t
        exact Prod.ext (congrFun ha t) (congrFun hb t)
      rw [if_pos ha, if_neg hb, mul_zero]
    · rw [if_neg ha, zero_mul]

lemma epr_sq {d r n : ℕ} (x : SchurIdx d n) (x' : SchurIdx r n)
    (h : x.1.val = x'.1.val ∧ x.2.1.code = x'.2.1.code) :
    eprCoef x x' * conj (eprCoef x x') = ((specht n x.1.val : ℂ))⁻¹ := by
  unfold eprCoef
  rw [if_pos h, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl


end T63

namespace L33

open MixedTomoReduction

lemma permMatrix_one' {α : Type} [DecidableEq α] (n : ℕ) : permMatrix (a := α) n 1 = 1 := by
  ext i j
  unfold permMatrix
  rw [Matrix.one_apply]
  have : (j ∘ ⇑(1 : Equiv.Perm (Fin n)).symm) = j := by
    funext t; simp only [Function.comp_apply]; rfl
  rw [this]
  by_cases h : i = j <;> simp [h]

lemma perm_mulVec_prod {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (π : Equiv.Perm (Fin n))
    (u : α → ℂ) : permMatrix (a := α) n π *ᵥ (fun w => ∏ t, u (w t)) = fun w => ∏ t, u (w t) := by
  funext w
  simp only [mulVec, dotProduct, permMatrix]
  rw [Finset.sum_eq_single (w ∘ π)]
  · rw [if_pos (by funext t; simp), one_mul]
    exact Equiv.prod_comp π (fun t => u (w t))
  · intro w' _ hw'
    rw [if_neg, zero_mul]
    intro h; apply hw'; rw [h]; funext t; simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sym_mulVec_prod {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (u : α → ℂ) :
    symProjector α n *ᵥ (fun w => ∏ t, u (w t)) = fun w => ∏ t, u (w t) := by
  unfold symProjector
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [perm_mulVec_prod]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_smul]

end L33

open MixedTomoReduction

/-- Lemma 3.3 (pp. 20–21), Eqs. (13)–(14): `|u⟩⟨u|^{⊗n}` in the double Schur basis.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d)
    (T₁ : SchurTransform d n) (T₂ : SchurTransform r n) (u : Fin d × Fin r → ℂ) :
    ∃ uv : YoungDiagram → (ℕ × ℕ → Option (Fin d)) → (ℕ × ℕ → Option (Fin r)) → ℂ,
      doubleU T₁ T₂ * tensorPower n (pure u) * (doubleU T₁ T₂).conjTranspose =
        (fun X Y => eprCoef X.1 X.2 * conj (eprCoef Y.1 Y.2) *
          uv X.1.1.val X.1.2.2.code X.2.2.2.code * conj (uv Y.1.1.val Y.1.2.2.code Y.2.2.2.code)) ∧
      ∀ L : PartIdx n d, L.val ∈ partitions n r →
        (fun T T' : SSYT L.val d =>
          ∑ R : SSYT L.val r, uv L.val T.code R.code * conj (uv L.val T'.code R.code)) =
          (specht n L.val : ℂ) • T₁.ν L (traceB1 (pure u)) := by
  classical
  set V := doubleU T₁ T₂ with hV
  set Uv : Word (Fin d × Fin r) n → ℂ := fun w => ∏ t, u (w t) with hUv
  set ψ : SchurIdx d n × SchurIdx r n → ℂ := V *ᵥ Uv with hψ
  have hP : tensorPower n (MixedCloning.Optimal.pure u) = vecMulVec Uv (star Uv) := by
    ext w w'
    simp only [tensorPower, MixedCloning.Optimal.pure, vecMulVec_apply, hUv, Pi.star_apply, star_prod,
      Finset.prod_mul_distrib, RCLike.star_def]
  have hVPV : V * tensorPower n (MixedCloning.Optimal.pure u) * V.conjTranspose =
      vecMulVec ψ (star ψ) := by
    rw [hP]
    ext X Y
    have e1 : (V * vecMulVec Uv (star Uv) * V.conjTranspose) X Y =
        ∑ w, ∑ w', V X w * Uv w * (star (Uv w') * star (V Y w')) := by
      rw [mul_apply]
      simp only [mul_apply, vecMulVec_apply, conjTranspose_apply, Pi.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
      ring
    have e2 : vecMulVec ψ (star ψ) X Y = ∑ w, ∑ w', V X w * Uv w * (star (Uv w') * star (V Y w')) := by
      rw [vecMulVec_apply, Pi.star_apply, hψ]
      simp only [mulVec, dotProduct, star_sum, star_mul']
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
      ring
    rw [e1, e2]
  have hsymv : symProjector (Fin d × Fin r) n *ᵥ Uv = Uv := L33.sym_mulVec_prod u
  have h32 := lemma_3_2 d r n hr hrd T₁ T₂
  have hψsym : symProjSchur d r n *ᵥ ψ = ψ := by
    rw [← h32, hψ, Matrix.mulVec_mulVec]
    have : V * symProjector (Fin d × Fin r) n * V.conjTranspose * V =
        V * symProjector (Fin d × Fin r) n := by
      rw [Matrix.mul_assoc, T63.doubleU_iso, Matrix.mul_one]
    rw [this, ← Matrix.mulVec_mulVec, hsymv]
  set uv : YoungDiagram → (ℕ × ℕ → Option (Fin d)) → (ℕ × ℕ → Option (Fin r)) → ℂ :=
    fun l q q' => ∑ Y : SchurIdx d n × SchurIdx r n,
      if Y.1.1.val = l ∧ Y.1.2.2.code = q ∧ Y.2.2.2.code = q' then conj (eprCoef Y.1 Y.2) * ψ Y else 0
    with huv
  have hψX : ∀ X, ψ X = eprCoef X.1 X.2 * uv X.1.1.val X.1.2.2.code X.2.2.2.code := by
    intro X
    conv_lhs => rw [← hψsym]
    rw [mulVec, dotProduct, huv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    unfold symProjSchur
    by_cases hc : X.1.1.val = Y.1.1.val ∧ X.1.2.2.code = Y.1.2.2.code ∧ X.2.2.2.code = Y.2.2.2.code
    · rw [if_pos hc, if_pos ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm⟩]; ring
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)]; ring
  refine ⟨uv, ?_, ?_⟩
  · rw [hVPV]
    ext X Y
    rw [vecMulVec_apply, Pi.star_apply, hψX X, hψX Y, star_mul']
    simp only [RCLike.star_def]
    ring
  · intro L hLr
    set σ := traceB1 (MixedCloning.Optimal.pure u) with hσ
    have hpT : partialTrace n (tensorPower n (MixedCloning.Optimal.pure u)) = tensorPower n σ := by
      ext i j
      unfold partialTrace tensorPower
      rw [hσ]
      unfold traceB1
      rw [← Fintype.prod_sum (fun t k => MixedCloning.Optimal.pure u (i t, k) (j t, k))]
    have hc := l62_partialTrace_conj T₁ T₂ (vecMulVec ψ (star ψ))
    rw [← hVPV] at hc
    have hVV : V.conjTranspose * (V * tensorPower n (MixedCloning.Optimal.pure u) * V.conjTranspose) * V =
        tensorPower n (MixedCloning.Optimal.pure u) := by
      have h1 : V.conjTranspose * (V * tensorPower n (MixedCloning.Optimal.pure u) * V.conjTranspose) * V =
          (V.conjTranspose * V) * tensorPower n (MixedCloning.Optimal.pure u) * (V.conjTranspose * V) := by
        simp only [Matrix.mul_assoc]
      rw [h1, hV, T63.doubleU_iso, Matrix.one_mul, Matrix.mul_one]
    rw [hV] at hVV
    rw [hVV, hpT] at hc
    have htB : traceB1 (vecMulVec ψ (star ψ)) =
        schurBlock (fun L => T₁.κ L 1) (fun L => T₁.ν L σ) := by
      have hd := T₁.duality 1 σ
      rw [L33.permMatrix_one', Matrix.one_mul, hc] at hd
      rw [← hd, ← hVPV]
      have e : T₁.U * (T₁.U.conjTranspose * traceB1 (V * tensorPower n (MixedCloning.Optimal.pure u) *
          V.conjTranspose) * T₁.U) * T₁.U.conjTranspose =
          (T₁.U * T₁.U.conjTranspose) * traceB1 (V * tensorPower n (MixedCloning.Optimal.pure u) *
          V.conjTranspose) * (T₁.U * T₁.U.conjTranspose) := by
        simp only [Matrix.mul_assoc]
      rw [e, T₁.coisometry, Matrix.one_mul, Matrix.mul_one]
    ext T T'
    rw [Matrix.smul_apply, smul_eq_mul]
    by_cases hne : Nonempty (SYT n L.val)
    · obtain ⟨S⟩ := hne
      have key := congrFun (congrFun htB ⟨L, (S, T)⟩) ⟨L, (S, T')⟩
      unfold schurBlock at key
      rw [dif_pos rfl] at key
      simp only [map_one, Matrix.one_apply] at key
      have hcast1 : castSYT (congrArg Subtype.val (rfl : L = L)) S = S := rfl
      have hcast2 : castSSYT (congrArg Subtype.val (rfl : L = L)) T' = T' := rfl
      rw [hcast1, hcast2, if_pos rfl, one_mul] at key
      rw [← key]
      unfold traceB1
      simp only [vecMulVec_apply, Pi.star_apply]
      set L' : PartIdx n r := ⟨L.val, hLr⟩ with hL'
      rw [Fintype.sum_sigma, Finset.sum_eq_single L']
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single S]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [hψX, hψX]
          have he : eprCoef (⟨L, (S, T')⟩ : SchurIdx d n) (⟨L', (S, R)⟩ : SchurIdx r n) =
              eprCoef (⟨L, (S, T)⟩ : SchurIdx d n) (⟨L', (S, R)⟩ : SchurIdx r n) := rfl
          simp only []
          rw [he, star_mul']
          have hsq := T63.epr_sq (⟨L, (S, T)⟩ : SchurIdx d n) (⟨L', (S, R)⟩ : SchurIdx r n) ⟨rfl, rfl⟩
          simp only [RCLike.star_def]
          have hsp : (specht n L.val : ℂ) ≠ 0 := by
            have : 0 < specht n L.val := Fintype.card_pos_iff.mpr ⟨S⟩
            exact_mod_cast this.ne'
          rw [show eprCoef (⟨L, (S, T)⟩ : SchurIdx d n) (⟨L', (S, R)⟩ : SchurIdx r n) *
                uv L.val T.code R.code *
              ((starRingEnd ℂ) (eprCoef (⟨L, (S, T)⟩ : SchurIdx d n) (⟨L', (S, R)⟩ : SchurIdx r n)) *
                (starRingEnd ℂ) (uv L.val T'.code R.code))
              = (eprCoef (⟨L, (S, T)⟩ : SchurIdx d n) (⟨L', (S, R)⟩ : SchurIdx r n) *
                (starRingEnd ℂ) (eprCoef (⟨L, (S, T)⟩ : SchurIdx d n) (⟨L', (S, R)⟩ : SchurIdx r n))) *
                (uv L.val T.code R.code * (starRingEnd ℂ) (uv L.val T'.code R.code)) by ring, hsq,
            ← mul_assoc, mul_inv_cancel₀ hsp, one_mul]
        · intro S' _ hS'
          apply Finset.sum_eq_zero
          intro R _
          rw [hψX]
          have : eprCoef (⟨L, (S, T)⟩ : SchurIdx d n) (⟨L', (S', R)⟩ : SchurIdx r n) = 0 := by
            unfold eprCoef
            rw [if_neg]
            rintro ⟨_, hc⟩
            exact hS' (T63.syt_code_inj _ _ hc).symm
          simp only []
          rw [this, zero_mul, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro L'' _ hL''
        apply Finset.sum_eq_zero
        intro p _
        rw [hψX]
        have : eprCoef (⟨L, (S, T)⟩ : SchurIdx d n) (⟨L'', p⟩ : SchurIdx r n) = 0 := by
          unfold eprCoef
          rw [if_neg]
          rintro ⟨hc, _⟩
          apply hL''
          apply Subtype.ext
          exact hc.symm
        simp only []
        rw [this, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsp0 : specht n L.val = 0 := by
        unfold specht
        rw [Fintype.card_eq_zero_iff]
        exact not_nonempty_iff.mp hne
      have huv0 : ∀ q q', uv L.val q q' = 0 := by
        intro q q'
        rw [huv]
        apply Finset.sum_eq_zero
        intro Y _
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hne ⟨castSYT h1 Y.1.2.1⟩
      simp only [huv0, zero_mul, Finset.sum_const_zero, hsp0, Nat.cast_zero]
