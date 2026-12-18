-- Prove2me | solution 1 for MixedTomoReduction.lemma_A_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:42:56.883989+00:00
-- url     : https://prove2.me/submissions/5bb63dbb-38dc-4c2d-975f-56d9f62e6444
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur
import Theorems.hex_11.hex_6c.Thm_MixedTomoReduction_lemma_3_3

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

namespace A4

open MixedTomoReduction
open Classical

lemma height_le_of_ssyt {L : YoungDiagram} {r : ℕ} (T : SSYT L r) : height L ≤ r := by
  have hmem : ∀ i : Fin (height L), ((i.val, 0) : ℕ × ℕ) ∈ L.cells := by
    intro i
    exact YoungDiagram.mem_iff_lt_colLen.mpr i.isLt
  let f : Fin (height L) → Fin r := fun i => T.val ⟨(i.val, 0), hmem i⟩
  have hf : StrictMono f := by
    intro i j hij
    exact T.property.2 ⟨(i.val, 0), hmem i⟩ ⟨(j.val, 0), hmem j⟩ rfl hij
  have := Fintype.card_le_of_injective f hf.injective
  simpa using this

lemma mem_partitions_of_height {n d r : ℕ} (L : YoungDiagram) (hL : L ∈ partitions n d)
    (hh : height L ≤ r) : L ∈ partitions n r := by
  classical
  have hcard : L.card = n := (Finset.mem_filter.mp hL).2
  unfold partitions
  rw [Finset.mem_filter]
  refine ⟨?_, hcard⟩
  unfold diagramsInBox
  rw [Finset.mem_biUnion]
  refine ⟨L.cells, ?_, ?_⟩
  · rw [Finset.mem_powerset]
    intro c hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨?_, (l62_cells_box L hL c hc).2⟩
    have h0 : ((c.1, 0) : ℕ × ℕ) ∈ L := L.isLowerSet (show (c.1, 0) ≤ c from ⟨le_rfl, Nat.zero_le _⟩) hc
    have := YoungDiagram.mem_iff_lt_colLen.mp h0
    unfold height at hh
    omega
  · rw [dif_pos L.isLowerSet, Finset.mem_singleton]

lemma count_one {d r n : ℕ} (k : KrausIdx d r n) (q : SSYT k.1.val d) (L₀ : PartIdx n r)
    (hL₀ : L₀.val = k.1.val) :
    ∑ Y : SchurIdx d n × SchurIdx r n,
      (if Y.1.1 = k.1 ∧ Y.1.2.2.code = q.code ∧ Y.2.2.2.code = k.2.2.code then
        eprCoef Y.1 Y.2 * conj (eprCoef Y.1 Y.2) else 0) = 1 := by
  classical
  have hinner : ∀ Y1 : SchurIdx d n, ∑ Y2 : SchurIdx r n,
      (if (Y1, Y2).1.1 = k.1 ∧ (Y1, Y2).1.2.2.code = q.code ∧ (Y1, Y2).2.2.2.code = k.2.2.code then
        eprCoef (Y1, Y2).1 (Y1, Y2).2 * conj (eprCoef (Y1, Y2).1 (Y1, Y2).2) else 0) =
      if Y1.1 = k.1 ∧ Y1.2.2.code = q.code then ((specht n k.1.val : ℂ))⁻¹ else 0 := by
    intro Y1
    by_cases hY1 : Y1.1 = k.1 ∧ Y1.2.2.code = q.code
    · rw [if_pos hY1]
      have hv1 : Y1.1.val = L₀.val := by rw [hY1.1, hL₀]
      have hv2 : k.1.val = L₀.val := hL₀.symm
      set Y2₀ : SchurIdx r n := ⟨L₀, (castSYT hv1 Y1.2.1, castSSYT hv2 k.2.2)⟩ with hY2₀
      rw [Finset.sum_eq_single Y2₀]
      · simp only []
        rw [if_pos ⟨hY1.1, hY1.2, by rw [hY2₀]; exact T63.castSSYT_code hv2 k.2.2⟩]
        rw [T63.epr_sq Y1 Y2₀ ⟨by rw [hY2₀]; exact hv1, by rw [hY2₀]; exact (T63.castSYT_code hv1 Y1.2.1).symm⟩,
          hY1.1]
      · intro Y2 _ hne
        simp only []
        split_ifs with hgc
        · rcases ne_or_eq (eprCoef Y1 Y2) 0 with hep | hep
          · exfalso
            have hh : Y1.1.val = Y2.1.val ∧ Y1.2.1.code = Y2.2.1.code := by
              unfold eprCoef at hep
              split_ifs at hep with hh
              · exact hh
              · exact absurd rfl hep
            apply hne
            apply T63.schurIdx_ext
            · rw [← hh.1, hv1]
            · rw [← hh.2, hY2₀]; exact (T63.castSYT_code hv1 Y1.2.1).symm
            · rw [hgc.2.2, hY2₀]; exact (T63.castSSYT_code hv2 k.2.2).symm
          · rw [hep, zero_mul]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hY1]
      apply Finset.sum_eq_zero
      intro Y2 _
      simp only []
      rw [if_neg (fun h => hY1 ⟨h.1, h.2.1⟩)]
  rw [Fintype.sum_prod_type]
  simp only [hinner]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k.1]
  · simp only [true_and]
    rw [Fintype.sum_prod_type]
    have hS : ∀ S : SYT n k.1.val, ∑ Q : SSYT k.1.val d,
        (if Q.code = q.code then ((specht n k.1.val : ℂ))⁻¹ else 0) = ((specht n k.1.val : ℂ))⁻¹ := by
      intro S
      rw [Finset.sum_eq_single q]
      · rw [if_pos rfl]
      · intro Q _ hQ
        rw [if_neg]
        intro hc; exact hQ (T63.ssyt_code_inj _ _ hc)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl (fun S _ => by convert hS S)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card (SYT n k.1.val) : ℂ) ≠ 0 := by
      have : 0 < Fintype.card (SYT n k.1.val) := Fintype.card_pos_iff.mpr ⟨k.2.1⟩
      exact_mod_cast this.ne'
    unfold specht
    rw [mul_inv_cancel₀ hne]
  · intro L _ hL
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg (fun h => hL h.1)]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma b_formula {d r n : ℕ} (uv : YoungDiagram → (ℕ × ℕ → Option (Fin d)) → (ℕ × ℕ → Option (Fin r)) → ℂ)
    (k : KrausIdx d r n) (x : SchurIdx d n) (hpart : k.1.val ∈ partitions n r) :
    ∑ X : SchurIdx d n × SchurIdx r n, star (krausOp k X x) *
        (eprCoef X.1 X.2 * uv X.1.1.val X.1.2.2.code X.2.2.2.code) =
      if x.1 = k.1 ∧ x.2.1.code = k.2.1.code then
        ((((Real.sqrt (weylDim k.1.val r))⁻¹ : ℝ)) : ℂ) * uv k.1.val x.2.2.code k.2.2.code
      else 0 := by
  classical
  set g : SchurIdx d n × SchurIdx r n → ℂ := fun X =>
    if X.1.1 = k.1 ∧ X.1.2.2.code = x.2.2.code ∧ X.2.2.2.code = k.2.2.code then
      eprCoef X.1 X.2 * conj (eprCoef X.1 X.2) else 0 with hg
  have hterm : ∀ X : SchurIdx d n × SchurIdx r n, star (krausOp k X x) *
      (eprCoef X.1 X.2 * uv X.1.1.val X.1.2.2.code X.2.2.2.code) =
      (if x.1 = k.1 ∧ x.2.1.code = k.2.1.code then
        ((((Real.sqrt (weylDim k.1.val r))⁻¹ : ℝ)) : ℂ) * uv k.1.val x.2.2.code k.2.2.code else 0) * g X := by
    intro X
    unfold krausOp
    rw [hg]
    simp only []
    by_cases hc : x.1 = k.1 ∧ X.1.1 = k.1 ∧ x.2.1.code = k.2.1.code ∧ X.2.2.2.code = k.2.2.code ∧
        X.1.2.2.code = x.2.2.code
    · rw [if_pos hc, if_pos ⟨hc.1, hc.2.2.1⟩, if_pos ⟨hc.2.1, hc.2.2.2.2, hc.2.2.2.1⟩]
      have hv : X.1.1.val = k.1.val := by rw [hc.2.1]
      rw [hc.2.2.2.2, hc.2.2.2.1, hv, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    · rw [if_neg hc, star_zero, zero_mul]
      by_cases hc2 : x.1 = k.1 ∧ x.2.1.code = k.2.1.code
      · rw [if_pos hc2, if_neg, mul_zero]
        rintro ⟨h1, h2, h3⟩
        exact hc ⟨hc2.1, h1, hc2.2, h3, h2⟩
      · rw [if_neg hc2, zero_mul]
  simp only [hterm]
  rw [← Finset.mul_sum]
  by_cases hc2 : x.1 = k.1 ∧ x.2.1.code = k.2.1.code
  · rw [if_pos hc2]
    have hq : (castSSYT (congrArg Subtype.val hc2.1) x.2.2).code = x.2.2.code := T63.castSSYT_code _ _
    have h1 := count_one k (castSSYT (congrArg Subtype.val hc2.1) x.2.2) ⟨k.1.val, hpart⟩ rfl
    rw [hq] at h1
    rw [hg]
    simp only []
    rw [h1, mul_one]
  · rw [if_neg hc2, zero_mul]

end A4

open MixedTomoReduction

/-- Lemma A.4 (p. 45): `Φ^{d,r,†}_Purify(U^{⊗2}_Schur |u⟩⟨u|^{⊗n} (U^{⊗2}_Schur)†) =
Σ_{λ⊢n, ℓ(λ)≤r} (dim(λ)/dim(V^r_λ)) |λ⟩⟨λ| ⊗ I_{dim(λ)} ⊗ ν^d_λ(σ_u)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d r n : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d)
    (T₁ : SchurTransform d n) (T₂ : SchurTransform r n) (u : Fin d × Fin r → ℂ) :
    purifySchurAdj (doubleU T₁ T₂ * tensorPower n (pure u) * (doubleU T₁ T₂).conjTranspose) =
      adjPureSchur T₁ r (traceB1 (pure u)) := by
  classical
  obtain ⟨uv, h1, h2⟩ := lemma_3_3 d r n hr hrd T₁ T₂ u
  rw [h1]
  set a : SchurIdx d n × SchurIdx r n → ℂ :=
    fun X => eprCoef X.1 X.2 * uv X.1.1.val X.1.2.2.code X.2.2.2.code with ha
  have hφ : (fun X Y : SchurIdx d n × SchurIdx r n => eprCoef X.1 X.2 * conj (eprCoef Y.1 Y.2) *
      uv X.1.1.val X.1.2.2.code X.2.2.2.code * conj (uv Y.1.1.val Y.1.2.2.code Y.2.2.2.code)) =
      vecMulVec a (star a) := by
    ext X Y
    rw [vecMulVec_apply, Pi.star_apply, ha]
    simp only [star_mul', RCLike.star_def]
    ring
  rw [hφ]
  unfold purifySchurAdj
  ext x y
  rw [Matrix.sum_apply]
  have hk : ∀ k : KrausIdx d r n, ((krausOp k).conjTranspose * vecMulVec a (star a) * krausOp k) x y =
      (∑ X, star (krausOp k X x) * a X) * star (∑ Y, star (krausOp k Y y) * a Y) := by
    intro k
    rw [mul_apply, star_sum, Finset.sum_mul_sum]
    simp only [mul_apply, conjTranspose_apply, vecMulVec_apply, Pi.star_apply, Finset.sum_mul, star_mul',
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    ring
  have hpart : ∀ k : KrausIdx d r n, k.1.val ∈ partitions n r := fun k =>
    A4.mem_partitions_of_height k.1.val k.1.property (A4.height_le_of_ssyt k.2.2)
  refine (Finset.sum_congr rfl (fun k _ => hk k)).trans ?_
  rw [ha]
  refine (Finset.sum_congr rfl (fun k _ => by
    rw [A4.b_formula uv k x (hpart k), A4.b_formula uv k y (hpart k)])).trans ?_
  unfold adjPureSchur blockQ
  rw [Fintype.sum_sigma, Finset.sum_eq_single x.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x.2.1]
    · by_cases hy : y.1 = x.1 ∧ y.2.1.code = x.2.1.code
      · by_cases hh : height x.1.val ≤ r
        · rw [if_pos ⟨hh, hy.2.symm⟩, dif_pos hy.1]
          have hLr := A4.mem_partitions_of_height x.1.val x.1.property hh
          have key := congrFun (congrFun (h2 x.1 hLr) x.2.2) (castSSYT (congrArg Subtype.val hy.1) y.2.2)
          simp only [Matrix.smul_apply, smul_eq_mul, T63.castSSYT_code] at key
          rw [← Finset.sum_congr rfl (fun T _ => by
            rw [if_pos (⟨rfl, rfl⟩ : x.1 = x.1 ∧ x.2.1.code = x.2.1.code), if_pos hy])]
          have hc2 : ((((Real.sqrt (weylDim x.1.val r))⁻¹ : ℝ)) : ℂ) *
              ((((Real.sqrt (weylDim x.1.val r))⁻¹ : ℝ)) : ℂ) = ((weylDim x.1.val r : ℂ))⁻¹ := by
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
            push_cast; rfl
          have e : ∀ T : SSYT x.1.val r,
              ((((Real.sqrt (weylDim x.1.val r))⁻¹ : ℝ)) : ℂ) * uv x.1.val x.2.2.code T.code *
                star (((((Real.sqrt (weylDim x.1.val r))⁻¹ : ℝ)) : ℂ) * uv x.1.val y.2.2.code T.code) =
              ((weylDim x.1.val r : ℂ))⁻¹ * (uv x.1.val x.2.2.code T.code *
                conj (uv x.1.val y.2.2.code T.code)) := by
            intro T
            rw [← hc2, star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
          rw [Finset.sum_congr rfl (fun T _ => e T), ← Finset.mul_sum, key]
          ring
        · rw [if_neg (fun h => hh h.1)]
          apply Finset.sum_eq_zero
          intro T _
          exact absurd (A4.height_le_of_ssyt T) hh
      · rw [Finset.sum_eq_zero]
        · by_cases hyx : y.1 = x.1
          · rw [if_neg]
            rintro ⟨_, hc⟩
            exact hy ⟨hyx, hc.symm⟩
          · split_ifs <;> simp
        · intro T _
          rw [if_neg hy, star_zero, mul_zero]
    · intro S _ hS
      apply Finset.sum_eq_zero
      intro T _
      rw [if_neg, zero_mul]
      rintro ⟨_, hc⟩
      exact hS (T63.syt_code_inj _ _ hc).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro L _ hL
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg, zero_mul]
    rintro ⟨hc, _⟩
    exact hL hc.symm
  · intro h; exact absurd (Finset.mem_univ _) h
