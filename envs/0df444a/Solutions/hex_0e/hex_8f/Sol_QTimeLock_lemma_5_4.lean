-- Prove2me | solution 1 for QTimeLock.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:28:55.794873+00:00
-- url     : https://prove2.me/submissions/d682faf6-3bef-4bc6-866f-9b30f99b7fe7

import Mathlib
import Definitions.hex_98.hex_e8.Def_QTimeLock_Experiments
import Theorems.hex_e6.hex_54.Thm_QTimeLock_lemma_5_3

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open QTimeLock Matrix
open scoped ComplexOrder

namespace L54

section vec

variable {ι : Type} [Fintype ι]

lemma vn_eq (v : ι → ℂ) : vnorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vn_nonneg (v : ι → ℂ) : 0 ≤ vnorm v := Real.sqrt_nonneg _

lemma vn_add_le (v w : ι → ℂ) : vnorm (v + w) ≤ vnorm v + vnorm w := by
  simp only [vn_eq, WithLp.toLp_add]
  exact norm_add_le _ _

lemma vn_sub_le (v w : ι → ℂ) : vnorm (v - w) ≤ vnorm v + vnorm w := by
  simp only [vn_eq, WithLp.toLp_sub]
  exact norm_sub_le _ _

lemma vn_sq (v : ι → ℂ) : vnorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

lemma vn_sq_eq_re (v : ι → ℂ) : vnorm v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vn_sq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  norm_cast

lemma vn_sub_norm_le (v w : ι → ℂ) : |vnorm v - vnorm w| ≤ vnorm (v - w) := by
  simp only [vn_eq, WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

end vec

section td

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma quad_sqrt (B : Matrix ι ι ℂ) (hB : Bᴴ = B) (v : ι → ℂ) :
    (star v ⬝ᵥ ((B * B) *ᵥ v)).re = vnorm (B *ᵥ v) ^ 2 := by
  rw [vn_sq_eq_re, Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hB]

open scoped MatrixOrder in
/-- the sharp trace-distance bound for pure states: `|⟨ψ₁|M|ψ₁⟩ − ⟨ψ₀|M|ψ₀⟩| ≤ ‖ψ₁ − ψ₀‖` for an
effect `0 ≤ M ≤ I` and unit vectors -/
lemma td_bound (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (ψ₁ ψ₀ : ι → ℂ) (h₁ : vnorm ψ₁ = 1) (h₀ : vnorm ψ₀ = 1) :
    |(star ψ₁ ⬝ᵥ (M *ᵥ ψ₁)).re - (star ψ₀ ⬝ᵥ (M *ᵥ ψ₀)).re| ≤ vnorm (ψ₁ - ψ₀) := by
  have hM0 : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM
  have hM10 : 0 ≤ 1 - M := Matrix.nonneg_iff_posSemidef.mpr hM1
  set B := CFC.sqrt M with hBdef
  set C := CFC.sqrt (1 - M) with hCdef
  have hBB : B * B = M := CFC.sqrt_mul_sqrt_self M hM0
  have hCC : C * C = 1 - M := CFC.sqrt_mul_sqrt_self (1 - M) hM10
  have hBh : Bᴴ = B := (CFC.sqrt_nonneg M).isSelfAdjoint
  have hCh : Cᴴ = C := (CFC.sqrt_nonneg (1 - M)).isSelfAdjoint
  -- the quadratic forms as squared norms
  have qa : ∀ v, (star v ⬝ᵥ (M *ᵥ v)).re = vnorm (B *ᵥ v) ^ 2 := by
    intro v; rw [← hBB]; exact quad_sqrt B hBh v
  have qc : ∀ v, vnorm (B *ᵥ v) ^ 2 + vnorm (C *ᵥ v) ^ 2 = vnorm v ^ 2 := by
    intro v
    rw [← quad_sqrt B hBh v, ← quad_sqrt C hCh v, hBB, hCC, vn_sq_eq_re, ← Complex.add_re,
      ← dotProduct_add, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  set a₁ := vnorm (B *ᵥ ψ₁)
  set a₀ := vnorm (B *ᵥ ψ₀)
  set c₁ := vnorm (C *ᵥ ψ₁)
  set c₀ := vnorm (C *ᵥ ψ₀)
  have e₁ : a₁ ^ 2 + c₁ ^ 2 = 1 := by rw [qc, h₁]; norm_num
  have e₀ : a₀ ^ 2 + c₀ ^ 2 = 1 := by rw [qc, h₀]; norm_num
  have ha₁ : 0 ≤ a₁ := vn_nonneg _
  have ha₀ : 0 ≤ a₀ := vn_nonneg _
  have hc₁ : 0 ≤ c₁ := vn_nonneg _
  have hc₀ : 0 ≤ c₀ := vn_nonneg _
  have hda : |a₁ - a₀| ≤ vnorm (B *ᵥ (ψ₁ - ψ₀)) := by
    rw [Matrix.mulVec_sub]; exact vn_sub_norm_le _ _
  have hdc : |c₁ - c₀| ≤ vnorm (C *ᵥ (ψ₁ - ψ₀)) := by
    rw [Matrix.mulVec_sub]; exact vn_sub_norm_le _ _
  have hd := qc (ψ₁ - ψ₀)
  have hchord : (a₁ - a₀) ^ 2 + (c₁ - c₀) ^ 2 ≤ vnorm (ψ₁ - ψ₀) ^ 2 := by
    have h1 : (a₁ - a₀) ^ 2 ≤ vnorm (B *ᵥ (ψ₁ - ψ₀)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hda 2
    have h2 : (c₁ - c₀) ^ 2 ≤ vnorm (C *ᵥ (ψ₁ - ψ₀)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdc 2
    linarith
  -- the planar inequality
  have hX : (a₁ ^ 2 - a₀ ^ 2) ^ 2 ≤ (a₁ - a₀) ^ 2 + (c₁ - c₀) ^ 2 := by
    have hlag : (c₀ * a₁ - a₀ * c₁) ^ 2 = 1 - (a₀ * a₁ + c₀ * c₁) ^ 2 := by
      have : (a₀ ^ 2 + c₀ ^ 2) * (a₁ ^ 2 + c₁ ^ 2) = 1 := by rw [e₀, e₁]; ring
      nlinarith [this]
    have hX' : a₁ ^ 2 - a₀ ^ 2 = (c₀ * a₁ + a₀ * c₁) * (c₀ * a₁ - a₀ * c₁) := by
      have : c₀ ^ 2 = 1 - a₀ ^ 2 := by linarith
      have : c₁ ^ 2 = 1 - a₁ ^ 2 := by linarith
      nlinarith
    have hcs : (c₀ * a₁ + a₀ * c₁) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (c₀ * c₁ - a₀ * a₁), e₀, e₁]
    have hD0 : 0 ≤ a₀ * a₁ + c₀ * c₁ := by positivity
    have hD1 : a₀ * a₁ + c₀ * c₁ ≤ 1 := by nlinarith [sq_nonneg (a₀ - a₁), sq_nonneg (c₀ - c₁)]
    calc (a₁ ^ 2 - a₀ ^ 2) ^ 2 = (c₀ * a₁ + a₀ * c₁) ^ 2 * (c₀ * a₁ - a₀ * c₁) ^ 2 := by
          rw [hX']; ring
      _ ≤ 1 * (c₀ * a₁ - a₀ * c₁) ^ 2 := mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
      _ = 1 - (a₀ * a₁ + c₀ * c₁) ^ 2 := by rw [one_mul, hlag]
      _ ≤ (a₁ - a₀) ^ 2 + (c₁ - c₀) ^ 2 := by nlinarith
  rw [qa, qa]
  have hfin : (a₁ ^ 2 - a₀ ^ 2) ^ 2 ≤ vnorm (ψ₁ - ψ₀) ^ 2 := le_trans hX hchord
  rw [← sq_abs] at hfin
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (vn_nonneg _) two_ne_zero).mp hfin

end td


section layers

variable {k n lam : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- the oracle input of a call on the basis state `x` -/
def inp (c : Call (tagSpec k n lam) W) (x : Qb W) : (Fin k ⊕ Fin n) → ZMod 2 :=
  fun i => x (c.inW i)

lemma callFn_inp_other (H : OracleFn (tagSpec k n lam)) (c c' : Call (tagSpec k n lam) W)
    (hdisj : ∀ i j, c'.inW i ≠ c.outW j) (x : Qb W) : inp c' (callFn H c x) = inp c' x := by
  funext i
  simp only [inp, callFn]
  rw [Finset.sum_eq_zero]
  · simp
  · intro j _
    rw [if_neg (fun h => hdisj i j h.symm)]

lemma wires_inW (c : Call (tagSpec k n lam) W) (i : (tagSpec k n lam).In c.o) : c.inW i ∈ c.wires := by
  unfold Call.wires
  apply List.mem_append_left
  apply List.mem_map.mpr
  exact ⟨i, by simp, rfl⟩

lemma wires_outW (c : Call (tagSpec k n lam) W) (j : (tagSpec k n lam).Out c.o) : c.outW j ∈ c.wires := by
  unfold Call.wires
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨j, by simp, rfl⟩

lemma callFn_invol (H : OracleFn (tagSpec k n lam)) (c : Call (tagSpec k n lam) W)
    (hc : c.wires.Nodup) (x : Qb W) : callFn H c (callFn H c x) = x := by
  have hdisj : ∀ i j, c.inW i ≠ c.outW j := by
    intro i j h
    unfold Call.wires at hc
    rw [List.nodup_append] at hc
    obtain ⟨-, -, hd⟩ := hc
    exact hd (c.inW i) (List.mem_map.mpr ⟨i, by simp, rfl⟩) (c.outW j)
      (List.mem_map.mpr ⟨j, by simp, rfl⟩) h
  have h1 := callFn_inp_other H c c hdisj x
  funext w
  have e1 : callFn H c (callFn H c x) w = callFn H c x w +
      ∑ j, (if c.outW j = w then H c.o (fun i => callFn H c x (c.inW i)) j else 0) := rfl
  have e2 : callFn H c x w = x w + ∑ j, (if c.outW j = w then H c.o (fun i => x (c.inW i)) j else 0) := rfl
  have e3 : (fun i => callFn H c x (c.inW i)) = (fun i => x (c.inW i)) := h1
  rw [e1, e3, e2, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma layerFn_cons (H : OracleFn (tagSpec k n lam)) (c : Call (tagSpec k n lam) W)
    (L : List (Call (tagSpec k n lam) W)) (x : Qb W) :
    layerFn H (c :: L) x = layerFn H L (callFn H c x) := rfl

lemma layerFn_inj (H : OracleFn (tagSpec k n lam)) :
    ∀ L : List (Call (tagSpec k n lam) W), LayerWF L → Function.Injective (layerFn H L) := by
  intro L
  induction L with
  | nil => intro _ x y h; exact h
  | cons c L ih =>
    intro hL x y h
    unfold LayerWF at hL
    rw [List.flatMap_cons, List.nodup_append] at hL
    obtain ⟨hc, hrest, -⟩ := hL
    rw [layerFn_cons, layerFn_cons] at h
    have := ih hrest h
    have := congrArg (callFn H c) this
    rwa [callFn_invol H c hc, callFn_invol H c hc] at this

/-- oracles that agree except at `u` give the same layer on states that do not query `u` -/
lemma layerFn_agree (H₁ H₀ : OracleFn (tagSpec k n lam)) (u : (Fin k ⊕ Fin n) → ZMod 2)
    (hH : ∀ u', u' ≠ u → H₁ () u' = H₀ () u') :
    ∀ L : List (Call (tagSpec k n lam) W), LayerWF L → ∀ x : Qb W,
      (∀ c ∈ L, inp c x ≠ u) → layerFn H₁ L x = layerFn H₀ L x := by
  intro L
  induction L with
  | nil => intro _ x _; rfl
  | cons c L ih =>
    intro hL x hx
    have hL' := hL
    unfold LayerWF at hL'
    rw [List.flatMap_cons, List.nodup_append] at hL'
    obtain ⟨hc, hrest, hdisj⟩ := hL'
    rw [layerFn_cons, layerFn_cons]
    have hcall : callFn H₁ c x = callFn H₀ c x := by
      have hu : inp c x ≠ u := hx c (List.mem_cons_self)
      have hval : H₁ c.o (fun i => x (c.inW i)) = H₀ c.o (fun i => x (c.inW i)) := by
        have : c.o = () := rfl
        exact hH _ hu
      funext w
      simp only [callFn, hval]
    rw [hcall]
    apply ih hrest
    intro c' hc'
    have hd : ∀ i j, c'.inW i ≠ c.outW j := by
      intro i j h
      apply hdisj (c.outW j) (wires_outW c j) (c'.inW i)
      · exact List.mem_flatMap.mpr ⟨c', hc', wires_inW c' i⟩
      · exact h.symm
    rw [callFn_inp_other H₀ c c' hd x]
    exact hx c' (List.mem_cons_of_mem _ hc')


lemma layerMat_unitary (H : OracleFn (tagSpec k n lam)) (L : List (Call (tagSpec k n lam) W))
    (hL : LayerWF L) : layerMat H L ∈ Matrix.unitaryGroup (Qb W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hinj := layerFn_inj H L hL
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, layerMat, Matrix.of_apply,
    Matrix.one_apply]
  have : ∀ y, star (if y = layerFn H L x then (1 : ℂ) else 0) *
      (if y = layerFn H L x' then 1 else 0) =
      if y = layerFn H L x ∧ layerFn H L x = layerFn H L x' then 1 else 0 := by
    intro y
    by_cases h1 : y = layerFn H L x
    · by_cases h2 : layerFn H L x = layerFn H L x'
      · simp [h1, h2]
      · simp only [h1, h2, if_true, and_false, if_false, star_one, one_mul]
        try rw [if_neg (Ne.symm h2)]
    · simp [h1]
  simp only [this]
  by_cases hxx : x = x'
  · subst hxx; simp
  · have : layerFn H L x ≠ layerFn H L x' := fun h => hxx (hinj h)
    simp [this, hxx]

/-- the list of pairs queried by a layer on a basis state -/
def toPair (g : (Fin k ⊕ Fin n) → ZMod 2) : Pairs k n :=
  (fun j => g (Sum.inl j), fun j => g (Sum.inr j))

def pairIn (q : Pairs k n) : (Fin k ⊕ Fin n) → ZMod 2 := Sum.elim q.1 q.2

lemma toPair_eq_iff (g : (Fin k ⊕ Fin n) → ZMod 2) (q : Pairs k n) :
    toPair g = q ↔ g = pairIn q := by
  constructor
  · rintro rfl; funext i; cases i <;> rfl
  · rintro rfl; rfl

def queryList (L : List (Call (tagSpec k n lam) W)) (x : Qb W) : Finset (Pairs k n) :=
  (L.map fun c => toPair (inp c x)).toFinset

lemma queryList_card (L : List (Call (tagSpec k n lam) W)) (x : Qb W) :
    (queryList L x).card ≤ L.length := by
  unfold queryList
  exact le_trans (List.toFinset_card_le _) (by simp)

lemma not_mem_queryList (L : List (Call (tagSpec k n lam) W)) (x : Qb W) (q : Pairs k n)
    (h : q ∉ queryList L x) : ∀ c ∈ L, inp c x ≠ pairIn q := by
  intro c hc heq
  apply h
  unfold queryList
  rw [List.mem_toFinset]
  exact List.mem_map.mpr ⟨c, hc, (toPair_eq_iff _ _).mpr heq⟩

/-- restriction of a vector to the basis states querying `q` -/
def projQ (L : List (Call (tagSpec k n lam) W)) (q : Pairs k n) (φ : Qb W → ℂ) : Qb W → ℂ :=
  fun x => if q ∈ queryList L x then φ x else 0

lemma vn_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) : vnorm (U *ᵥ v) = vnorm v := by
  have h1 : vnorm (U *ᵥ v) ^ 2 = vnorm v ^ 2 := by
    rw [vn_sq_eq_re, vn_sq_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
    rw [hU, Matrix.one_mulVec]
  have := vn_nonneg (U *ᵥ v)
  have := vn_nonneg v
  nlinarith [sq_nonneg (vnorm (U *ᵥ v) - vnorm v), sq_nonneg (vnorm (U *ᵥ v) + vnorm v)]

lemma layer_diff (H₁ H₀ : OracleFn (tagSpec k n lam)) (q : Pairs k n)
    (hH : ∀ u', u' ≠ pairIn q → H₁ () u' = H₀ () u')
    (L : List (Call (tagSpec k n lam) W)) (hL : LayerWF L) (φ : Qb W → ℂ) :
    vnorm ((layerMat H₁ L - layerMat H₀ L) *ᵥ φ) ≤ 2 * vnorm (projQ L q φ) := by
  have hsplit : (layerMat H₁ L - layerMat H₀ L) *ᵥ φ =
      layerMat H₁ L *ᵥ projQ L q φ - layerMat H₀ L *ᵥ projQ L q φ := by
    rw [← Matrix.sub_mulVec]
    funext y
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, layerMat, Matrix.of_apply, projQ]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : q ∈ queryList L x
    · simp [hx]
    · rw [if_neg hx]
      have := layerFn_agree H₁ H₀ (pairIn q) hH L hL x (not_mem_queryList L x q hx)
      rw [this, sub_self, zero_mul, mul_zero]
  rw [hsplit]
  calc vnorm (layerMat H₁ L *ᵥ projQ L q φ - layerMat H₀ L *ᵥ projQ L q φ)
      ≤ vnorm (layerMat H₁ L *ᵥ projQ L q φ) + vnorm (layerMat H₀ L *ᵥ projQ L q φ) :=
        vn_sub_le _ _
    _ = 2 * vnorm (projQ L q φ) := by
        rw [vn_unitary _ (layerMat_unitary H₁ L hL), vn_unitary _ (layerMat_unitary H₀ L hL)]
        ring

end layers


section hybrid

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Pg (g : ℕ → Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | t + 1 => g t * Pg g t

lemma Pg_succ (g : ℕ → Matrix ι ι ℂ) (t : ℕ) : Pg g (t + 1) = g t * Pg g t := rfl

lemma Pg_unitary (g : ℕ → Matrix ι ι ℂ) (hg : ∀ s, g s ∈ Matrix.unitaryGroup ι ℂ) :
    ∀ t, Pg g t ∈ Matrix.unitaryGroup ι ℂ := by
  intro t
  induction t with
  | zero => exact one_mem _
  | succ t ih => rw [Pg_succ]; exact mul_mem (hg t) ih

lemma hybrid (g h : ℕ → Matrix ι ι ℂ) (hg : ∀ s, g s ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∀ t, vnorm (Pg g t *ᵥ v - Pg h t *ᵥ v) ≤
      ∑ s ∈ Finset.range t, vnorm ((g s - h s) *ᵥ (Pg h s *ᵥ v)) := by
  intro t
  induction t with
  | zero => simp [Pg, vnorm]
  | succ t ih =>
    rw [Finset.sum_range_succ, Pg_succ, Pg_succ]
    have e : (g t * Pg g t) *ᵥ v - (h t * Pg h t) *ᵥ v =
        g t *ᵥ (Pg g t *ᵥ v - Pg h t *ᵥ v) + (g t - h t) *ᵥ (Pg h t *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.sub_mulVec]
      abel
    rw [e]
    refine le_trans (vn_add_le _ _) ?_
    rw [vn_unitary _ (hg t)]
    linarith

lemma foldl_mul {α : Type} (M : α → Matrix ι ι ℂ) {κ : Type} :
    ∀ (l : List α) (acc : Matrix ι κ ℂ),
      l.foldl (fun acc t => M t * acc) acc = (l.map M).reverse.prod * acc := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton, Matrix.mul_assoc]

lemma ofFn_prod {r : ℕ} (M : Fin r → Matrix ι ι ℂ) :
    (List.ofFn M).reverse.prod = Pg (fun j => if h : j < r then M ⟨j, h⟩ else 1) r := by
  have hlist : List.ofFn M = (List.range r).map (fun j => if h : j < r then M ⟨j, h⟩ else 1) := by
    apply List.ext_get
    · simp
    · intro i h1 h2
      simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [List.length_ofFn] at h1
      rw [dif_pos h1]
  rw [hlist]
  have key : ∀ t, ((List.range t).map (fun j => if h : j < r then M ⟨j, h⟩ else 1)).reverse.prod =
      Pg (fun j => if h : j < r then M ⟨j, h⟩ else 1) t := by
    intro t
    induction t with
    | zero => simp [Pg]
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
        List.reverse_singleton, List.singleton_append, List.prod_cons, ih, Pg_succ]
  exact key r

end hybrid

section run

variable {k n lam r : ℕ}

/-- one round of the adversary -/
noncomputable def step (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (j : ℕ) : Matrix (Qb (Fin A.q)) (Qb (Fin A.q)) ℂ :=
  if h : j < r then A.U ⟨j, h⟩ * layerMat H (A.layers ⟨j, h⟩) else 1

lemma step_unitary (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (j : ℕ) : step A H j ∈ Matrix.unitaryGroup _ ℂ := by
  unfold step
  split_ifs with h
  · exact mul_mem (A.unitary _) (layerMat_unitary H _ (A.wf _))
  · exact one_mem _

lemma runOp_eq (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) : A.runOp H = Pg (step A H) r * A.V := by
  unfold QAdv.runOp
  rw [foldl_mul (fun t => A.U t * layerMat H (A.layers t)), ← List.ofFn_eq_map, ofFn_prod]
  rfl

end run


section quad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma probOf_outer (M : Matrix ι ι ℂ) (φ : ι → ℂ) :
    probOf M (outer φ φ) = (star φ ⬝ᵥ (M *ᵥ φ)).re := by
  unfold probOf outer
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma probOf_conj {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℂ) (R : Matrix ι κ ℂ)
    (ψ : κ → ℂ) : probOf M (R * outer ψ ψ * Rᴴ) = (star (R *ᵥ ψ) ⬝ᵥ (M *ᵥ (R *ᵥ ψ))).re := by
  have : R * outer ψ ψ * Rᴴ = outer (R *ᵥ ψ) (R *ᵥ ψ) := by
    unfold outer
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [this, probOf_outer]

lemma probOf_pull {κ : Type} [Fintype κ] [DecidableEq κ] (N : Matrix ι ι ℂ) (E : Matrix ι κ ℂ)
    (φ : κ → ℂ) : probOf (Eᴴ * N * E) (outer φ φ) = (star (E *ᵥ φ) ⬝ᵥ (N *ᵥ (E *ᵥ φ))).re := by
  rw [probOf_outer, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma povm_pull {κ O : Type} [Fintype κ] [DecidableEq κ] [Fintype O] (N : O → Matrix ι ι ℂ)
    (hN : IsPOVM N) (E : Matrix ι κ ℂ) (hE : Eᴴ * E = 1) : IsPOVM (fun o => Eᴴ * N o * E) := by
  refine ⟨fun o => (hN.1 o).conjTranspose_mul_mul_same E, ?_⟩
  show ∑ o, Eᴴ * N o * E = 1
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hN.2, Matrix.mul_one, hE]

lemma vn_isom {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix ι κ ℂ) (hE : Eᴴ * E = 1)
    (v : κ → ℂ) : vnorm (E *ᵥ v) = vnorm v := by
  have h1 : vnorm (E *ᵥ v) ^ 2 = vnorm v ^ 2 := by
    rw [vn_sq_eq_re, vn_sq_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]
  have := vn_nonneg (E *ᵥ v)
  have := vn_nonneg v
  nlinarith [sq_nonneg (vnorm (E *ᵥ v) - vnorm v), sq_nonneg (vnorm (E *ᵥ v) + vnorm v)]

lemma quad_le_one (M : Matrix ι ι ℂ) (hM1 : (1 - M).PosSemidef) (v : ι → ℂ) (hv : vnorm v = 1) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ 1 := by
  have h := hM1.re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub] at h
  simp only [RCLike.re_to_complex] at h
  have : (star v ⬝ᵥ v).re = 1 := by rw [← vn_sq_eq_re, hv]; norm_num
  linarith

end quad

section povms

variable {k n lam r : ℕ}

/-- embedding `φ ↦ |w⟩ ⊗ φ` -/
def Tw (w : Fin lam → ZMod 2) : Matrix ((Fin lam → ZMod 2) × Qb (Fin n)) (Qb (Fin n)) ℂ :=
  Matrix.of fun zy y => if zy.1 = w ∧ zy.2 = y then 1 else 0

lemma Tw_mulVec (w : Fin lam → ZMod 2) (φ : Qb (Fin n) → ℂ) :
    Tw w *ᵥ φ = taggedVec w φ := by
  funext zy
  simp only [Tw, Matrix.mulVec, dotProduct, Matrix.of_apply, taggedVec]
  by_cases h : zy.1 = w
  · simp only [h, true_and, if_true]
    rw [Finset.sum_eq_single zy.2]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
    · simp
  · simp [h]

lemma Tw_isom (w : Fin lam → ZMod 2) : (Tw (n := n) w)ᴴ * Tw (n := n) w = 1 := by
  ext y y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Tw, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (w, y)]
  · by_cases h : y = y'
    · subst h; simp
    · simp [h]
  · intro b _ hb
    by_cases h1 : b.1 = w ∧ b.2 = y
    · exact absurd (Prod.ext h1.1 h1.2) hb
    · simp [h1]
  · simp

end povms

section reprog

variable {k n lam : ℕ}

instance instDecIn (k n lam : ℕ) (o : Unit) : DecidableEq ((tagSpec k n lam).In o → ZMod 2) := by
  unfold tagSpec; infer_instance

instance instDecOut (k n lam : ℕ) (o : Unit) : DecidableEq ((tagSpec k n lam).Out o → ZMod 2) := by
  unfold tagSpec; infer_instance

/-- reprogram the oracle at one input -/
def upd (H : OracleFn (tagSpec k n lam)) (u : (Fin k ⊕ Fin n) → ZMod 2) (w : Fin lam → ZMod 2) :
    OracleFn (tagSpec k n lam) :=
  fun o => Function.update (H o) u w

lemma upd_agree (H : OracleFn (tagSpec k n lam)) (u : (Fin k ⊕ Fin n) → ZMod 2)
    (w : Fin lam → ZMod 2) : ∀ u', u' ≠ u → upd H u w () u' = H () u' := by
  intro u' hu'
  simp only [upd]
  exact Function.update_of_ne hu' _ _

lemma upd_at (H : OracleFn (tagSpec k n lam)) (u : (Fin k ⊕ Fin n) → ZMod 2)
    (w : Fin lam → ZMod 2) : upd H u w () u = w := by
  simp only [upd]
  exact Function.update_self _ _ _

lemma upd_upd (H : OracleFn (tagSpec k n lam)) (u : (Fin k ⊕ Fin n) → ZMod 2)
    (w v : Fin lam → ZMod 2) : upd (upd H u w) u v = upd H u v := by
  funext o
  simp only [upd]
  exact Function.update_idem _ _ _

lemma upd_self (H : OracleFn (tagSpec k n lam)) (u : (Fin k ⊕ Fin n) → ZMod 2) :
    upd H u (H () u) = H := by
  funext o
  simp only [upd]
  exact Function.update_eq_self _ _

/-- the oracle value at an input, with its concrete type -/
def ev (H : OracleFn (tagSpec k n lam)) (u : (Fin k ⊕ Fin n) → ZMod 2) : Fin lam → ZMod 2 := H () u

lemma ev_upd_at (H : OracleFn (tagSpec k n lam)) (u : (Fin k ⊕ Fin n) → ZMod 2)
    (w : Fin lam → ZMod 2) : ev (upd H u w) u = w := upd_at H u w

lemma sum_upd (G : OracleFn (tagSpec k n lam) → ℝ) (u : (Fin k ⊕ Fin n) → ZMod 2)
    (w : Fin lam → ZMod 2) :
    ∑ H, G (upd H u w) = (Fintype.card (Fin lam → ZMod 2) : ℝ) *
      ∑ H ∈ Finset.univ.filter (fun H : OracleFn (tagSpec k n lam) => ev H u = w), G H := by
  rw [← Finset.sum_fiberwise Finset.univ (fun H : OracleFn (tagSpec k n lam) => ev H u)]
  have hfib : ∀ v : Fin lam → ZMod 2,
      ∑ H ∈ Finset.univ.filter (fun H : OracleFn (tagSpec k n lam) => ev H u = v), G (upd H u w) =
      ∑ H ∈ Finset.univ.filter (fun H : OracleFn (tagSpec k n lam) => ev H u = w), G H := by
    intro v
    apply Finset.sum_nbij' (fun H => upd H u w) (fun H => upd H u v)
    · intro H hH
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      exact ev_upd_at H u w
    · intro H hH
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
      exact ev_upd_at H u v
    · intro H hH
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hH
      rw [upd_upd]
      have : upd H u v = upd H u (H () u) := by rw [← hH]; rfl
      rw [this, upd_self]
    · intro H hH
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hH
      rw [upd_upd]
      have : upd H u w = upd H u (H () u) := by rw [← hH]; rfl
      rw [this, upd_self]
    · intro H _; rfl
  simp only [hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma reprog (F : OracleFn (tagSpec k n lam) → (Fin lam → ZMod 2) → ℝ)
    (u : (Fin k ⊕ Fin n) → ZMod 2) :
    oracleAvg (tagSpec k n lam) (fun H => F H (ev H u)) =
      oracleAvg (tagSpec k n lam) (fun H => avg (fun w => F (upd H u w) w)) := by
  unfold oracleAvg avg
  congr 1
  rw [← Finset.sum_div, Finset.sum_comm]
  have hW : (0 : ℝ) < Fintype.card (Fin lam → ZMod 2) := by exact_mod_cast Fintype.card_pos
  simp only [fun w => sum_upd (fun H => F H w) u w]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hW.ne']
  rw [← Finset.sum_fiberwise Finset.univ (fun H : OracleFn (tagSpec k n lam) => ev H u)
    (fun H => F H (ev H u))]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro H hH
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
  rw [hH]

end reprog


section avgs

variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

lemma avg_le (f g : α → ℝ) (h : ∀ a, f a ≤ g a) : avg f ≤ avg g := by
  unfold avg
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

lemma avg_const (c : ℝ) : avg (fun _ : α => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  field_simp

lemma avg_add (f g : α → ℝ) : avg (fun a => f a + g a) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

lemma avg_mul (c : ℝ) (f : α → ℝ) : avg (fun a => c * f a) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_fsum {γ : Type} (s : Finset γ) (f : γ → α → ℝ) :
    avg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, avg (f i) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

lemma avg_comm (f : α → β → ℝ) : avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  ring

lemma avg_le_sqrt (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) : avg f ≤ Real.sqrt (avg (fun a => f a ^ 2)) := by
  apply Real.le_sqrt_of_sq_le
  unfold avg
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h1 : (∑ a, f a) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a, f a ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : α => (1 : ℝ)) f
    simpa [Finset.card_univ] using this
  show ((∑ a, f a) / (Fintype.card α : ℝ)) ^ 2 ≤ (∑ a, f a ^ 2) / (Fintype.card α : ℝ)
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  nlinarith

end avgs

lemma psd_sum {ι γ : Type} [Fintype ι] [DecidableEq ι] (s : Finset γ) (f : γ → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma quad_sum {ι γ : Type} [Fintype ι] (s : Finset γ) (f : γ → Matrix ι ι ℂ) (v : ι → ℂ) :
    (star v ⬝ᵥ ((∑ a ∈ s, f a) *ᵥ v)).re = ∑ a ∈ s, (star v ⬝ᵥ (f a *ᵥ v)).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add,
      Complex.add_re, ih]

section main

variable {k n lam r : ℕ}

noncomputable def st (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (t : ℕ) (ψ : (Fin lam → ZMod 2) × Qb (Fin n) → ℂ) :
    Qb (Fin A.q) → ℂ :=
  Pg (step A H) t *ᵥ (A.V *ᵥ ψ)

noncomputable def Emb (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (t : ℕ) (w : Fin lam → ZMod 2) :
    Matrix (Qb (Fin A.q)) (Qb (Fin n)) ℂ :=
  (Pg (step A H) t * A.V : Matrix (Qb (Fin A.q)) ((Fin lam → ZMod 2) × Qb (Fin n)) ℂ) *
    (Tw (n := n) (lam := lam) w : Matrix ((Fin lam → ZMod 2) × Qb (Fin n)) (Qb (Fin n)) ℂ)

lemma Emb_isom (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (t : ℕ) (w : Fin lam → ZMod 2) :
    (Emb A H t w)ᴴ * Emb A H t w = 1 := by
  unfold Emb
  have hP := Pg_unitary (step A H) (step_unitary A H) t
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hP
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Pg (step A H) t)ᴴ, hP, Matrix.one_mul, ← Matrix.mul_assoc A.Vᴴ, A.isom,
    Matrix.one_mul, Tw_isom]

lemma Emb_mulVec (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (t : ℕ) (w : Fin lam → ZMod 2) (φ : Qb (Fin n) → ℂ) :
    Emb A H t w *ᵥ φ = st A H t (taggedVec w φ) := by
  unfold Emb st
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Tw_mulVec]

lemma vn_hidden (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a)) (q : Pairs k n) : vnorm (hiddenVec U q) = 1 := by
  unfold hiddenVec
  rw [vn_unitary _ (hU q.1)]
  unfold vnorm ket
  rw [Finset.sum_eq_single q.2]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma vn_st (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (t : ℕ) (w : Fin lam → ZMod 2) (φ : Qb (Fin n) → ℂ) :
    vnorm (st A H t (taggedVec w φ)) = vnorm φ := by
  rw [← Emb_mulVec, vn_isom _ (Emb_isom A H t w)]


/-- the ideal game: the oracle carries no information about the hidden pair -/
lemma ideal (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : OverlapLE U ε)
    (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (w : Fin lam → ZMod 2) :
    avg (fun q : Pairs k n => (star (st A H r (taggedVec w (hiddenVec U q))) ⬝ᵥ
      (A.M q *ᵥ st A H r (taggedVec w (hiddenVec U q)))).re) ≤ 1 / (2 : ℝ) ^ k := by
  classical
  set E := Emb A H r w
  set N : Finset (Pairs k n) → Matrix (Qb (Fin A.q)) (Qb (Fin A.q)) ℂ :=
    fun L => ∑ q0, if L = {q0} then A.M q0 else 0 with hN
  have hNpovm : IsPOVM N := by
    refine ⟨fun L => psd_sum _ _ fun q0 _ => ?_, ?_⟩
    · split_ifs
      · exact A.povm.1 q0
      · exact Matrix.PosSemidef.zero
    · simp only [hN]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact A.povm.2
  have hNp : ∀ L : Finset (Pairs k n), 1 < L.card → N L = 0 := by
    intro L hL
    simp only [hN]
    apply Finset.sum_eq_zero
    intro q0 _
    rw [if_neg]
    rintro rfl
    simp at hL
  have h53 := lemma_5_3 U hU ε hε0 hε 1 one_pos (fun L => Eᴴ * N L * E)
    (povm_pull N hNpovm E (Emb_isom A H r w))
    (fun L hL => by simp only [hNp L hL, Matrix.mul_zero, Matrix.zero_mul])
  simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at h53
  refine le_trans (le_of_eq ?_) h53
  unfold listWinProb
  congr 1
  funext q
  simp only [probOf_pull, Emb_mulVec, E]
  simp only [hN, quad_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single {q}]
    · simp
    · intro L hL hLq
      rw [if_neg hLq]; simp
    · intro h; exact absurd (by simp) h
  · intro q0 _ hq0
    apply Finset.sum_eq_zero
    intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    rw [if_neg]
    · simp
    · rintro rfl
      exact hq0 (Finset.mem_singleton.mp hL).symm
  · intro h; exact absurd (Finset.mem_univ q) h

/-- the query weight on the hidden pair at round `t` -/
lemma query (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : OverlapLE U ε) (p : ℕ) (hp : 0 < p)
    (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (hA : A.WidthLE p) (H : OracleFn (tagSpec k n lam)) (w : Fin lam → ZMod 2) (t : Fin r) :
    avg (fun q : Pairs k n =>
      vnorm (projQ (A.layers t) q (st A H t (taggedVec w (hiddenVec U q)))) ^ 2) ≤
        (1 + ((p : ℝ) - 1) * ε) / (2 : ℝ) ^ k := by
  classical
  set E := Emb A H t w
  set N : Finset (Pairs k n) → Matrix (Qb (Fin A.q)) (Qb (Fin A.q)) ℂ :=
    fun L => Matrix.diagonal (fun x => if queryList (A.layers t) x = L then 1 else 0) with hN
  have hNpovm : IsPOVM N := by
    refine ⟨fun L => ?_, ?_⟩
    · simp only [hN]
      apply Matrix.PosSemidef.diagonal
      intro x
      by_cases h : queryList (A.layers t) x = L <;> simp [h]
    · ext x y
      rw [Matrix.sum_apply]
      simp only [hN, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [if_true]
        rw [Finset.sum_ite_eq]
        simp
      · simp [hxy]
  have hNp : ∀ L : Finset (Pairs k n), p < L.card → N L = 0 := by
    intro L hL
    simp only [hN]
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with h1 h2 <;> try rfl
    exfalso
    have h3 := queryList_card (A.layers t) x
    have h4 := hA t
    rw [h2] at h3
    omega
  have h53 := lemma_5_3 U hU ε hε0 hε p hp (fun L => Eᴴ * N L * E)
    (povm_pull N hNpovm E (Emb_isom A H t w))
    (fun L hL => by simp only [hNp L hL, Matrix.mul_zero, Matrix.zero_mul])
  refine le_trans (le_of_eq ?_) h53
  unfold listWinProb
  congr 1
  funext q
  simp only [probOf_pull, Emb_mulVec, E]
  set v := st A H t (taggedVec w (hiddenVec U q))
  have hdiag : ∀ L, (star v ⬝ᵥ (N L *ᵥ v)).re =
      ∑ x, (if queryList (A.layers t) x = L then ‖v x‖ ^ 2 else 0) := by
    intro L
    simp only [hN, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs
    · rw [one_mul, RCLike.star_def, Complex.conj_mul']; norm_cast
    · simp
  simp only [hdiag]
  rw [Finset.sum_comm, vn_sq]
  apply Finset.sum_congr rfl
  intro x _
  simp only [projQ]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp


lemma one_sub_M_psd (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (q : Pairs k n) : (1 - A.M q).PosSemidef := by
  classical
  have h := A.povm.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)] at h
  have : 1 - A.M q = ∑ o ∈ Finset.univ.erase q, A.M o := by rw [← h]; abel
  rw [this]
  exact psd_sum _ _ fun o _ => A.povm.1 o

/-- the value of the final measurement -/
noncomputable def Fv (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (w : Fin lam → ZMod 2) (q : Pairs k n) : ℝ :=
  (star (st A H r (taggedVec w (hiddenVec U q))) ⬝ᵥ
    (A.M q *ᵥ st A H r (taggedVec w (hiddenVec U q)))).re

/-- the query weights -/
noncomputable def Qw (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (w : Fin lam → ZMod 2) (q : Pairs k n) (t : Fin r) : ℝ :=
  vnorm (projQ (A.layers t) q (st A H t (taggedVec w (hiddenVec U q))))

lemma outProb_eq (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (w : Fin lam → ZMod 2) (q : Pairs k n) :
    A.outProb H (outer (taggedVec w (hiddenVec U q)) (taggedVec w (hiddenVec U q))) q =
      Fv U A H w q := by
  unfold QAdv.outProb Fv
  rw [probOf_conj, runOp_eq, ← Matrix.mulVec_mulVec]
  rfl

lemma step_bound (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a))
    (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (H : OracleFn (tagSpec k n lam)) (w : Fin lam → ZMod 2) (q : Pairs k n) :
    Fv U A (upd H (pairIn q) w) w q ≤ Fv U A H w q + 2 * ∑ t : Fin r, Qw U A H w q t := by
  set ψ := taggedVec w (hiddenVec U q)
  set H₁ := upd H (pairIn q) w
  have hψ : vnorm (hiddenVec U q) = 1 := vn_hidden U hU q
  have htd := td_bound (A.M q) (A.povm.1 q) (one_sub_M_psd A q) (st A H₁ r ψ) (st A H r ψ)
    (by rw [vn_st, hψ]) (by rw [vn_st, hψ])
  have hhyb := hybrid (step A H₁) (step A H) (step_unitary A H₁) (A.V *ᵥ ψ) r
  have hterm : ∀ s ∈ Finset.range r, vnorm ((step A H₁ s - step A H s) *ᵥ
      (Pg (step A H) s *ᵥ (A.V *ᵥ ψ))) ≤
      2 * (if hs : s < r then Qw U A H w q ⟨s, hs⟩ else 0) := by
    intro s hs
    have hs' : s < r := Finset.mem_range.mp hs
    rw [dif_pos hs']
    unfold step
    rw [dif_pos hs', dif_pos hs', ← Matrix.mul_sub, ← Matrix.mulVec_mulVec,
      vn_unitary _ (A.unitary _)]
    exact layer_diff H₁ H q (upd_agree H (pairIn q) w) _ (A.wf _) _
  have hsum : ∑ s ∈ Finset.range r, (2 * (if hs : s < r then Qw U A H w q ⟨s, hs⟩ else 0)) =
      2 * ∑ t : Fin r, Qw U A H w q t := by
    rw [← Finset.mul_sum, Finset.sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [dif_pos t.isLt]
  have h1 : vnorm (st A H₁ r ψ - st A H r ψ) ≤ 2 * ∑ t : Fin r, Qw U A H w q t := by
    unfold st
    rw [← hsum]
    exact le_trans hhyb (Finset.sum_le_sum hterm)
  have h2 := le_trans (le_abs_self _) htd
  unfold Fv
  linarith

end main

end L54

open L54 in
theorem solution {k n lam : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a)) (ε : ℝ) (hε : OverlapLE U ε) (p r : ℕ) (hp : 0 < p)
    (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r)
    (hA : A.WidthLE p) :
    gameG U A ≤
      1 / (2 : ℝ) ^ k + 2 * r * Real.sqrt ((1 + ((p : ℝ) - 1) * ε) / (2 : ℝ) ^ k) := by
  classical
  haveI : Nonempty (OracleFn (tagSpec k n lam)) := ⟨fun _ _ _ => 0⟩
  -- the game in terms of `Fv`
  have hG : gameG U A = avg (fun q : Pairs k n => oracleAvg (tagSpec k n lam)
      (fun H => avg (fun w => Fv U A (upd H (pairIn q) w) w q))) := by
    unfold gameG
    simp only [oracleAvg]
    rw [avg_comm]
    congr 1
    funext q
    have := reprog (fun H z => A.outProb H (outer (taggedVec z (hiddenVec U q))
      (taggedVec z (hiddenVec U q))) q) (pairIn q)
    simp only [oracleAvg] at this
    rw [show (fun H : OracleFn (tagSpec k n lam) => A.outProb H (outer (taggedVec (H () (Sum.elim q.1 q.2))
        (hiddenVec U q)) (taggedVec (H () (Sum.elim q.1 q.2)) (hiddenVec U q))) q) =
        (fun H => A.outProb H (outer (taggedVec (ev H (pairIn q)) (hiddenVec U q))
          (taggedVec (ev H (pairIn q)) (hiddenVec U q))) q) from rfl, this]
    simp only [outProb_eq]
  have hFle1 : ∀ H w q, Fv U A H w q ≤ 1 := by
    intro H w q
    unfold Fv
    apply quad_le_one _ (one_sub_M_psd A q)
    rw [vn_st, vn_hidden U hU q]
  have hsqrt0 : 0 ≤ 2 * (r : ℝ) * Real.sqrt ((1 + ((p : ℝ) - 1) * ε) / (2 : ℝ) ^ k) := by positivity
  by_cases hk : k = 0
  · -- trivial case
    subst hk
    rw [hG]
    have : avg (fun q : Pairs 0 n => oracleAvg (tagSpec 0 n lam)
        (fun H => avg (fun w => Fv U A (upd H (pairIn q) w) w q))) ≤ 1 := by
      calc _ ≤ avg (fun _ : Pairs 0 n => (1 : ℝ)) := avg_le _ _ fun q => by
              unfold oracleAvg
              calc _ ≤ avg (fun _ : OracleFn (tagSpec 0 n lam) => (1 : ℝ)) := avg_le _ _ fun H =>
                      le_trans (avg_le _ _ fun w => hFle1 _ _ _) (le_of_eq (avg_const 1))
                _ = 1 := avg_const 1
        _ = 1 := avg_const 1
    have h1 : (1 : ℝ) ≤ 1 / (2 : ℝ) ^ 0 := by norm_num
    linarith
  · -- `ε ≥ 0` since there are two distinct pairs
    have hε0 : 0 ≤ ε := by
      have hk1 : 0 < k := Nat.pos_of_ne_zero hk
      set q0 : Pairs k n := (0, 0)
      set q1 : Pairs k n := (Function.update 0 ⟨0, hk1⟩ 1, 0)
      have hne : q0 ≠ q1 := by
        intro h
        have := congrArg (fun q : Pairs k n => q.1 ⟨0, hk1⟩) h
        simp [q0, q1] at this
      exact le_trans (norm_nonneg _) (hε q0 q1 hne)
    set B := (1 + ((p : ℝ) - 1) * ε) / (2 : ℝ) ^ k
    rw [hG]
    calc avg (fun q : Pairs k n => oracleAvg (tagSpec k n lam)
          (fun H => avg (fun w => Fv U A (upd H (pairIn q) w) w q)))
        ≤ avg (fun q : Pairs k n => oracleAvg (tagSpec k n lam)
          (fun H => avg (fun w => Fv U A H w q + 2 * ∑ t : Fin r, Qw U A H w q t))) := by
          apply avg_le; intro q
          unfold oracleAvg
          apply avg_le; intro H
          apply avg_le; intro w
          exact step_bound U hU A H w q
      _ = oracleAvg (tagSpec k n lam) (fun H => avg (fun w =>
            avg (fun q => Fv U A H w q) + 2 * ∑ t : Fin r, avg (fun q => Qw U A H w q t))) := by
          unfold oracleAvg
          rw [avg_comm]
          congr 1; funext H
          rw [avg_comm]
          congr 1; funext w
          rw [avg_add, avg_mul, avg_fsum]
      _ ≤ oracleAvg (tagSpec k n lam) (fun H => avg (fun w =>
            1 / (2 : ℝ) ^ k + 2 * ∑ _t : Fin r, Real.sqrt B)) := by
          unfold oracleAvg
          apply avg_le; intro H
          apply avg_le; intro w
          have h1 := ideal U hU ε hε0 hε A H w
          have h2 : ∀ t : Fin r, avg (fun q => Qw U A H w q t) ≤ Real.sqrt B := by
            intro t
            refine le_trans (avg_le_sqrt _ fun q => vn_nonneg _) ?_
            exact Real.sqrt_le_sqrt (query U hU ε hε0 hε p hp A hA H w t)
          have h3 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => h2 t
          have h1' : avg (fun q => Fv U A H w q) ≤ 1 / (2 : ℝ) ^ k := h1
          linarith
      _ = 1 / (2 : ℝ) ^ k + 2 * r * Real.sqrt B := by
          unfold oracleAvg
          rw [avg_const, avg_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
