-- Prove2me | solution 1 for TransducerLCU.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:02:21.693194+00:00
-- url     : https://prove2.me/submissions/0d00a66b-c7b3-4cf5-9f87-87a63e397cf0

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_65.hex_74.Def_TransducerLCU_ClockTransducer

open Matrix
open scoped Matrix.Norms.L2Operator

open TransducerLCU

namespace P2M_440cbf1b

/-! ## Norm facts for the L2 operator norm -/

lemma norm_one_le' {n : Type} [Fintype n] [DecidableEq n] : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h1
  nlinarith [norm_nonneg (1 : Matrix n n ℂ)]

lemma norm_le_one_of_unitary {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U
  have h2 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [h2] at h1
  nlinarith [norm_nonneg U, norm_one_le' (n := n)]

lemma norm_toBlocks₂₂_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) : ‖S.toBlocks₂₂‖ ≤ ‖S‖ := by
  set J : Matrix (ι ⊕ κ) κ ℂ := Matrix.fromRows 0 1 with hJdef
  have hJ : S.toBlocks₂₂ = Jᴴ * S * J := by
    ext p q
    simp [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₂, Matrix.one_apply]
  have hJJ : Jᴴ * J = 1 := by
    simp [J, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  have hJn : ‖J‖ ≤ 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self J
    rw [hJJ] at h1
    nlinarith [norm_nonneg J, norm_one_le' (n := κ)]
  have hJn' : ‖Jᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hJn
  rw [hJ]
  calc ‖Jᴴ * S * J‖ ≤ ‖Jᴴ * S‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Jᴴ‖ * ‖S‖) * ‖J‖ := by
        gcongr
        exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1 * ‖S‖) * 1 := by gcongr
    _ = ‖S‖ := by ring

lemma norm_pow_le_one' {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : ‖A‖ ≤ 1) (i : ℕ) : ‖A ^ i‖ ≤ 1 := by
  induction i with
  | zero => rw [pow_zero]; exact norm_one_le'
  | succ i ih =>
    rw [pow_succ]
    calc ‖A ^ i * A‖ ≤ ‖A ^ i‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 := by nlinarith [norm_nonneg (A ^ i), norm_nonneg A]

lemma sum_norm_sq_mulVec_unitary {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (ψ : n → ℂ) :
    ∑ i, ‖(U *ᵥ ψ) i‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  have key : ∀ w : n → ℂ, ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.star_def, Complex.conj_mul']
  have h2 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  apply Complex.ofReal_injective
  rw [key, key, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h2,
    Matrix.one_mulVec]

lemma vnorm_sq {n : Type} [Fintype n] (v : n → ℂ) : vnorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold vnorm
  exact Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))

/-! ## Prefix and suffix products -/

variable {H : Type} [Fintype H] [DecidableEq H] {L : ℕ}

/-- The layer `G_{k+1} O_k`. -/
def Mx (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ) (k : Fin L) :
    Matrix H H ℂ := G k.succ * O k

/-- The list of layers. -/
def layers (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ) :
    List (Matrix H H ℂ) := List.ofFn (Mx G O)

/-- Prefix products `G_n O_{n-1} ⋯ G_1 O_0 G_0`. -/
def pre (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ) (n : ℕ) : Matrix H H ℂ :=
  ((layers G O).take n).foldl (fun acc M => M * acc) (G 0)

/-- Suffix products `G_L O_{L-1} ⋯ G_{n+1} O_n`. -/
def suf (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ) (n : ℕ) : Matrix H H ℂ :=
  ((layers G O).drop n).foldl (fun acc M => M * acc) 1

/-- The catalyst map. -/
def Gam (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ) :
    Matrix (Fin L × H) H ℂ := fun p h => pre G O p.1.val p.2 h

/-- The explicit `E (I - T)⁻¹`. -/
def Xm (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ) :
    Matrix H (Fin L × H) ℂ := fun h q => suf G O q.1.val h q.2

lemma foldl_mul_eq {α : Type*} [Monoid α] (l : List α) (a : α) :
    l.foldl (fun acc M => M * acc) a = l.foldl (fun acc M => M * acc) 1 * a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [ih (b * a), ih (b * 1), mul_one, mul_assoc]

lemma foldl_mem_unitary {n : Type} [Fintype n] [DecidableEq n] (l : List (Matrix n n ℂ))
    (a : Matrix n n ℂ) (ha : a ∈ unitaryGroup n ℂ) (hl : ∀ x ∈ l, x ∈ unitaryGroup n ℂ) :
    l.foldl (fun acc M => M * acc) a ∈ unitaryGroup n ℂ := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons b l ih =>
    simp only [List.foldl_cons]
    exact ih _ (mul_mem (hl b (by simp)) ha) (fun x hx => hl x (by simp [hx]))

section prods

variable (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ)

lemma pre_zero : pre G O 0 = G 0 := by simp [pre]

lemma pre_succ (n : Fin L) : pre G O (n.val + 1) = Mx G O n * pre G O n.val := by
  unfold pre
  rw [List.take_add_one, List.foldl_append]
  have : (layers G O)[n.val]? = some (Mx G O n) := by
    simp [layers]
  rw [this]
  simp

lemma pre_L : pre G O L = circuitProd G O := by
  unfold pre circuitProd layers Mx
  rw [List.take_of_length_le (by simp)]

lemma suf_L : suf G O L = 1 := by
  unfold suf
  rw [List.drop_of_length_le (by simp [layers])]
  simp

lemma suf_succ (n : Fin L) : suf G O n.val = suf G O (n.val + 1) * Mx G O n := by
  unfold suf
  rw [List.drop_eq_getElem_cons (by simp [layers]), List.foldl_cons, foldl_mul_eq _ (_ * 1)]
  simp [layers]

variable {G O}

lemma Mx_unitary (hG : ∀ k, G k ∈ unitaryGroup H ℂ) (hO : ∀ k, O k ∈ unitaryGroup H ℂ)
    (k : Fin L) : Mx G O k ∈ unitaryGroup H ℂ := mul_mem (hG _) (hO _)

lemma layers_unitary (hG : ∀ k, G k ∈ unitaryGroup H ℂ) (hO : ∀ k, O k ∈ unitaryGroup H ℂ) :
    ∀ x ∈ layers G O, x ∈ unitaryGroup H ℂ := by
  intro x hx
  simp only [layers, List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  exact Mx_unitary hG hO k

lemma pre_unitary (hG : ∀ k, G k ∈ unitaryGroup H ℂ) (hO : ∀ k, O k ∈ unitaryGroup H ℂ)
    (n : ℕ) : pre G O n ∈ unitaryGroup H ℂ :=
  foldl_mem_unitary _ _ (hG 0) (fun x hx => layers_unitary hG hO x (List.mem_of_mem_take hx))

lemma suf_unitary (hG : ∀ k, G k ∈ unitaryGroup H ℂ) (hO : ∀ k, O k ∈ unitaryGroup H ℂ)
    (n : ℕ) : suf G O n ∈ unitaryGroup H ℂ :=
  foldl_mem_unitary _ _ (one_mem _) (fun x hx => layers_unitary hG hO x (List.mem_of_mem_drop hx))

end prods

/-! ## Block computations -/

section blocks

variable (G : Fin (L + 1) → Matrix H H ℂ) (O : Fin L → Matrix H H ℂ)

lemma clockE_apply (h : H) (q : Fin L × H) :
    clockE G O h q = if q.1.val + 1 = L then Mx G O q.1 h q.2 else 0 := by
  unfold clockE Mx
  split_ifs with hq
  · have : Fin.last L = q.1.succ := Fin.ext (by simp; omega)
    rw [this]
  · rfl

lemma clockT_apply (p q : Fin L × H) :
    clockT G O p q = if p.1.val = q.1.val + 1 then Mx G O q.1 p.2 q.2 else 0 := rfl

lemma clockB_apply (p : Fin L × H) (h : H) :
    clockB G p h = if p.1.val = 0 then G 0 p.2 h else 0 := rfl

lemma clockE_one_mul_select : clockE G (fun _ => 1) * selectOp O = clockE G O := by
  ext h q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [clockE_apply, selectOp, if_true, Mx, Matrix.mul_one]
    split_ifs with hq
    · simp [Matrix.mul_apply]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x _
    simp [selectOp, hb]
  · simp

lemma clockT_one_mul_select : clockT G (fun _ => 1) * selectOp O = clockT G O := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [clockT_apply, selectOp, if_true, Mx, Matrix.mul_one]
    split_ifs with hq
    · simp [Matrix.mul_apply]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x _
    simp [selectOp, hb]
  · simp

lemma clock_factor :
    clockTransducer G O = clockTransducer G (fun _ => 1) * fromBlocks 1 0 0 (selectOp O) := by
  unfold clockTransducer
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, clockE_one_mul_select,
    clockT_one_mul_select]

lemma clock_unitary (hL : 1 ≤ L) (hG : ∀ k, G k ∈ unitaryGroup H ℂ)
    (hO : ∀ k, O k ∈ unitaryGroup H ℂ) :
    clockTransducer G O ∈ unitaryGroup (H ⊕ (Fin L × H)) ℂ := by
  have hM : ∀ k a b, ∑ h, star (Mx G O k h a) * Mx G O k h b = (1 : Matrix H H ℂ) a b := by
    intro k a b
    have := Matrix.mem_unitaryGroup_iff'.mp (Mx_unitary hG hO k)
    rw [Matrix.star_eq_conjTranspose] at this
    have := congrFun (congrFun this a) b
    simpa [Matrix.mul_apply] using this
  have hG0 : ∀ a b, ∑ h, star (G 0 h a) * G 0 h b = (1 : Matrix H H ℂ) a b := by
    intro a b
    have := Matrix.mem_unitaryGroup_iff'.mp (hG 0)
    rw [Matrix.star_eq_conjTranspose] at this
    have := congrFun (congrFun this a) b
    simpa [Matrix.mul_apply] using this
  have hD : clockD G = 0 := by
    unfold clockD
    rw [if_neg (by omega)]
  have hBT : (clockB G)ᴴ * clockT G O = 0 := by
    ext h q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro r1 _
    apply Finset.sum_eq_zero
    intro r2 _
    simp only [Matrix.conjTranspose_apply, clockB_apply, clockT_apply]
    by_cases h1 : r1.val = 0
    · rw [if_neg (show ¬ r1.val = q.1.val + 1 by omega)]
      simp
    · rw [if_neg h1]
      simp
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  unfold clockTransducer
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, hD]
  simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, hBT, ?_, ?_⟩
  · -- Bᴴ B = 1
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hL⟩]
    · simp only [Matrix.conjTranspose_apply, clockB_apply, if_true]
      exact hG0 a b
    · intro r _ hr
      have : r.val ≠ 0 := fun h => hr (Fin.ext h)
      apply Finset.sum_eq_zero
      intro x _
      simp [Matrix.conjTranspose_apply, clockB_apply, this]
    · simp
  · -- Tᴴ B = 0
    rw [← Matrix.conjTranspose_conjTranspose (clockB G), ← Matrix.conjTranspose_mul, hBT,
      Matrix.conjTranspose_zero]
  · -- Eᴴ E + Tᴴ T = 1
    ext ⟨q1, q2⟩ ⟨q1', q2'⟩
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, clockE_apply, clockT_apply]
    by_cases hq : q1 = q1'
    · subst hq
      by_cases hlast : q1.val + 1 = L
      · rw [Finset.sum_eq_zero (fun r1 _ => Finset.sum_eq_zero (fun r2 _ => by
            rw [if_neg (show ¬ r1.val = q1.val + 1 by omega)]; simp))]
        simp only [if_pos hlast, add_zero]
        rw [hM q1 q2 q2']
        simp [Matrix.one_apply]
      · rw [Finset.sum_eq_zero (fun h _ => by simp [hlast]), zero_add,
          Finset.sum_eq_single ⟨q1.val + 1, by omega⟩]
        · simp only [if_true]
          rw [hM q1 q2 q2']
          simp [Matrix.one_apply]
        · intro r _ hr
          have : r.val ≠ q1.val + 1 := fun h => hr (Fin.ext h)
          apply Finset.sum_eq_zero
          intro x _
          simp [this]
        · simp
    · rw [Finset.sum_eq_zero (fun h _ => ?_),
        Finset.sum_eq_zero (fun r1 _ => Finset.sum_eq_zero (fun r2 _ => ?_))]
      · simp [Matrix.one_apply, hq]
      · by_cases h1 : r1.val = q1.val + 1
        · rw [if_neg (show ¬ r1.val = q1'.val + 1 from fun h2 => hq (Fin.ext (by omega)))]
          simp
        · rw [if_neg h1]
          simp
      · by_cases h1 : q1.val + 1 = L
        · rw [if_neg (show ¬ q1'.val + 1 = L from fun h2 => hq (Fin.ext (by omega)))]
          simp
        · rw [if_neg h1]
          simp

lemma clockE_mul_Gam (hL : 1 ≤ L) : clockE G O * Gam G O = circuitProd G O := by
  have hc : L - 1 + 1 = L := by omega
  have hpre : pre G O L = Mx G O ⟨L - 1, by omega⟩ * pre G O (L - 1) := by
    have := pre_succ G O ⟨L - 1, by omega⟩
    simp only [hc] at this
    exact this
  ext h h'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ⟨L - 1, by omega⟩]
  · simp only [clockE_apply, Gam, hc, eq_self_iff_true, if_true]
    rw [← pre_L, hpre, Matrix.mul_apply]
  · intro b _ hb
    have : b.val + 1 ≠ L := fun h => hb (Fin.ext (by simp; omega))
    apply Finset.sum_eq_zero
    intro x _
    simp [clockE_apply, this]
  · simp

lemma clockB_add_T_Gam : clockB G + clockT G O * Gam G O = Gam G O := by
  ext ⟨p1, p2⟩ h'
  rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [clockB_apply, clockT_apply, Gam]
  rcases Nat.eq_zero_or_pos p1.val with h0 | hpos
  · rw [Finset.sum_eq_zero (fun r1 _ => Finset.sum_eq_zero (fun r2 _ => by
        rw [if_neg (by omega)]; simp))]
    simp only [h0, eq_self_iff_true, if_true, add_zero]
    rw [pre_zero]
  · rw [if_neg (by omega), zero_add, Finset.sum_eq_single ⟨p1.val - 1, by omega⟩]
    · have hc : p1.val - 1 + 1 = p1.val := by omega
      simp only [hc, eq_self_iff_true, if_true]
      have := pre_succ G O ⟨p1.val - 1, by omega⟩
      simp only [hc] at this
      rw [this, Matrix.mul_apply]
    · intro b _ hb
      have : p1.val ≠ b.val + 1 := fun h => hb (Fin.ext (by simp; omega))
      apply Finset.sum_eq_zero
      intro x _
      simp [this]
    · simp

lemma clockT_pow_apply (n : ℕ) :
    ∀ p q : Fin L × H, p.1.val ≠ q.1.val + n → (clockT G O ^ n) p q = 0 := by
  induction n with
  | zero =>
    intro p q hpq
    rw [pow_zero, Matrix.one_apply, if_neg]
    rintro rfl
    exact hpq rfl
  | succ n ih =>
    intro p q hpq
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r.1.val = q.1.val + 1
    · rw [ih p r (by omega), zero_mul]
    · rw [clockT_apply, if_neg hr, mul_zero]

lemma clockT_pow_L : clockT G O ^ L = 0 := by
  ext p q
  have := p.1.isLt
  rw [clockT_pow_apply G O L p q (by omega), Matrix.zero_apply]

lemma Xm_mul : Xm G O * (1 - clockT G O) = clockE G O := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  ext h ⟨q1, q2⟩
  rw [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Xm, clockT_apply, clockE_apply]
  by_cases hlast : q1.val + 1 = L
  · rw [Finset.sum_eq_zero (fun r1 _ => Finset.sum_eq_zero (fun r2 _ => by
        rw [if_neg (by omega)]; simp))]
    rw [if_pos hlast, sub_zero, suf_succ G O q1, hlast, suf_L, Matrix.one_mul]
  · rw [if_neg hlast, Finset.sum_eq_single ⟨q1.val + 1, by omega⟩]
    · simp only [eq_self_iff_true, if_true]
      rw [suf_succ G O q1, Matrix.mul_apply, sub_self]
    · intro b _ hb
      have : b.val ≠ q1.val + 1 := fun h => hb (Fin.ext h)
      apply Finset.sum_eq_zero
      intro x _
      simp [this]
    · simp

lemma Xm_mul_conjTranspose (hG : ∀ k, G k ∈ unitaryGroup H ℂ)
    (hO : ∀ k, O k ∈ unitaryGroup H ℂ) : Xm G O * (Xm G O)ᴴ = (L : ℂ) • 1 := by
  ext h h'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.conjTranspose_apply, Xm]
  have hs : ∀ q1 : Fin L, ∑ x, suf G O q1.val h x * star (suf G O q1.val h' x) =
      (1 : Matrix H H ℂ) h h' := by
    intro q1
    have := Matrix.mem_unitaryGroup_iff.mp (suf_unitary hG hO q1.val)
    rw [Matrix.star_eq_conjTranspose] at this
    have := congrFun (congrFun this h) h'
    simpa [Matrix.mul_apply] using this
  rw [Finset.sum_congr rfl (fun q1 _ => hs q1)]
  simp

end blocks

end P2M_440cbf1b

open P2M_440cbf1b in
theorem solution {H : Type} [Fintype H] [DecidableEq H] (L : ℕ) (hL : 1 ≤ L)
    (G : Fin (L + 1) → Matrix H H ℂ) (hG : ∀ k, G k ∈ Matrix.unitaryGroup H ℂ) :
    ∃ W₀ W₁ : Matrix (H ⊕ (Fin L × H)) (H ⊕ (Fin L × H)) ℂ,
      W₀ ∈ Matrix.unitaryGroup (H ⊕ (Fin L × H)) ℂ ∧
      W₁ ∈ Matrix.unitaryGroup (H ⊕ (Fin L × H)) ℂ ∧
      ∀ O : Fin L → Matrix H H ℂ, (∀ k, O k ∈ Matrix.unitaryGroup H ℂ) →
        clockTransducer G O = W₁ * Matrix.fromBlocks 1 0 0 (selectOp O) * W₀ ∧
        (∃ Γ : Matrix (Fin L × H) H ℂ, IsTransducer (clockTransducer G O) (circuitProd G O) Γ) ∧
        dBlock (clockTransducer G O) = 0 ∧
        tBlock (clockTransducer G O) ^ L = 0 ∧
        IsUnit (1 - tBlock (clockTransducer G O)) ∧
        circuitProd G O = eBlock (clockTransducer G O) *
          (1 - tBlock (clockTransducer G O))⁻¹ * bBlock (clockTransducer G O) ∧
        resolventNorm (clockTransducer G O) ≤ L ∧
        (∀ ψ : H → ℂ, vnorm (((1 - tBlock (clockTransducer G O))⁻¹ *
            bBlock (clockTransducer G O)) *ᵥ ψ) ^ 2 = L * vnorm ψ ^ 2) ∧
        (Nonempty H → ‖eBlock (clockTransducer G O) * (1 - tBlock (clockTransducer G O))⁻¹‖ =
          Real.sqrt L) := by
  refine ⟨1, clockTransducer G (fun _ => 1), one_mem _,
    clock_unitary G _ hL hG (fun _ => one_mem _), ?_⟩
  intro O hO
  have hSU : clockTransducer G O ∈ unitaryGroup (H ⊕ (Fin L × H)) ℂ := clock_unitary G O hL hG hO
  have hT : tBlock (clockTransducer G O) = clockT G O := Matrix.toBlocks_fromBlocks₂₂ _ _ _ _
  have hE : eBlock (clockTransducer G O) = clockE G O := Matrix.toBlocks_fromBlocks₁₂ _ _ _ _
  have hB : bBlock (clockTransducer G O) = clockB G := Matrix.toBlocks_fromBlocks₂₁ _ _ _ _
  have hD0 : clockD G = 0 := by
    unfold clockD
    rw [if_neg (by omega)]
  have hD : dBlock (clockTransducer G O) = 0 := by
    rw [← hD0]
    exact Matrix.toBlocks_fromBlocks₁₁ _ _ _ _
  have hnil : clockT G O ^ L = 0 := clockT_pow_L G O
  have hunit : IsUnit (1 - clockT G O) := IsNilpotent.isUnit_one_sub ⟨L, hnil⟩
  have hdet : IsUnit (1 - clockT G O).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hGam : (1 - clockT G O)⁻¹ * clockB G = Gam G O := by
    have h1 : (1 - clockT G O) * Gam G O = clockB G := by
      have h2 := clockB_add_T_Gam G O
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add]
      exact h2.symm
    rw [← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hTn : ‖clockT G O‖ ≤ 1 := by
    rw [← hT]
    exact (norm_toBlocks₂₂_le _).trans (norm_le_one_of_unitary hSU)
  rw [hT, hE, hB]
  refine ⟨by rw [Matrix.mul_one]; exact clock_factor G O, ⟨Gam G O, hSU, ?_⟩, hD, hnil, hunit,
    ?_, ?_, ?_, ?_⟩
  · -- transducer equation
    unfold clockTransducer
    rw [fromBlocks_mul_fromRows, hD0, Matrix.zero_mul, zero_add, clockE_mul_Gam G O hL,
      Matrix.mul_one, clockB_add_T_Gam]
  · -- V = E (1 - T)⁻¹ B
    rw [Matrix.mul_assoc, hGam, clockE_mul_Gam G O hL]
  · -- resolvent norm
    unfold resolventNorm
    rw [hT]
    have hinv : (1 - clockT G O)⁻¹ = ∑ i ∈ Finset.range L, clockT G O ^ i := by
      apply Matrix.inv_eq_right_inv
      rw [mul_neg_geom_sum, hnil, sub_zero]
    rw [hinv]
    calc ‖∑ i ∈ Finset.range L, clockT G O ^ i‖
        ≤ ∑ i ∈ Finset.range L, ‖clockT G O ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range L, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => norm_pow_le_one' hTn i)
      _ = L := by simp
  · -- vnorm identity
    intro ψ
    rw [hGam, vnorm_sq, vnorm_sq, Fintype.sum_prod_type]
    have hrow : ∀ p : Fin L, ∑ h : H, ‖(Gam G O *ᵥ ψ) (p, h)‖ ^ 2 = ∑ h : H, ‖ψ h‖ ^ 2 := by
      intro p
      exact sum_norm_sq_mulVec_unitary (pre_unitary hG hO p.val) ψ
    rw [Finset.sum_congr rfl (fun p _ => hrow p)]
    simp
  · -- norm of E (1 - T)⁻¹
    intro hne
    have hX : clockE G O * (1 - clockT G O)⁻¹ = Xm G O := by
      rw [← Xm_mul G O, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [hX]
    have h1 : ‖Xm G O‖ * ‖Xm G O‖ = L := by
      rw [← Matrix.l2_opNorm_conjTranspose (Xm G O), ← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.conjTranspose_conjTranspose, Xm_mul_conjTranspose G O hG hO, norm_smul,
        CStarRing.norm_one, mul_one]
      simp
    rw [← h1, Real.sqrt_mul_self (norm_nonneg _)]
