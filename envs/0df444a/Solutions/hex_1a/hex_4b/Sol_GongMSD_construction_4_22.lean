-- Prove2me | solution 1 for GongMSD.construction_4_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:45:27.839912+00:00
-- url     : https://prove2.me/submissions/c3149c55-c779-4f7b-8219-0def9a8405c9

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C422

abbrev F4 := BinField 2

theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

theorem two4 : (2 : F4) = 0 := by
  have h11 : (1 : F4) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

/-! ### A computable model of `F_4`: `0, 1, 2 = ω, 3 = ω + 1 = ω²` -/

def madd4 (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

def mmul4 (a b : Fin 4) : Fin 4 :=
  ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]] a b

def emb4 (ω : F4) : Fin 4 → F4 := ![0, 1, ω, ω + 1]

theorem emb_add (ω : F4) (a b : Fin 4) : emb4 ω (madd4 a b) = emb4 ω a + emb4 ω b := by
  have h2 := two4
  fin_cases a <;> fin_cases b <;> simp [madd4, emb4] <;> grind

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem emb_mul (a b : Fin 4) : emb4 ω (mmul4 a b) = emb4 ω a * emb4 ω b := by
  have h2 := two4
  fin_cases a <;> fin_cases b <;> simp [mmul4, emb4] <;> grind

theorem emb_inj : Function.Injective (emb4 ω) := by
  have h2 := two4
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emb4] at h ⊢ <;> grind

theorem emb_bij : Function.Bijective (emb4 ω) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj ω hω, by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num⟩

end

/-! ### The trace `F_4 → F_2` -/

theorem trace_formula4 (x : F4) : algebraMap (ZMod 2) F4 (tr x) = x + x ^ 2 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (2:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ]

theorem tr4_add (x y : F4) : tr (x + y) = tr x + tr y := by
  unfold tr; exact map_add _ x y

theorem tr4_smul (c : ZMod 2) (x : F4) : tr (algebraMap (ZMod 2) F4 c * x) = c * tr x := by
  unfold tr; rw [← Algebra.smul_def, map_smul, smul_eq_mul]

def trM4 (m : Fin 4) : Fin 4 := madd4 m (mmul4 m m)

theorem tr_emb (ω : F4) (hω : ω ^ 2 = ω + 1) (m : Fin 4) :
    tr (emb4 ω m) = if trM4 m = 1 then 1 else 0 := by
  apply (algebraMap (ZMod 2) F4).injective
  rw [trace_formula4]
  have : emb4 ω (trM4 m) = emb4 ω m + emb4 ω m ^ 2 := by
    rw [trM4, emb_add, emb_mul ω hω]; ring
  rw [← this]
  have h01 : ∀ m : Fin 4, trM4 m = 0 ∨ trM4 m = 1 := by decide
  rcases h01 m with h | h
  · rw [h, if_neg (by decide)]; simp [emb4]
  · rw [h, if_pos rfl]; simp [emb4]

/-- the trace of a product of three `F_4` elements in the basis `(ω, ω²)` -/
theorem trace3 (ω : F4) (hω : ω ^ 2 = ω + 1) (b c d : Fin 2 → ZMod 2) :
    tr (bitsVal ![ω, ω ^ 2] b * bitsVal ![ω, ω ^ 2] c * bitsVal ![ω, ω ^ 2] d) =
      b 1 * c 0 * d 0 + b 1 * c 0 * d 1 + b 1 * c 1 * d 0 + b 0 * c 0 * d 1 + b 0 * c 1 * d 0 +
        b 0 * c 1 * d 1 := by
  have h2 := two4
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω + 1) * hω + ω * h2
  have hexp : bitsVal ![ω, ω ^ 2] b * bitsVal ![ω, ω ^ 2] c * bitsVal ![ω, ω ^ 2] d =
      algebraMap (ZMod 2) F4 (b 0 * c 0 * d 0 + b 1 * c 1 * d 1) * 1 +
      algebraMap (ZMod 2) F4 (b 0 * c 0 * d 1 + b 0 * c 1 * d 0 + b 1 * c 0 * d 0) * ω +
      algebraMap (ZMod 2) F4 (b 0 * c 1 * d 1 + b 1 * c 0 * d 1 + b 1 * c 1 * d 0) * ω ^ 2 := by
    simp only [bitsVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, map_add, map_mul]
    set B0 := algebraMap (ZMod 2) F4 (b 0)
    set B1 := algebraMap (ZMod 2) F4 (b 1)
    set C0 := algebraMap (ZMod 2) F4 (c 0)
    set C1 := algebraMap (ZMod 2) F4 (c 1)
    set D0 := algebraMap (ZMod 2) F4 (d 0)
    set D1 := algebraMap (ZMod 2) F4 (d 1)
    linear_combination (B0 * C0 * D0 + (B0 * C0 * D1 + B0 * C1 * D0 + B1 * C0 * D0) * ω +
      (B0 * C1 * D1 + B1 * C0 * D1 + B1 * C1 * D0) * ω ^ 2 + B1 * C1 * D1 * (ω ^ 3 + 1)) * hω3
  have t1 : tr (1 : F4) = 0 := by
    apply (algebraMap (ZMod 2) F4).injective
    rw [trace_formula4, map_zero]; linear_combination h2
  have tω : tr ω = 1 := by
    apply (algebraMap (ZMod 2) F4).injective
    rw [trace_formula4, map_one]; linear_combination hω + ω * h2
  have tω2 : tr (ω ^ 2) = 1 := by
    apply (algebraMap (ZMod 2) F4).injective
    rw [trace_formula4, map_one]
    linear_combination hω + ω * h2 + ω * hω3
  rw [hexp, tr4_add, tr4_add, tr4_smul, tr4_smul, tr4_smul, t1, tω, tω2]
  ring

/-! ### Clifford equivalence with `TOF#` -/

abbrev Q5 := QBits (Fin 5)

def permM (B : Q5 → Q5) : QOp (Fin 5) := Matrix.of fun y x => if y = B x then 1 else 0

def Amap (x : Q5) : Q5 := ![x 1, x 3 + x 4, x 0, x 2, x 3]

def Ainv (y : Q5) : Q5 := ![y 2, y 0, y 3, y 4, y 1 + y 4]

theorem A_left : ∀ x, Ainv (Amap x) = x := by decide

theorem A_right : ∀ y, Amap (Ainv y) = y := by decide

theorem Amap_add (x y : Q5) : Amap (x + y) = Amap x + Amap y := by
  funext i; fin_cases i <;> simp [Amap] <;> ring

theorem Ainv_add (x y : Q5) : Ainv (x + y) = Ainv x + Ainv y := by
  funext i; fin_cases i <;> simp [Ainv] <;> ring

theorem XZ_apply (a b x y : Q5) :
    (pauliX a * pauliZ b) x y = if x = y + a then sgn (∑ i, b i * y i) else 0 := by
  rw [Matrix.mul_apply]
  simp only [pauliX, pauliZ, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · simp only [if_pos rfl]
    split_ifs <;> simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ y) h

section
variable (B Binv : Q5 → Q5) (h1 : ∀ x, Binv (B x) = x) (h2 : ∀ y, B (Binv y) = y)
include h1 h2

theorem left_perm (N : QOp (Fin 5)) (u y : Q5) : (permM B * N) u y = N (Binv u) y := by
  rw [Matrix.mul_apply]
  have e : ∀ x, (permM B u x * N x y) = if x = Binv u then N x y else 0 := by
    intro x
    simp only [permM, Matrix.of_apply]
    by_cases hx : x = Binv u
    · rw [if_pos (by rw [hx, h2]), if_pos hx, one_mul]
    · rw [if_neg (fun h => hx (by rw [h, h1])), if_neg hx, zero_mul]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem right_star_perm (N : QOp (Fin 5)) (u v : Q5) : (N * star (permM B)) u v = N u (Binv v) := by
  rw [Matrix.mul_apply]
  have e : ∀ y, N u y * star (permM B) y v = if y = Binv v then N u y else 0 := by
    intro y
    simp only [Matrix.star_apply, permM, Matrix.of_apply]
    by_cases hy : y = Binv v
    · rw [if_pos (by rw [hy, h2]), if_pos hy, star_one, mul_one]
    · rw [if_neg (fun h => hy (by rw [h, h1])), if_neg hy, star_zero, mul_zero]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem right_perm (N : QOp (Fin 5)) (u v : Q5) : (N * permM B) u v = N u (B v) := by
  rw [Matrix.mul_apply]
  have e : ∀ y, N u y * permM B y v = if y = B v then N u y else 0 := by
    intro y
    simp only [permM, Matrix.of_apply]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_clifford (hadd : ∀ x y, B (x + y) = B x + B y)
    (hb : ∀ b : Q5, ∃ b' : Q5, ∀ v, ∑ i, b' i * v i = ∑ i, b i * Binv v i) :
    IsClifford (permM B) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext u v
    rw [left_perm B Binv h1 h2, Matrix.star_apply]
    simp only [permM, Matrix.of_apply, h2, Matrix.one_apply]
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  · rintro P ⟨c, hc, a, b, rfl⟩
    obtain ⟨b', hb'⟩ := hb b
    refine ⟨c, hc, B a, b', ?_⟩
    have key : permM B * (pauliX a * pauliZ b) * star (permM B) = pauliX (B a) * pauliZ b' := by
      ext u v
      rw [right_star_perm B Binv h1 h2, left_perm B Binv h1 h2, XZ_apply, XZ_apply, hb' v]
      have : Binv u = Binv v + a ↔ u = v + B a := by
        constructor
        · intro h; rw [← h2 u, h, hadd, h2]
        · intro h; rw [h, ← h2 v, ← hadd, h1, h1]
      simp only [this]
    rw [Matrix.mul_smul, Matrix.smul_mul, key]

end

theorem cliffA : IsClifford (permM Amap) :=
  perm_clifford Amap Ainv A_left A_right Amap_add (fun b => ⟨![b 1, b 4, b 0, b 2, b 3 + b 4], fun v => by
    simp [Fin.sum_univ_five, Ainv]; ring⟩)

theorem cliffAinv : IsClifford (permM Ainv) :=
  perm_clifford Ainv Amap A_right A_left Ainv_add (fun b => ⟨![b 2, b 0, b 3, b 1 + b 4, b 1], fun v => by
    simp [Fin.sum_univ_five, Amap]; ring⟩)

theorem rootPhase_two_lift (b : ZMod 2) : rootPhase 4 (2 * liftBit 4 b) = sgn b := by
  rcases zmod2_cases b with rfl | rfl
  · simp [rootPhase, liftBit, sgn]
  · have hv : ((2 * liftBit 4 (1 : ZMod 2) : ZMod 4)).val = 2 := by decide
    rw [rootPhase, hv]
    have : (2 * ↑Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((4 : ℕ) : ℂ)) = ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
    simp only [sgn, show ZMod.val (1 : ZMod 2) = 1 from rfl, pow_one]

theorem equiv_tof (f : Q5 → ZMod 2) (hf : ∀ x, f x = x 0 * x 1 * x 3 + x 0 * x 1 * x 4 + x 0 * x 2 * x 3) :
    CliffordEquivalent (phaseGate 4 fun x => 2 * liftBit 4 (f x)) tofSharp := by
  refine ⟨permM Ainv, permM Amap, cliffAinv, cliffA, ?_⟩
  ext x x'
  rw [right_perm Amap Ainv A_left A_right, left_perm Ainv Amap A_right A_left]
  simp only [phaseGate, diagGate, tofSharp, signGate, Matrix.diagonal_apply, rootPhase_two_lift]
  have hinj : Amap x = Amap x' ↔ x = x' := ⟨fun h => by rw [← A_left x, h, A_left], fun h => by rw [h]⟩
  simp only [hinj]
  split_ifs with h
  · congr 1
    rw [hf]
    simp only [Amap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    ring
  · rfl



/-! ### The 8 affine points of `y² + y = x³` -/

def hp4 : Fin 8 → Fin 4 × Fin 4 := ![(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 2), (3, 3)]

def hermM4 (q : Fin 4 × Fin 4) : Prop := madd4 (mmul4 q.2 q.2) q.2 = mmul4 q.1 (mmul4 q.1 q.1)

instance (q : Fin 4 × Fin 4) : Decidable (hermM4 q) := by unfold hermM4; infer_instance

theorem hp4_herm : ∀ k, hermM4 (hp4 k) := by decide

theorem hp4_inj : Function.Injective hp4 := by decide

theorem hp4_surj : ∀ q : Fin 4 × Fin 4, hermM4 q → ∃ k, hp4 k = q := by decide

abbrev HPt4 := {p : F4 × F4 // IsHermitian4 p}

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem herm_iff (x y : Fin 4) : IsHermitian4 (emb4 ω x, emb4 ω y) ↔ hermM4 (x, y) := by
  unfold IsHermitian4 hermM4
  simp only
  have e1 : emb4 ω y ^ 2 + emb4 ω y = emb4 ω (madd4 (mmul4 y y) y) := by
    rw [emb_add, emb_mul ω hω]; ring
  have e2 : emb4 ω x ^ 3 = emb4 ω (mmul4 x (mmul4 x x)) := by
    rw [emb_mul ω hω, emb_mul ω hω]; ring
  rw [e1, e2]
  exact (emb_inj ω hω).eq_iff

def kF4 (k : Fin 8) : HPt4 :=
  ⟨(emb4 ω (hp4 k).1, emb4 ω (hp4 k).2), (herm_iff ω hω _ _).mpr (hp4_herm k)⟩

theorem kF4_bij : Function.Bijective (kF4 ω hω) := by
  constructor
  · intro k k' h
    apply hp4_inj
    have h1 := congrArg (fun p : HPt4 => p.1.1) h
    have h2 := congrArg (fun p : HPt4 => p.1.2) h
    simp only [kF4] at h1 h2
    exact Prod.ext (emb_inj ω hω h1) (emb_inj ω hω h2)
  · rintro ⟨⟨u, v⟩, huv⟩
    obtain ⟨x, rfl⟩ := (emb_bij ω hω).2 u
    obtain ⟨y, rfl⟩ := (emb_bij ω hω).2 v
    obtain ⟨k, hk⟩ := hp4_surj (x, y) ((herm_iff ω hω x y).mp huv)
    exact ⟨k, Subtype.ext (by simp [kF4, hk])⟩

end

/-- the rows `y, x², x, 1` on the model points -/
def GM (a : Fin 4) (k : Fin 8) : Fin 4 :=
  ![(hp4 k).2, mmul4 (hp4 k).1 (hp4 k).1, (hp4 k).1, 1] a

theorem mat422_kF (ω : F4) (hω : ω ^ 2 = ω + 1) (a : Fin 4) (k : Fin 8) :
    mat422 a (kF4 ω hω k) = emb4 ω (GM a k) := by
  fin_cases a
  · simp [mat422, GM, kF4]
  · simp [mat422, GM, kF4, emb_mul ω hω, pow_two]
  · simp [mat422, GM, kF4]
  · simp [mat422, GM, emb4]

def msum8 (f : Fin 8 → Fin 4) : Fin 4 := (List.finRange 8).foldr (fun i acc => madd4 (f i) acc) 0

theorem emb_foldr (ω : F4) (f : Fin 8 → Fin 4) (l : List (Fin 8)) :
    emb4 ω (l.foldr (fun i acc => madd4 (f i) acc) 0) = (l.map fun i => emb4 ω (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, emb_add, ih]

theorem emb_msum8 (ω : F4) (f : Fin 8 → Fin 4) : emb4 ω (msum8 f) = ∑ i, emb4 ω (f i) := by
  rw [msum8, emb_foldr, Fin.sum_univ_def]

/-! ### Full rank -/

def Dm : Fin 4 → Fin 8 → Fin 4 :=
  ![![1, 1, 0, 0, 0, 0, 0, 0], ![2, 1, 2, 0, 1, 0, 0, 0], ![1, 3, 3, 0, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 0]]

theorem dual_model : ∀ a b : Fin 4,
    msum8 (fun k => mmul4 (GM b k) (Dm a k)) = if b = a then 1 else 0 := by
  decide

open Classical in
theorem xgen (ω : F4) (hω : ω ^ 2 = ω + 1) : IsXGenerator (mat422 (F := F4)) 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hpt : ∀ k : Fin 8, ∑ b, g b * emb4 ω (GM b k) = 0 := by
    intro k
    have := congrFun hg (kF4 ω hω k)
    simpa [Finset.sum_apply, mat422_kF ω hω] using this
  have : ∑ k : Fin 8, (∑ b, g b * emb4 ω (GM b k)) * emb4 ω (Dm a k) = 0 := by simp [hpt]
  rw [← this]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ k : Fin 8, g b * emb4 ω (GM b k) * emb4 ω (Dm a k) =
      g b * emb4 ω (if b = a then 1 else 0) := by
    intro b
    rw [← dual_model a b, emb_msum8, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [emb_mul ω hω]; ring
  simp only [e]
  have e2 : ∀ b : Fin 4, g b * emb4 ω (if b = a then 1 else 0) = if b = a then g b else 0 := by
    intro b; split_ifs <;> simp [emb4]
  simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### Z-distance -/

theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

open Classical in
theorem low (v : HPt4 → F4) (hS : IsOrthTo v (stabSpace (mat422 (F := F4)) 3))
    (hL : ¬ IsOrthTo v (rowSpace (mat422 (F := F4)))) : 2 ≤ hammingNorm v := by
  have h1 : ∑ p, v p = 0 := by
    have := hS (mat422 3) (Submodule.subset_span ⟨3, by decide, rfl⟩)
    simpa [dotProduct, mat422] using this
  by_contra hlt
  push Not at hlt
  have hv0 : v = 0 := by
    by_cases hz : ∀ p, v p = 0
    · funext p; exact hz p
    · push Not at hz
      obtain ⟨p, hp⟩ := hz
      exfalso
      have hothers : ∀ q, q ≠ p → v q = 0 := by
        intro q hq
        by_contra hvq
        have hsub : ({p, q} : Finset HPt4) ⊆ Finset.univ.filter (fun x => v x ≠ 0) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simpa
        have := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hq)] at this
        have : hammingNorm v = (Finset.univ.filter (fun x => v x ≠ 0)).card := rfl
        omega
      rw [Fintype.sum_eq_single p hothers] at h1
      exact hp h1
  apply hL
  rw [hv0]; intro w _; simp

open Classical in
theorem zdist (ω : F4) (hω : ω ^ 2 = ω + 1) : zDistance (mat422 (F := F4)) 3 = 2 := by
  unfold zDistance zDistanceOf
  let p0 := kF4 ω hω 0
  let p1 := kF4 ω hω 1
  have hne : p0 ≠ p1 := fun h => by
    have := (kF4_bij ω hω).1 h
    exact absurd this (by decide)
  let v0 : HPt4 → F4 := fun p => if p = p0 ∨ p = p1 then 1 else 0
  have hdot : ∀ a : Fin 4, v0 ⬝ᵥ mat422 a = mat422 a p0 + mat422 a p1 := by
    intro a
    unfold dotProduct
    rw [Fintype.sum_eq_add p0 p1 hne]
    · simp [v0, hne, Ne.symm hne]
    · intro p hp
      have hn : ¬ (p = p0 ∨ p = p1) := fun h => h.elim hp.1 hp.2
      simp only [v0, if_neg hn, zero_mul]
  apply le_antisymm
  · refine iInf_le_of_le v0 (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · unfold stabSpace; rw [orth_span]; rintro _ ⟨a, ha, rfl⟩
      have ha3 : a = 3 := by
        apply Fin.ext; have := a.isLt; omega
      subst ha3
      rw [hdot]; simp [mat422]; exact CharTwo.add_self_eq_zero 1
    · intro h
      have := h (mat422 0) (Submodule.subset_span ⟨0, rfl⟩)
      rw [hdot, mat422_kF ω hω, mat422_kF ω hω] at this
      simp [GM, hp4, emb4] at this
    · have hsub : (Finset.univ.filter fun p => v0 p ≠ 0) ⊆ {p0, p1} := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, v0] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hc
        exact hp (if_neg hc)
      have : hammingNorm v0 ≤ 2 := by
        unfold hammingNorm
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      exact_mod_cast this
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast low w a b


/-! ### The transversal `CS` exponent -/

def zM (b0 b1 : ZMod 2) : Fin 4 := madd4 (if b0 = 1 then 2 else 0) (if b1 = 1 then 3 else 0)

theorem bitsVal_emb (ω : F4) (hω : ω ^ 2 = ω + 1) (b : Fin 2 → ZMod 2) :
    bitsVal ![ω, ω ^ 2] b = emb4 ω (zM (b 0) (b 1)) := by
  have h2 := two4
  simp only [bitsVal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rcases zmod2_cases (b 0) with h0 | h0 <;> rcases zmod2_cases (b 1) with h1 | h1 <;>
    simp [h0, h1, zM, madd4, emb4]
  · exact hω
  · linear_combination hω + ω * h2

def cwM (w : Fin 4 × Fin 2 → ZMod 2) (k : Fin 8) : Fin 4 :=
  madd4 (madd4 (madd4 (mmul4 (zM (w (0, 0)) (w (0, 1))) (GM 0 k))
    (mmul4 (zM (w (1, 0)) (w (1, 1))) (GM 1 k))) (mmul4 (zM (w (2, 0)) (w (2, 1))) (GM 2 k)))
    (mmul4 (zM (w (3, 0)) (w (3, 1))) (GM 3 k))

theorem codeword_kF (ω : F4) (hω : ω ^ 2 = ω + 1) (w : Fin 4 × Fin 2 → ZMod 2) (k : Fin 8) :
    codeword (mat422 (F := F4)) (fun a => bitsVal ![ω, ω ^ 2] fun j => w (a, j)) (kF4 ω hω k) =
      emb4 ω (cwM w k) := by
  unfold codeword
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four, mat422_kF ω hω,
    bitsVal_emb ω hω]
  simp only [cwM, emb_add, emb_mul ω hω]

theorem h_sd (ω : F4) (hω : ω ^ 2 = ω + 1) (m : Fin 4) :
    liftBit 4 (sdCoords ![ω, ω ^ 2] (emb4 ω m) 0) * liftBit 4 (sdCoords ![ω, ω ^ 2] (emb4 ω m) 1) =
      if m = 1 then 1 else 0 := by
  have e0 : emb4 ω m * ω = emb4 ω (mmul4 m 2) := by rw [emb_mul ω hω]; rfl
  have e1 : emb4 ω m * ω ^ 2 = emb4 ω (mmul4 m 3) := by rw [emb_mul ω hω, hω]; rfl
  simp only [sdCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [e0, e1, tr_emb ω hω, tr_emb ω hω]
  clear e0 e1
  revert m; unfold liftBit; decide

open Classical in
theorem cs_eq (ω : F4) (hω : ω ^ 2 = ω + 1) (w : Fin 4 × Fin 2 → ZMod 2) :
    csExponent ω (mat422 (F := F4)) w = ∑ k : Fin 8, (if cwM w k = 1 then (1 : ZMod 4) else 0) := by
  unfold csExponent binExponent
  rw [← (kF4_bij ω hω).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only []
  rw [codeword_kF ω hω, h_sd ω hω]

def cubicW (w : Fin 4 × Fin 2 → ZMod 2) : ZMod 2 :=
  w (0, 1) * w (1, 0) * w (2, 0) + w (0, 1) * w (1, 0) * w (2, 1) + w (0, 1) * w (1, 1) * w (2, 0) +
    w (0, 0) * w (1, 0) * w (2, 1) + w (0, 0) * w (1, 1) * w (2, 0) + w (0, 0) * w (1, 1) * w (2, 1)

def aC (j : Fin 4 × Fin 2) : ZMod 4 := ![![3, 3], ![2, 2], ![2, 2], ![0, 0]] j.1 j.2

def bC (j l : Fin 4 × Fin 2) : ZMod 4 :=
  if (j, l) ∈ ({((0, 0), (0, 1)), ((0, 0), (3, 1)), ((0, 1), (3, 0)), ((1, 0), (1, 1)), ((2, 0), (2, 1))} :
    Finset ((Fin 4 × Fin 2) × (Fin 4 × Fin 2))) then 1 else 0

set_option maxRecDepth 100000 in
theorem brute : ∀ w : Fin 4 × Fin 2 → ZMod 2,
    (∑ k : Fin 8, (if cwM w k = 1 then (1 : ZMod 4) else 0)) -
        (liftBit 4 (w (0, 0)) * liftBit 4 (w (0, 1)) + 2 * liftBit 4 (cubicW w)) =
      0 + ((4 / 4 : ℕ) : ZMod 4) * ∑ j, aC j * liftBit 4 (w j) +
        ((4 / 2 : ℕ) : ZMod 4) * ∑ j, ∑ l, bC j l * liftBit 4 (w j) * liftBit 4 (w l) := by
  unfold liftBit; decide +kernel

theorem ext_e (x : Fin 5 → ZMod 2) (t : Fin 5) :
    extendBits ![((0 : Fin 4), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] x
      (![((0 : Fin 4), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] t) = x t := by
  have hinj : Function.Injective ![((0 : Fin 4), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] := by
    decide
  unfold extendBits
  rw [dif_pos ⟨t, rfl⟩]
  congr 1
  exact hinj (Classical.choose_spec
    (⟨t, rfl⟩ : ∃ s, ![((0 : Fin 4), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] s =
      ![((0 : Fin 4), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] t))

theorem ext_00 (x : Fin 5 → ZMod 2) :
    extendBits ![((0 : Fin 4), (1 : Fin 2)), (1, 0), (1, 1), (2, 0), (2, 1)] x (0, 0) = 0 := by
  unfold extendBits
  rw [dif_neg]
  decide

end A19C422

open A19C422 in
open Classical in
theorem solution (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    let z : (Fin 4 × Fin 2 → ZMod 2) → Fin 3 → BinField 2 := fun w t =>
      bitsVal ![ω, ω ^ 2] fun j => w (⟨t.val, by omega⟩, j)
    let L : (Fin 4 × Fin 2 → ZMod 2) → ZMod 4 := fun w =>
      liftBit 4 (w (0, 0)) * liftBit 4 (w (0, 1)) + 2 * liftBit 4 (tr (z w 0 * z w 1 * z w 2))
    IsXGenerator (mat422 (F := BinField 2)) 3 ∧ zDistance (mat422 (F := BinField 2)) 3 = 2 ∧
      ImplementsUpToClifford 4 (csExponent ω (mat422 (F := BinField 2))) L ∧
      CliffordEquivalent
        (phaseGate 4 fun x : Fin 5 → ZMod 2 =>
          L (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x))
        tofSharp := by
  intro z L
  have htr : ∀ w, tr (z w 0 * z w 1 * z w 2) = cubicW w := by
    intro w
    simp only [z]
    rw [trace3 ω hω]
    rfl
  refine ⟨xgen ω hω, zdist ω hω, ?_, ?_⟩
  · refine ⟨0, aC, bC, fun w => ?_⟩
    show csExponent ω mat422 w -
      (liftBit 4 (w (0, 0)) * liftBit 4 (w (0, 1)) + 2 * liftBit 4 (tr (z w 0 * z w 1 * z w 2))) = _
    rw [htr, cs_eq ω hω w]
    exact brute w
  · have key : (fun x : Fin 5 → ZMod 2 => L (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x)) =
        fun x => 2 * liftBit 4 (x 0 * x 1 * x 3 + x 0 * x 1 * x 4 + x 0 * x 2 * x 3) := by
      funext x
      show liftBit 4 (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x (0, 0)) *
          liftBit 4 (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x (0, 1)) +
          2 * liftBit 4 (tr (z (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x) 0 *
            z (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x) 1 *
            z (extendBits ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1)] x) 2)) = _
      rw [htr, ext_00]
      have e0 := ext_e x 0
      have e1 := ext_e x 1
      have e2 := ext_e x 2
      have e3 := ext_e x 3
      have e4 := ext_e x 4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3 e4
      simp only [cubicW, ext_00, e0, e1, e2, e3, e4]
      have : liftBit 4 (0 : ZMod 2) = 0 := by unfold liftBit; decide
      rw [this, zero_mul, zero_add]
      congr 2
      ring
    rw [key]
    exact equiv_tof _ (fun x => rfl)
