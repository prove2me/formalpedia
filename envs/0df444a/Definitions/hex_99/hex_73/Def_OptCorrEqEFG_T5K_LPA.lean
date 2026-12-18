-- Prove2me | Definitions.hex_99.hex_73.Def_OptCorrEqEFG_T5K_LPA
-- name    : OptCorrEqEFG_T5K_LPA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:24:35.341149+00:00
-- url     : https://prove2.me/theorems/99738f0a-cbd7-5276-90d0-aac09d8608aa
-- title:
--   Theorem 5 proof library: integer LP bounds
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains bounds on combinations of linearly independent integer vectors (Gram matrix and adjugate), size facts from the encoding of a basic FIXP instance, and a Carathéodory-type support reduction with bounded coefficients.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_c2.hex_c1.Def_OptCorrEqEFG_T5K_HIF
import Mathlib
import Theorems.hex_10.hex_5d.Thm_FiniteLP_conic_caratheodory
section PK_Sol5_LPH_Gram
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.LPH
open Matrix
theorem gram_bound {S : Type} [Fintype S] [DecidableEq S] {n : ℕ} (M : S → Fin n → ℤ) (c : ℝ)
    (hc1 : 1 ≤ c) (hc : ∀ s j, |(M s j : ℝ)| ≤ c)
    (hli : LinearIndependent ℝ (fun s j => (M s j : ℝ)))
    (μ : S → ℝ) (V : ℝ) (hV0 : 0 ≤ V) (hV : ∀ j, |∑ s, μ s * M s j| ≤ V) (s : S) :
    |μ s| ≤ (Fintype.card S : ℝ) * ((Fintype.card S).factorial * (n * c ^ 2 + 1) ^ (Fintype.card S)) *
      (n * c * V) := by
  classical
  set v : Fin n → ℝ := fun j => ∑ s, μ s * M s j with hvdef
  set Gz : Matrix S S ℤ := fun s t => ∑ j, M s j * M t j with hGz
  set G : Matrix S S ℝ := fun s t => ∑ j, (M s j : ℝ) * M t j with hG
  have hGmap : G = (Int.castRingHom ℝ).mapMatrix Gz := by
    ext s t
    show _ = ((∑ j, M s j * M t j : ℤ) : ℝ)
    push_cast; rfl
  set w : S → ℝ := fun s => ∑ j, (M s j : ℝ) * v j with hw
  have hGμ : G *ᵥ μ = w := by
    ext s
    simp only [mulVec, dotProduct, hG, hw, hvdef, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hq : z ⬝ᵥ (G *ᵥ z) = ∑ j, (∑ s, z s * M s j) ^ 2 := by
      calc z ⬝ᵥ (G *ᵥ z) = ∑ s, ∑ t, ∑ j, z s * ((M s j : ℝ) * M t j) * z t := by
            simp only [dotProduct, mulVec, hG, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
              Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ s, ∑ j, ∑ t, z s * ((M s j : ℝ) * M t j) * z t :=
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ j, ∑ s, ∑ t, z s * ((M s j : ℝ) * M t j) * z t := Finset.sum_comm
        _ = ∑ j, (∑ s, z s * M s j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sq, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    rw [hz, dotProduct_zero] at hq
    have hall : ∀ j, ∑ s, z s * M s j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (∑ s, z s * (M s j : ℝ)))).mp
        hq.symm j (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hcomb : ∑ s, z s • (fun j => (M s j : ℝ)) = 0 := by
      ext j; simp [Finset.sum_apply, hall j]
    have := Fintype.linearIndependent_iff.mp hli z hcomb
    exact hz0 (funext this)
  have hdet1 : 1 ≤ |G.det| := by
    have hz : G.det = ((Gz.det : ℤ) : ℝ) := by
      rw [hGmap, ← RingHom.map_det]; rfl
    rw [hz] at hdet ⊢
    have hne : Gz.det ≠ 0 := by exact_mod_cast hdet
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hadj : G.det * μ s = ∑ t, G.adjugate s t * w t := by
    have h1 : G.adjugate *ᵥ (G *ᵥ μ) = G.det • μ := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h1 s
    rw [hGμ] at h2
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  set k := Fintype.card S
  set x : ℝ := n * c ^ 2 + 1 with hx
  have hx1 : 1 ≤ x := by
    have : 0 ≤ (n : ℝ) * c ^ 2 := by positivity
    linarith
  have hGe : ∀ s t, |G s t| ≤ n * c ^ 2 := by
    intro s t
    calc |G s t| ≤ ∑ j : Fin n, |(M s j : ℝ) * M t j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, c ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, sq]
          exact mul_le_mul (hc s j) (hc t j) (abs_nonneg _) (by linarith)
      _ = n * c ^ 2 := by simp
  have hadjb : ∀ t, |G.adjugate s t| ≤ k.factorial * x ^ k := by
    intro t
    rw [Matrix.adjugate_apply]
    have := Matrix.det_le (abv := AbsoluteValue.abs) (x := x)
      (A := G.updateRow t (Pi.single s 1)) (by
        intro i j
        simp only [AbsoluteValue.abs_apply]
        by_cases hi : i = t
        · subst hi
          rw [Matrix.updateRow_self]
          by_cases hj : j = s
          · subst hj; simp; linarith
          · simp [hj]; linarith
        · rw [Matrix.updateRow_ne hi]
          linarith [hGe i j])
    simpa [nsmul_eq_mul] using this
  have hwb : ∀ t, |w t| ≤ n * c * V := by
    intro t
    calc |w t| ≤ ∑ j : Fin n, |(M t j : ℝ) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, c * V := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hc t j) (hV j) (abs_nonneg _) (by linarith)
      _ = n * c * V := by simp; ring
  have hsum : |∑ t, G.adjugate s t * w t| ≤ k * (k.factorial * x ^ k) * (n * c * V) := by
    calc |∑ t, G.adjugate s t * w t| ≤ ∑ t, |G.adjugate s t * w t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : S, (k.factorial * x ^ k) * (n * c * V) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hadjb t) (hwb t) (abs_nonneg _) (by positivity)
      _ = k * (k.factorial * x ^ k) * (n * c * V) := by simp [k]; ring
  have hμ : |μ s| ≤ |G.det| * |μ s| := by
    have := abs_nonneg (μ s); nlinarith
  calc |μ s| ≤ |G.det| * |μ s| := hμ
    _ = |∑ t, G.adjugate s t * w t| := by rw [← abs_mul, hadj]
    _ ≤ _ := hsum
end OptCorrEqEFG.T5H.LPH

end PK_Sol5_LPH_Gram

section PK_Sol5_LPH_Size
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.LPH
open FixpReciprocal OnlineCRS.Combine
theorem lt_two_pow_encodePosNum (p : PosNum) :
    (p : ℕ) < 2 ^ (Computability.encodePosNum p).length := by
  induction p with
  | one => simp [Computability.encodePosNum]
  | bit0 p ih =>
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit0, pow_succ]
    omega
  | bit1 p ih =>
    simp only [Computability.encodePosNum, List.length_cons, PosNum.cast_bit1, pow_succ]
    omega
theorem lt_two_pow_encNat (k : ℕ) : k < 2 ^ (encNat k).length := by
  simp only [encNat, List.length_map, Computability.encodeNat]
  have h := Num.to_of_nat k
  revert h
  generalize (k : Num) = a
  intro h
  cases a with
  | zero =>
    subst h; exact Nat.one_pos
  | pos p =>
    simp only [Num.cast_pos] at h
    subst h
    exact lt_two_pow_encodePosNum p
theorem infix_flatMap {α : Type} (e : α → List Sym) {l : List α} {x : α} (hx : x ∈ l) :
    e x <:+: l.flatMap e := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact List.infix_append [] _ _
    · exact (ih h).trans (List.suffix_append _ _).isInfix
theorem length_le_flatMap {α : Type} (e : α → List Sym) (he : ∀ a, 1 ≤ (e a).length)
    (l : List α) : l.length ≤ (l.flatMap e).length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := he y; omega
theorem length_frame (w : List Sym) : (frame w).length = 2 * w.length + 1 := by
  induction w with
  | nil => simp [frame]
  | cons a w ih =>
    simp only [frame, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    simp at ih ⊢; omega
theorem num_lt_of_fRat (q : ℚ) : q.num.natAbs < 2 ^ (fRat q).length := by
  have h1 := lt_two_pow_encNat q.num.natAbs
  have h2 : (encNat q.num.natAbs).length ≤ (fRat q).length := by
    simp only [fRat, length_frame, encRat, encInt, List.length_append, List.length_cons]
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
theorem den_lt_of_fRat (q : ℚ) : q.den < 2 ^ (fRat q).length := by
  have h1 := lt_two_pow_encNat q.den
  have h2 : (encNat q.den).length ≤ (fRat q).length := by
    simp only [fRat, length_frame, encRat, encInt, List.length_append, List.length_cons]
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
theorem small_of (d : BasicData) (q : ℚ) (hq : q = 0 ∨ fRat q <:+: encBasicData d) :
    q.num.natAbs < 2 ^ Lsz d ∧ q.den < 2 ^ Lsz d := by
  rcases hq with rfl | h
  · refine ⟨by simp, ?_⟩
    simp only [Rat.den_zero]
    exact Nat.one_lt_two_pow (by simp [Lsz])
  · have hl := h.length_le
    have hL : (fRat q).length ≤ Lsz d := by simp only [Lsz]; omega
    exact ⟨lt_of_lt_of_le (num_lt_of_fRat q) (Nat.pow_le_pow_right (by norm_num) hL),
      lt_of_lt_of_le (den_lt_of_fRat q) (Nat.pow_le_pow_right (by norm_num) hL)⟩
theorem row_infix (d : BasicData) {row : List ℚ × ℚ} (h : row ∈ d.rows) :
    encRow row <:+: encBasicData d := by
  have h1 : encRow row <:+: fList encRow d.rows :=
    (infix_flatMap encRow h).trans (List.suffix_append _ _).isInfix
  have h2 : fList encRow d.rows <:+: encBasicData d := by
    unfold encBasicData
    exact ⟨fNat d.circ.n, fList encAlgOp d.circ.ops ++ fList fNat d.circ.out, by
      simp [List.append_assoc]⟩
  exact h1.trans h2
theorem aE_small (d : BasicData) (r j : ℕ) :
    (aE d r j).num.natAbs < 2 ^ Lsz d ∧ (aE d r j).den < 2 ^ Lsz d := by
  apply small_of
  unfold aE
  by_cases hr : r < d.rows.length
  · have hmem : d.rows[r] ∈ d.rows := List.getElem_mem hr
    rw [List.getD_eq_getElem _ _ hr]
    by_cases hj : j < d.rows[r].1.length
    · right
      rw [List.getD_eq_getElem _ _ hj]
      refine (infix_flatMap fRat (List.getElem_mem hj)).trans ?_
      refine ((List.suffix_append (fNat d.rows[r].1.length)
        (d.rows[r].1.flatMap fRat)).isInfix).trans ?_
      exact (List.prefix_append (fList fRat d.rows[r].1) (fRat d.rows[r].2)).isInfix.trans
        (row_infix d hmem)
    · left; exact List.getD_eq_default _ _ (by omega)
  · left
    have hn : d.rows[r]? = none := List.getElem?_eq_none (by omega)
    simp [hn]
theorem bE_small (d : BasicData) (r : ℕ) :
    (bE d r).num.natAbs < 2 ^ Lsz d ∧ (bE d r).den < 2 ^ Lsz d := by
  apply small_of
  unfold bE
  by_cases hr : r < d.rows.length
  · have hmem : d.rows[r] ∈ d.rows := List.getElem_mem hr
    rw [List.getD_eq_getElem _ _ hr]
    right
    exact (List.suffix_append _ _).isInfix.trans (row_infix d hmem)
  · left
    have hn : d.rows[r]? = none := List.getElem?_eq_none (by omega)
    simp [hn]
theorem mR_le (d : BasicData) : mR d ≤ Lsz d := by
  have h1 : d.rows.length ≤ (d.rows.flatMap encRow).length :=
    length_le_flatMap encRow (fun a => by
      simp only [encRow, fList, fNat, List.length_append, length_frame]; omega) _
  have h2 : (d.rows.flatMap encRow).length ≤ (encBasicData d).length := by
    unfold encBasicData fList; simp only [List.length_append]; omega
  simp only [mR, Lsz]; omega
theorem n_le (d : BasicData) (hw : d.circ.out.length = d.circ.n) : d.circ.n ≤ Lsz d := by
  have h1 : d.circ.out.length ≤ (d.circ.out.flatMap fNat).length :=
    length_le_flatMap fNat (fun a => by simp only [fNat, length_frame]; omega) _
  have h2 : (d.circ.out.flatMap fNat).length ≤ (encBasicData d).length := by
    unfold encBasicData fList; simp only [List.length_append]; omega
  simp only [Lsz]; omega
theorem one_le_Lsz (d : BasicData) : 1 ≤ Lsz d := by simp [Lsz]
theorem abs_le_natAbs (q : ℚ) : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  rw [Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs]
  rw [abs_of_pos (by positivity : (0 : ℝ) < q.den)]
  exact div_le_self (abs_nonneg _) hd
end OptCorrEqEFG.T5H.LPH

end PK_Sol5_LPH_Size

section PK_Sol5_LPH_Rep
set_option autoImplicit false
namespace OptCorrEqEFG.T5H.LPH
open FixpReciprocal
def rowDen (d : BasicData) (r : ℕ) : ℕ := ∏ j : Fin d.circ.n, (aE d r j).den
theorem rowDen_pos (d : BasicData) (r : ℕ) : 0 < rowDen d r :=
  Finset.prod_pos (fun j _ => (aE d r j).pos)
theorem rowDen_le (d : BasicData) (hn : d.circ.n ≤ Lsz d) (r : ℕ) :
    (rowDen d r : ℝ) ≤ 2 ^ (Lsz d ^ 2) := by
  have h1 : rowDen d r ≤ (2 ^ Lsz d) ^ d.circ.n := by
    have := Finset.prod_le_pow_card (Finset.univ : Finset (Fin d.circ.n))
      (fun j => (aE d r j).den) (2 ^ Lsz d) (fun j _ => (aE_small d r j).2.le)
    simpa [rowDen] using this
  have h2 : (2 ^ Lsz d) ^ d.circ.n ≤ 2 ^ (Lsz d ^ 2) := by
    rw [← pow_mul, sq]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hn)
  exact_mod_cast h1.trans h2
def Mz (d : BasicData) (r j : ℕ) : ℤ :=
  (aE d r j).num * ((rowDen d r / (aE d r j).den : ℕ) : ℤ)
theorem Mz_cast (d : BasicData) (r : ℕ) (j : Fin d.circ.n) :
    (Mz d r j : ℝ) = (rowDen d r : ℝ) * (aE d r j : ℝ) := by
  have hdvd : (aE d r j).den ∣ rowDen d r :=
    Finset.dvd_prod_of_mem (fun j : Fin d.circ.n => (aE d r j).den) (Finset.mem_univ j)
  have hden : ((aE d r j).den : ℝ) ≠ 0 := by exact_mod_cast (aE d r j).den_nz
  simp only [Mz, Int.cast_mul, Int.cast_natCast]
  rw [Nat.cast_div hdvd hden, Rat.cast_def]
  field_simp
theorem Mz_bound (d : BasicData) (hn : d.circ.n ≤ Lsz d) (r : ℕ) (j : Fin d.circ.n) :
    |(Mz d r j : ℝ)| ≤ 2 ^ (2 * Lsz d ^ 2) := by
  rw [Mz_cast, abs_mul, abs_of_pos (by exact_mod_cast rowDen_pos d r)]
  have h1 := rowDen_le d hn r
  have h2 : |(aE d r j : ℝ)| ≤ 2 ^ Lsz d := by
    refine (abs_le_natAbs _).trans ?_
    exact_mod_cast (aE_small d r j).1.le
  have h3 : (2 : ℝ) ^ Lsz d ≤ 2 ^ (Lsz d ^ 2) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (by norm_num) _)
  calc (rowDen d r : ℝ) * |(aE d r j : ℝ)| ≤ 2 ^ (Lsz d ^ 2) * 2 ^ (Lsz d ^ 2) :=
        mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (by positivity)
    _ = 2 ^ (2 * Lsz d ^ 2) := by rw [← pow_add]; ring_nf
theorem num_bound (Q : ℝ) (L n k : ℕ) (hQ : Q = 2 ^ (L ^ 2)) (hk : k ≤ n) (hn : n ≤ L)
    (hL1 : 1 ≤ L) (V : ℝ) (hV0 : 0 ≤ V) :
    (k : ℝ) * ((k.factorial : ℝ) * ((n : ℝ) * (Q ^ 2) ^ 2 + 1) ^ k) * ((n : ℝ) * Q ^ 2 * V) ≤
      Q ^ (6 * L + 5) * V := by
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact one_le_pow₀ (by norm_num)
  have hQ0 : 0 ≤ Q := by linarith
  have hLQ : (L : ℝ) ≤ Q := by
    rw [hQ]
    have : L < 2 ^ (L ^ 2) :=
      lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num)
        (Nat.le_self_pow (by norm_num) _))
    exact_mod_cast this.le
  have hkQ : (k : ℝ) ≤ Q := le_trans (by exact_mod_cast hk.trans hn) hLQ
  have hnQ : (n : ℝ) ≤ Q := le_trans (by exact_mod_cast hn) hLQ
  have hfactQ : (k.factorial : ℝ) ≤ Q := by
    have h1 : k.factorial ≤ L ^ L :=
      (Nat.factorial_le_pow _).trans
        ((Nat.pow_le_pow_left (hk.trans hn) _).trans
          (Nat.pow_le_pow_right (by omega) (hk.trans hn)))
    have h2 : L ^ L ≤ 2 ^ (L ^ 2) := by
      calc L ^ L ≤ (2 ^ L) ^ L := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ (L ^ 2) := by rw [← pow_mul, sq]
    rw [hQ]; exact_mod_cast h1.trans h2
  have hQ2 : (2 : ℝ) ≤ Q := by
    rw [hQ]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (L ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow _ _ hL1)
  have hbase : (n : ℝ) * (Q ^ 2) ^ 2 + 1 ≤ Q ^ 6 := by
    have h1 : (n : ℝ) * (Q ^ 2) ^ 2 ≤ Q * (Q ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hnQ (by positivity)
    have h5 : 1 ≤ Q ^ 5 := one_le_pow₀ hQ1
    have h6 : Q ^ 6 = Q * Q ^ 5 := by ring
    have h7 : Q * (Q ^ 2) ^ 2 = Q ^ 5 := by ring
    nlinarith
  have hpowc : ((n : ℝ) * (Q ^ 2) ^ 2 + 1) ^ k ≤ Q ^ (6 * L) := by
    calc ((n : ℝ) * (Q ^ 2) ^ 2 + 1) ^ k ≤ (Q ^ 6) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ (Q ^ 6) ^ L := pow_le_pow_right₀ (one_le_pow₀ hQ1) (hk.trans hn)
      _ = Q ^ (6 * L) := by rw [← pow_mul]
  have hB : (k.factorial : ℝ) * ((n : ℝ) * (Q ^ 2) ^ 2 + 1) ^ k ≤ Q * Q ^ (6 * L) :=
    mul_le_mul hfactQ hpowc (by positivity) hQ0
  have hC : (n : ℝ) * Q ^ 2 * V ≤ Q * Q ^ 2 * V :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnQ (by positivity)) hV0
  calc (k : ℝ) * ((k.factorial : ℝ) * ((n : ℝ) * (Q ^ 2) ^ 2 + 1) ^ k) * ((n : ℝ) * Q ^ 2 * V)
      ≤ Q * (Q * Q ^ (6 * L)) * (Q * Q ^ 2 * V) :=
        mul_le_mul (mul_le_mul hkQ hB (by positivity) hQ0) hC (by positivity) (by positivity)
    _ = Q ^ (6 * L + 5) * V := by ring
theorem rep_core (d : BasicData) (L : ℕ) (hL1 : 1 ≤ L) (hnL : d.circ.n ≤ L)
    (hrd : ∀ r, (rowDen d r : ℝ) ≤ 2 ^ (L ^ 2))
    (hmz : ∀ r (j : Fin d.circ.n), |(Mz d r j : ℝ)| ≤ 2 ^ (2 * L ^ 2)) (T : Finset ℕ)
    (g : Fin d.circ.n → ℝ) (lam0 : ℕ → ℝ) (h0 : ∀ r ∈ T, 0 ≤ lam0 r)
    (hg : ∀ j : Fin d.circ.n, ∑ r ∈ T, lam0 r * (aE d r j : ℝ) = g j)
    (V : ℝ) (hV0 : 0 ≤ V) (hV : ∀ j, |g j| ≤ V) :
    ∃ lam : ℕ → ℝ, (∀ r, 0 ≤ lam r) ∧ (∀ r ∉ T, lam r = 0) ∧
      (∀ j : Fin d.circ.n, ∑ r ∈ T, lam r * (aE d r j : ℝ) = g j) ∧
      ∀ r, lam r ≤ 2 ^ (12 * L ^ 3) * V := by
  classical
  let v : ↥T → EuclideanSpace ℝ (Fin d.circ.n) :=
    fun k => WithLp.toLp 2 (fun j => (aE d k.1 j : ℝ))
  obtain ⟨dd, s, hd0, hds, hli, hsum⟩ :=
    FiniteLP.conic_caratheodory v (fun k => lam0 k.1) (fun k => h0 k.1 k.2)
  have hcoord : ∀ j : Fin d.circ.n, ∑ k ∈ s, dd k * (aE d k.1 j : ℝ) = g j := by
    intro j
    have := congrArg (fun z : EuclideanSpace ℝ (Fin d.circ.n) => z j) hsum
    simp only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    have h2 := Finset.sum_coe_sort T (fun r => lam0 r * (aE d r j : ℝ))
    rw [this, h2, hg j]
  have hDpos : ∀ r, (0 : ℝ) < rowDen d r := fun r => by exact_mod_cast rowDen_pos d r
  have hliM : LinearIndependent ℝ (fun k : {k // k ∈ s} => fun j : Fin d.circ.n => (Mz d k.1.1 j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro gg hgg k
    have hli' := (linearIndepOn_finset_iff.mp hli)
      (fun i => if h : i ∈ s then gg ⟨i, h⟩ * rowDen d i.1 else 0) ?_ k.1 k.2
    · simp only [dif_pos k.2] at hli'
      rcases mul_eq_zero.mp hli' with h | h
      · exact h
      · exact absurd h (hDpos _).ne'
    · ext j
      have hj := congrFun hgg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mz_cast, Pi.zero_apply] at hj
      simp only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, PiLp.zero_apply]
      rw [← Finset.sum_coe_sort s]
      rw [← hj]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dif_pos k.2]; ring
  have hcard : Fintype.card {k // k ∈ s} ≤ d.circ.n := by
    have := hliM.fintype_card_le_finrank
    simpa using this
  let μ : {k // k ∈ s} → ℝ := fun k => dd k.1 / rowDen d k.1.1
  have hμv : ∀ j : Fin d.circ.n, |∑ k, μ k * (Mz d k.1.1 j : ℝ)| ≤ V := by
    intro j
    have : ∑ k, μ k * (Mz d k.1.1 j : ℝ) = g j := by
      rw [← hcoord j, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Mz_cast]; simp only [μ]; field_simp [(hDpos k.1.1).ne']
    rw [this]; exact hV j
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 ^ (L ^ 2) := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact one_le_pow₀ (by norm_num)
  have hc1 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ hQ1
  have hcM : ∀ (k : {k // k ∈ s}) (j : Fin d.circ.n), |(Mz d k.1.1 j : ℝ)| ≤ Q ^ 2 := by
    intro k j
    calc |(Mz d k.1.1 j : ℝ)| ≤ 2 ^ (2 * L ^ 2) := hmz k.1.1 j
      _ = Q ^ 2 := by rw [hQ, ← pow_mul, mul_comm]
  have hnb := num_bound Q (L) d.circ.n (Fintype.card {k // k ∈ s}) hQ hcard hnL
    hL1 V hV0
  have hμb : ∀ k, |μ k| ≤ Q ^ (6 * L + 5) * V := by
    intro k
    have hg := gram_bound (S := {k // k ∈ s}) (n := d.circ.n) (fun k j => Mz d k.1.1 j)
      (Q ^ 2) hc1 hcM hliM μ V hV0 hμv k
    exact hg.trans hnb
  refine ⟨fun r => if h : r ∈ T then dd ⟨r, h⟩ else 0, ?_, ?_, ?_, ?_⟩
  · intro r; dsimp only; split_ifs
    · exact hd0 _
    · exact le_refl _
  · intro r hr; simp [hr]
  · intro j
    rw [← hcoord j, ← Finset.sum_coe_sort T]
    rw [Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => by rw [hds k hk]; ring)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.2]
  · intro r
    have hR : 0 ≤ (2 : ℝ) ^ (12 * L ^ 3) * V := mul_nonneg (pow_nonneg (by norm_num) _) hV0
    dsimp only
    split_ifs with h
    · by_cases hs : (⟨r, h⟩ : ↥T) ∈ s
      · have hb := hμb ⟨⟨r, h⟩, hs⟩
        have hdd : dd ⟨r, h⟩ = rowDen d r * μ ⟨⟨r, h⟩, hs⟩ := by
          simp only [μ]; field_simp [(hDpos r).ne']
        have hμ0 : 0 ≤ |μ ⟨⟨r, h⟩, hs⟩| := abs_nonneg _
        have hQ0 : 0 ≤ Q ^ (6 * L + 5) * V := mul_nonneg (pow_nonneg (by linarith) _) hV0
        rw [hdd]
        calc (rowDen d r : ℝ) * μ ⟨⟨r, h⟩, hs⟩ ≤ (rowDen d r : ℝ) * |μ ⟨⟨r, h⟩, hs⟩| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hDpos r).le
          _ ≤ Q * (Q ^ (6 * L + 5) * V) :=
              mul_le_mul (by rw [hQ]; exact hrd r) hb hμ0 (by linarith)
          _ = Q ^ (6 * L + 6) * V := by ring
          _ ≤ Q ^ (12 * L) * V := by
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ1 (by omega)) hV0
          _ = 2 ^ (12 * L ^ 3) * V := by
              rw [hQ, ← pow_mul]; congr 2; ring
      · rw [hds _ hs]; exact hR
    · exact hR
theorem rep (I : BasicInst) (T : Finset ℕ) (g : Fin I.1.circ.n → ℝ) (lam0 : ℕ → ℝ)
    (h0 : ∀ r ∈ T, 0 ≤ lam0 r)
    (hg : ∀ j : Fin I.1.circ.n, ∑ r ∈ T, lam0 r * (aE I.1 r j : ℝ) = g j)
    (V : ℝ) (hV0 : 0 ≤ V) (hV : ∀ j, |g j| ≤ V) :
    ∃ lam : ℕ → ℝ, (∀ r, 0 ≤ lam r) ∧ (∀ r ∉ T, lam r = 0) ∧
      (∀ j : Fin I.1.circ.n, ∑ r ∈ T, lam r * (aE I.1 r j : ℝ) = g j) ∧
      ∀ r, lam r ≤ 2 ^ (12 * Lsz I.1 ^ 3) * V :=
  rep_core I.1 (Lsz I.1) (one_le_Lsz I.1) (n_le I.1 I.2.wellFormed.2.1)
    (rowDen_le I.1 (n_le I.1 I.2.wellFormed.2.1)) (Mz_bound I.1 (n_le I.1 I.2.wellFormed.2.1))
    T g lam0 h0 hg V hV0 hV
end OptCorrEqEFG.T5H.LPH

end PK_Sol5_LPH_Rep


