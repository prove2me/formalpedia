-- Prove2me | solution 1 for SupConGeometry.supcon_class_batch_jensen
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:04:46.508422+00:00
-- url     : https://prove2.me/submissions/02cc0be6-18a1-481b-8bca-bd72adbc56d7

import Mathlib
import Definitions.hex_65.hex_07.Def_SupConGeometry_Basic

open Finset

namespace SupConGeometry

theorem _root_.solution {N K h b : ℕ} (hKh : K ≤ h + 1) (hb : 3 ≤ b)
    (ρ : ℝ) (hρ : 0 < ρ) (Z : Fin N → Rep h) (hZ : ∀ n, ‖Z n‖ = ρ) (Y : Fin N → Fin K)
    (y : Fin K) (B : Sym (Fin N) b)
    (hB : 2 ≤ Multiset.card (batchClass Y (B : Multiset (Fin N)) y)) :
    ((batchClass Y (B : Multiset (Fin N)) y).map (fun i =>
        Real.log ((Multiset.card (batchClass Y (B : Multiset (Fin N)) y) : ℝ) - 1 +
          (Multiset.card (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ) *
            Real.exp (sInd Z Y B y i)))).sum ≤ scClassBatchLoss Z Y (B : Multiset (Fin N)) y ∧
    (scClassBatchLoss Z Y (B : Multiset (Fin N)) y =
        ((batchClass Y (B : Multiset (Fin N)) y).map (fun i =>
          Real.log ((Multiset.card (batchClass Y (B : Multiset (Fin N)) y) : ℝ) - 1 +
            (Multiset.card (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ) *
              Real.exp (sInd Z Y B y i)))).sum ↔
      ∀ i ∈ batchClass Y (B : Multiset (Fin N)) y,
        (∃ C : ℝ, ∀ j ∈ (batchClass Y (B : Multiset (Fin N)) y).erase i,
          inner ℝ (Z i) (Z j) = C) ∧
        (∃ D : ℝ, ∀ j ∈ batchClassCompl Y (B : Multiset (Fin N)) y, inner ℝ (Z i) (Z j) = D)) := by
  classical
  let S (T : Multiset (Fin N)) (f : Fin N → ℝ) := (T.map f).sum
  have affine (T : Multiset (Fin N)) (f : Fin N → ℝ) (a c : ℝ) :
      S T (fun j => a * f j + c) = a * S T f + T.card * c := by
    induction T using Multiset.induction_on with
    | empty => simp [S]
    | cons x t ih =>
      simp only [S, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one] at ih ⊢
      rw [ih]
      ring
  have compare (T : Multiset (Fin N)) (f g : Fin N → ℝ) (H : ∀ j ∈ T, f j ≤ g j) :
      S T f ≤ S T g ∧ (S T f = S T g ↔ ∀ j ∈ T, f j = g j) := by
    induction T using Multiset.induction_on with
    | empty => simp [S]
    | cons x t ih =>
      have hx := H x (by simp)
      obtain ⟨ht, he⟩ := ih (fun j hj => H j (by simp [hj]))
      simp only [S, Multiset.map_cons, Multiset.sum_cons] at *
      refine ⟨add_le_add hx ht, ?_⟩
      rw [Multiset.forall_mem_cons, ← he]
      constructor
      · intro e
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨a,b⟩
        rw [a,b]
  have jensen (T : Multiset (Fin N)) (f : Fin N → ℝ) :
      let u := S T f / T.card
      T.card * Real.exp u ≤ S T (fun j => Real.exp (f j)) ∧
        (T.card * Real.exp u = S T (fun j => Real.exp (f j)) ↔
          ∃ c, ∀ j ∈ T, f j = c) := by
    dsimp only
    by_cases ht : T = 0
    · simp [ht,S]
    have hn : (T.card : ℝ) ≠ 0 := by exact_mod_cast ((Multiset.card_pos.mpr ht).ne')
    let u := S T f / T.card
    let g := fun j => Real.exp u * f j + Real.exp u * (1-u)
    have tan (j) : g j ≤ Real.exp (f j) := by
      have e := Real.add_one_le_exp (f j-u)
      have p := mul_le_mul_of_nonneg_left e (Real.exp_pos u).le
      rw [← Real.exp_add, show u + (f j-u) = f j by ring] at p
      dsimp [g]
      linarith
    have eqtan (j) : g j = Real.exp (f j) ↔ f j = u := by
      constructor
      · intro e
        by_contra h
        have p := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr h)) (Real.exp_pos u)
        rw [← Real.exp_add, show u + (f j-u) = f j by ring] at p
        dsimp [g] at e
        linarith
      · intro e
        simp [g,e]
        ring
    have val : S T g = T.card * Real.exp u := by
      rw [show S T g = _ from affine T f _ _]
      have hu : u * T.card = S T f := div_mul_cancel₀ _ hn
      rw [← hu]
      ring
    change T.card * Real.exp u ≤ _ ∧ (T.card * Real.exp u = _ ↔ _)
    rw [← val]
    obtain ⟨hle,he⟩ := compare T g _ (fun j _ => tan j)
    refine ⟨hle, he.trans ?_⟩
    constructor
    · intro h
      exact ⟨u,fun j hj => (eqtan j).mp (h j hj)⟩
    · rintro ⟨c,hc⟩
      have hc' := (compare T f (fun _ => c) (fun j hj => (hc j hj).le)).2.mpr hc
      have hconst := affine T f 0 c
      simp only [zero_mul,zero_add] at hconst
      have hu : u = c := by
        dsimp [u]
        rw [hc',hconst]
        field_simp
      exact fun j hj => (eqtan j).mpr ((hc j hj).trans hu.symm)
  let P := batchClass Y (B : Multiset (Fin N)) y
  let Q := batchClassCompl Y (B : Multiset (Fin N)) y
  let p : ℝ := P.card - 1
  have hp : 0 < p := by
    have : (2:ℝ) ≤ P.card := by exact_mod_cast hB
    dsimp [p]
    linarith
  have splitB : (B : Multiset (Fin N)) = P + Q :=
    (Multiset.filter_add_not (fun j => Y j = y) _).symm
  let L := fun i => Real.log (p + Q.card * Real.exp (sInd Z Y B y i))
  let R := fun i => -(1/p * S (P.erase i) (fun j => scLogRatio Z B i j))
  have point (i) (hi : i ∈ P) :
      L i ≤ R i ∧ (L i = R i ↔
        (∃ c, ∀ j ∈ P.erase i, inner ℝ (Z i) (Z j) = c) ∧
        (∃ c, ∀ j ∈ Q, inner ℝ (Z i) (Z j) = c)) := by
    let f := fun j => inner ℝ (Z i) (Z j)
    let T := P.erase i
    have hc : (T.card : ℝ) = p := by
      dsimp [T,p]
      rw [Multiset.card_erase_of_mem hi, Nat.pred_eq_sub_one, Nat.cast_sub (by change 2 ≤ P.card at hB; omega : 1 ≤ P.card)]
      norm_num
    let u := S T f / p
    let v := S Q f / Q.card
    have si : sInd Z Y B y i = v-u := by
      change -(1/p) * S T f + (if P.card = b then 0 else 1/(Q.card:ℝ) * S Q f) = v-u
      split_ifs with e
      · have eq := congrArg Multiset.card splitB
        rw [Multiset.card_add, Sym.card_coe] at eq
        have : Q.card = 0 := by omega
        simp [v,this,u,div_eq_mul_inv]
        ring
      · dsimp [u,v]
        ring
    let E := fun j => Real.exp (f j)
    let d := S T E + S Q E
    have h1 := jensen T f
    have h2 := jensen Q f
    dsimp only at h1 h2
    rw [hc] at h1
    change p * Real.exp u ≤ S T E ∧ (_ ↔ _) at h1
    change Q.card * Real.exp v ≤ S Q E ∧ (_ ↔ _) at h2
    have q0 : 0 ≤ (Q.card:ℝ) := by positivity
    have dpos : 0 < d := add_pos_of_pos_of_nonneg
      (lt_of_lt_of_le (mul_pos hp (Real.exp_pos u)) h1.1)
      (le_trans (mul_nonneg q0 (Real.exp_pos v).le) h2.1)
    have denom : S ((B : Multiset (Fin N)).erase i) E = d := by
      rw [splitB, Multiset.erase_add_left_pos _ hi]
      simp [S,d,T]
    have rr : R i = Real.log d - u := by
      have ratio (j) : scLogRatio Z B i j = 1 * f j + (-Real.log d) := by
        change Real.log (Real.exp (f j) / S ((B : Multiset (Fin N)).erase i) E) = _
        rw [denom,Real.log_div (Real.exp_pos _).ne' dpos.ne',Real.log_exp]
        ring
      dsimp only [R]
      change -(1/p * S T _) = _
      simp_rw [ratio]
      rw [affine,hc]
      dsimp [u]
      field_simp
      <;> ring
    let a := p * Real.exp u + Q.card * Real.exp v
    have apos : 0 < a := add_pos_of_pos_of_nonneg (mul_pos hp (Real.exp_pos _))
      (mul_nonneg q0 (Real.exp_pos _).le)
    have ll : L i = Real.log a - u := by
      dsimp only [L]
      rw [si,Real.exp_sub]
      rw [← Real.log_exp u, ← Real.log_div apos.ne' (Real.exp_pos u).ne']
      congr 1
      dsimp [a]
      simp only [Real.log_exp]
      field_simp <;> ring
    rw [ll,rr,sub_le_sub_iff_right,sub_left_inj,Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr apos) (Set.mem_Ioi.mpr dpos)] <;> try assumption
    all_goals first
      | exact ⟨Real.log_le_log apos (add_le_add h1.1 h2.1),by
          rw [← h1.2, ← h2.2]
          dsimp [a,d]
          constructor
          · intro e
            exact ⟨by linarith [h1.1,h2.1],by linarith [h1.1,h2.1]⟩
          · rintro ⟨e1,e2⟩
            rw [e1,e2]⟩
      | assumption
  have total := compare P L R (fun i hi => (point i hi).1)
  have sumR : scClassBatchLoss Z Y B y = S P R := by
    unfold scClassBatchLoss
    rw [if_pos (by omega)]
    have H := affine P (fun i => 1/p * S (P.erase i) (fun j => scLogRatio Z B i j)) (-1) 0
    simpa [S,R,p,P] using H.symm
  rw [sumR]
  change S P L ≤ S P R ∧ (S P R = S P L ↔ _)
  refine ⟨total.1, eq_comm.trans (total.2.trans ?_)⟩
  exact forall_congr' (fun i => forall_congr' (fun hi => (point i hi).2))

end SupConGeometry
