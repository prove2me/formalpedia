-- Prove2me | Definitions.hex_78.hex_88.Def_CB_131
-- name    : CB_131
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:25:46.128665+00:00
-- url     : https://prove2.me/theorems/788813e3-a0a0-5ffc-abd1-503fe6e7086e
-- title:
--   Coordinating Boundaries library, part 131
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.SLP.Sat` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_129`, `Definitions.Def_CB_130`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_03.hex_a6.Def_CB_129
import Definitions.hex_fa.hex_77.Def_CB_130

section
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem lsum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ e ∈ Finset.range n, f e := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
noncomputable def LHS (ks : List Key) (row : List ℤ) (V : Key → ℝ) : ℝ :=
  ((ks.zip row).map (fun p => (p.2 : ℝ) * V p.1)).sum
theorem LHS_map (ks : List Key) (cf : Key → ℤ) (V : Key → ℝ) :
    LHS ks (ks.map cf) V = (ks.map (fun key => (cf key : ℝ) * V key)).sum := by
  unfold LHS
  induction ks with
  | nil => simp
  | cons k ks ih => simp [ih]
def key0 : Key := (0, [], [])
theorem LHS_range (ks : List Key) (row : List ℤ) (hl : row.length = ks.length) (V : Key → ℝ) :
    LHS ks row V = ∑ j ∈ Finset.range ks.length, ((row.getD j 0 : ℤ) : ℝ) * V (ks.getD j key0) := by
  unfold LHS
  induction ks generalizing row with
  | nil => simp
  | cons k ks ih =>
    cases row with
    | nil => simp at hl
    | cons r row =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ih row (by simpa using hl)]
      simp [add_comm]
variable (x : SIn) (dg : DagF)
def SatF (V : Key → ℝ) : Prop :=
  (∀ key ∈ keys x dg, 0 ≤ V key) ∧
  (∀ d ∈ dJob x, RS x dg V (cJob d) ≤ 1) ∧
  (∀ d ∈ dDen x, RS x dg V cDen ≤ d) ∧
  (∀ d ∈ dEpi x, RS x dg V (cEpi d) ≤ ((d.2.2.1 ^ 2 : ℕ) : ℤ)) ∧
  (∀ d ∈ dNorm x, RS x dg V (cNorm d) ≤ d.1) ∧
  (∀ d ∈ dLab x, RS x dg V (cLab d) ≤ 0) ∧
  (∀ d ∈ dRoot x, RS x dg V (cRoot d) ≤ 0) ∧
  (∀ d ∈ dCons x dg, RS x dg V (cCons d) ≤ 0) ∧
  (∀ d ∈ dPN x, RS x dg V (cPN d) ≤ d.1) ∧
  (∀ d ∈ dPM x, RS x dg V (cPM d) ≤ 0) ∧
  (∀ d ∈ dPS x, RS x dg V (cPS d) ≤ 0)
theorem rowsOf_iff {D : Type} (ds : List D) (cf : D → Key → ℤ) (bd : D → ℤ) (V : Key → ℝ) :
    (∀ r ∈ rowsOf (keys x dg) ds cf bd, LHS (keys x dg) r.1 V ≤ r.2) ↔
      ∀ d ∈ ds, RS x dg V (cf d) ≤ bd d := by
  unfold rowsOf
  simp only [List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h d hd
    have := h _ d hd rfl
    simpa [LHS_map, RS] using this
  · rintro h r d hd rfl
    have := h d hd
    simpa [LHS_map, RS] using this
theorem rows_sat (V : Key → ℝ) (h0 : ∀ key ∈ keys x dg, 0 ≤ V key) :
    (∀ r ∈ rows x dg, LHS (keys x dg) r.1 V ≤ r.2) ↔ SatF x dg V := by
  unfold rows
  simp only [List.forall_mem_append]
  rw [rowsOf_iff, rowsOf_iff, rowsOf_iff, rowsOf_iff, rowsOf_iff, rowsOf_iff, rowsOf_iff, rowsOf_iff,
    rowsOf_iff, rowsOf_iff]
  simp only [Int.cast_one, Int.cast_zero]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
theorem rcast_lsum (l : List Key) (g : Key → ℚ) :
    (((l.map g).sum : ℚ) : ℝ) = (l.map (fun k => (g k : ℝ))).sum := by
  induction l <;> simp [*]
theorem rowsOf_shape {D : Type} (ds : List D) (cf : D → Key → ℤ) (bd : D → ℤ) :
    ∀ r ∈ rowsOf (keys x dg) ds cf bd, ∃ f : Key → ℤ, r.1 = (keys x dg).map f := by
  unfold rowsOf
  intro r hr
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hr
  exact ⟨cf d, rfl⟩
theorem rows_shape : ∀ r ∈ rows x dg, ∃ f : Key → ℤ, r.1 = (keys x dg).map f := by
  unfold rows
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨rowsOf_shape x dg _ _ _, rowsOf_shape x dg _ _ _⟩, rowsOf_shape x dg _ _ _⟩,
    rowsOf_shape x dg _ _ _⟩, rowsOf_shape x dg _ _ _⟩, rowsOf_shape x dg _ _ _⟩, rowsOf_shape x dg _ _ _⟩,
    rowsOf_shape x dg _ _ _⟩, rowsOf_shape x dg _ _ _⟩, rowsOf_shape x dg _ _ _⟩
noncomputable def valR (xq : List ℚ) (key : Key) : ℝ := (valQ (keys x dg) xq key : ℝ)
theorem lp_rows : ∀ row ∈ (lpData x dg).1, row.length = (lpData x dg).2.2.length := by
  intro row hrow
  simp only [lpData, List.mem_map] at hrow ⊢
  obtain ⟨r, hr, rfl⟩ := hrow
  obtain ⟨f, hf⟩ := rows_shape x dg r hr
  rw [hf]; simp
theorem lp_b : (lpData x dg).2.1.length = (lpData x dg).1.length := by simp [lpData]
theorem lp_c : (lpData x dg).2.2.length = (keys x dg).length := by simp [lpData]
theorem sat_of_feas (xq : List ℚ) (hx : LPS.Feas (lpData x dg).1 (lpData x dg).2.1 (lpData x dg).2.2.length xq) :
    SatF x dg (valR x dg xq) := by
  have h0 : ∀ key ∈ keys x dg, 0 ≤ valR x dg xq key := fun key _ => by
    unfold valR; exact_mod_cast valQ_nonneg _ _ hx.2.1 key
  refine (rows_sat x dg _ h0).1 fun r hr => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hi' : i < (lpData x dg).1.length := by simpa [lpData] using hi
  have h := hx.2.2 i hi'
  obtain ⟨f, hf⟩ := rows_shape x dg _ hr
  have e1 : (lpData x dg).1[i] = (keys x dg).map f := by simp only [lpData, List.getElem_map]; exact hf
  have e2 : (lpData x dg).2.1.getD i 0 = (rows x dg)[i].2 := by
    simp only [lpData]; rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  rw [e1, e2, dot_keys _ (keys_nodup x dg) xq (by rw [hx.1, lp_c])] at h
  rw [hf, LHS_map]
  rw [List.sum_toFinset _ (keys_nodup x dg)] at h
  have h' := (Rat.cast_le (K := ℝ)).2 h
  rw [rcast_lsum] at h'
  simpa [valR] using h'
theorem obj_valR (xq : List ℚ) (hx : xq.length = (keys x dg).length) :
    ((LPS.dot ((lpData x dg).2.2.map (fun z : ℤ => (z : ℚ))) xq : ℚ) : ℝ) =
      RS x dg (valR x dg xq) (cObj (qX x)) := by
  simp only [lpData]
  rw [dot_keys _ (keys_nodup x dg) xq hx, List.sum_toFinset _ (keys_nodup x dg)]
  unfold RS valR
  rw [rcast_lsum]
  simp
theorem rfeas_of_sat (z : Key → ℝ) (hz : SatF x dg z) :
    RFeas (lpData x dg).1 (lpData x dg).2.1 (lpData x dg).2.2.length (fun j => z ((keys x dg).getD j key0)) := by
  refine ⟨fun j => ?_, fun i hi => ?_⟩
  · have hj : (j : ℕ) < (keys x dg).length := by have := j.2; have := lp_c x dg; omega
    show 0 ≤ z ((keys x dg).getD j key0)
    rw [List.getD_eq_getElem _ _ hj]
    exact hz.1 _ (List.getElem_mem hj)
  · have hi' : i < (rows x dg).length := by simpa [lpData] using hi
    have hr := List.getElem_mem hi'
    have h := (rows_sat x dg z hz.1).2 hz _ hr
    obtain ⟨f, hf⟩ := rows_shape x dg _ hr
    rw [LHS_range _ _ (by rw [hf]; simp)] at h
    rw [Fin.sum_univ_eq_sum_range (fun j => (((lpData x dg).1[i].getD j 0 : ℤ) : ℝ) * z ((keys x dg).getD j key0)),
      lp_c]
    have e1 : (lpData x dg).1[i] = (rows x dg)[i].1 := by simp [lpData]
    have e2 : (lpData x dg).2.1.getD i 0 = (rows x dg)[i].2 := by
      simp only [lpData]; rw [List.getD_eq_getElem _ _ (by simpa using hi')]; simp
    rw [e1, e2]; exact h
theorem obj_fin (z : Key → ℝ) :
    ∑ j : Fin (lpData x dg).2.2.length, (((lpData x dg).2.2.getD j 0 : ℤ) : ℝ) * z ((keys x dg).getD j key0) =
      RS x dg z (cObj (qX x)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (((lpData x dg).2.2.getD j 0 : ℤ) : ℝ) * z ((keys x dg).getD j key0)),
    lp_c, ← LHS_range _ _ (by simp [lpData])]
  simp only [lpData]
  rw [LHS_map]; rfl
theorem lp_sound (sol : List (ℕ × ℕ)) (h : LPS.lpF (lpData x dg) = some sol) :
    SatF x dg (valR x dg (LPS.toQ sol)) ∧
      ∀ z, SatF x dg z → RS x dg z (cObj (qX x)) ≤ RS x dg (valR x dg (LPS.toQ sol)) (cObj (qX x)) := by
  obtain ⟨-, hfe, hopt⟩ := lpF_strong _ _ _ (lp_rows x dg) (lp_b x dg) sol h
  refine ⟨sat_of_feas x dg _ hfe, fun z hz => ?_⟩
  have := opt_real _ _ _ (lp_rows x dg) _ hfe hopt _ (rfeas_of_sat x dg z hz)
  rw [obj_fin, obj_valR x dg _ (by rw [hfe.1, lp_c])] at this
  exact this
theorem lp_compl (z : Key → ℝ) (hz : SatF x dg z) (M : ℝ)
    (hM : ∀ z', SatF x dg z' → RS x dg z' (cObj (qX x)) ≤ M) : ∃ sol, LPS.lpF (lpData x dg) = some sol := by
  obtain ⟨xq, hxq⟩ := feas_of_rfeas _ _ _ (lp_rows x dg) _ (rfeas_of_sat x dg z hz)
  obtain ⟨sol, hsol, -⟩ := LPS.lpF_spec _ _ _ (lp_rows x dg) (lp_b x dg) ⟨xq, hxq⟩ ⟨⌈M⌉, fun x' hx' => by
    have h1 := hM _ (sat_of_feas x dg x' hx')
    rw [← obj_valR x dg x' (by rw [hx'.1, lp_c])] at h1
    have h2 : M ≤ ((⌈M⌉ : ℤ) : ℝ) := Int.le_ceil M
    have : ((LPS.dot ((lpData x dg).2.2.map (fun z : ℤ => (z : ℚ))) x' : ℚ) : ℝ) ≤ (((⌈M⌉ : ℤ) : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this⟩
  exact ⟨sol, hsol⟩
theorem lookup_zip_map {α β γ : Type} [DecidableEq α] (f : β → γ) :
    ∀ (ks : List α) (l : List β) (k : α), (ks.zip (l.map f)).lookup k = ((ks.zip l).lookup k).map f
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: ks, b :: l, k => by
    simp only [List.map_cons, List.zip_cons_cons]
    by_cases h : k = a
    · subst h; simp [lookup_cons_self]
    · rw [lookup_cons_ne _ _ h, lookup_cons_ne _ _ h]; exact lookup_zip_map f ks l k
theorem lookup_lawful {α β : Type} [i1 : BEq α] [LawfulBEq α] [DecidableEq α] (k : α) (l : List (α × β)) :
    @List.lookup α β i1 k l = @List.lookup α β instBEqOfDecidableEq k l := by
  congr; exact lawful_beq_subsingleton _ _
theorem qOf_solV (sol : List (ℕ × ℕ)) (key : Key) :
    qOf (solV (keys x dg) sol key) = valR x dg (LPS.toQ sol) key := by
  unfold solV valR valQ LPS.toQ
  rw [lookup_zip_map, lookup_lawful (i1 := instBEqProd)]
  generalize @List.lookup Key (ℕ × ℕ) instBEqOfDecidableEq key ((keys x dg).zip sol) = o
  cases o with
  | none => simp [qOf]
  | some e => simp [qOf]
end CoordBoundaries.Throughput.SLP
end


