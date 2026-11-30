-- Prove2me | Definitions.hex_12.hex_b9.Def_IMCEPTAS_ReconB1
-- name    : IMCEPTAS_ReconB1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:24:34.719337+00:00
-- url     : https://prove2.me/theorems/12b93152-abf7-456b-a069-2512a31a5b4e
-- title:
--   EPTAS for interval Max-Cut: reconstruction IIa (evaluation predicates)
-- statement:
--   Reconstruction for the program of Theorem 1.1, part 2a. It contains the memory predicates of the reconstruction, the characterization of a candidate own-count vector attaining a table entry (local value plus the two child terms, as in the recurrence of Lemma 5.2), and the specification of the non-leaf branch of the evaluation procedure.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_34.hex_fa.Def_IMCEPTAS_ReconA3
import Definitions.hex_72.hex_ac.Def_IMCEPTAS_Core

section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

def ListsMem (m : ℕ → ℤ) (n K b : ℕ) (S : Setup n) (C : ℕ) : Prop :=
  ArrL m (vb n 18) (ownList S C) ∧ ArrL m (vb n 19) (recList S C) ∧
  m (lensB n K b) = (ownList S C).length ∧ m (lensB n K b + 1) = (recList S C).length ∧
  (¬ IsLeaf n C →
    ArrL m (vb n 20) (recList S (2 * C)) ∧ ArrL m (vb n 21) (recList S (2 * C + 1)) ∧
    ArrL m (vb n 22) (onList S C (2 * C)) ∧ ArrL m (vb n 23) (onList S C (2 * C + 1)) ∧
    m (lensB n K b + 2) = (recList S (2 * C)).length ∧
    m (lensB n K b + 3) = (recList S (2 * C + 1)).length ∧
    m (lensB n K b + 4) = (onList S C (2 * C)).length ∧
    m (lensB n K b + 5) = (onList S C (2 * C + 1)).length)

def InvW (S : Setup n) (γ : ℝ) (m : ℕ → ℤ) (w : Fin n → ℕ) : Prop :=
  ∀ g ∈ groups S, m (vb n 16 + g) = w g ∧ m (vb n 17 + g) = ddig S γ g (w g) ∧ w g ∈ Dset S γ g

def GoodM (S : Setup n) (γ : ℝ) (K C : ℕ) (w : Fin n → ℕ) (z : ℤ) (t : ℕ) (m : ℕ → ℤ) :
    Prop :=
  if IsLeaf n C then ysize S C w = t ∧ Loc S C w w = z
  else ∃ t0 t1 : ℕ, m (cb n K 7 + 2 * C) = t0 ∧ m (cb n K 7 + 2 * C + 1) = t1 ∧
    GoodN S γ C w z t t0 t1

theorem GoodM.good {S : Setup n} {γ : ℝ} {K C : ℕ} {w : Fin n → ℕ} {z : ℤ} {t : ℕ}
    {m : ℕ → ℤ} (h : GoodM S γ K C w z t m) : Good S γ C w z t := by
  unfold GoodM at h; unfold Good
  split_ifs at h ⊢ with hl
  · exact h
  · obtain ⟨t0, t1, -, -, h⟩ := h; exact ⟨t0, t1, h⟩

theorem sort_len (s : Finset (Fin n)) : (s.sort (· ≤ ·)).length ≤ n := by
  rw [Finset.length_sort]; exact (Finset.card_le_univ s).trans (by simp)

theorem cnd_iff (S : Setup n) (γ : ℝ) (C : ℕ) (w : Fin n → ℕ)
    (hw : ∀ g ∈ groups S, w g ∈ Dset S γ g) (m : ℕ → ℤ) (z : ℤ) (t : ℕ) (a0 a1 : ℕ)
    (he0 : ∀ j ≤ W S (2 * C), m (a0 + j) = enc (F S γ (2 * C) w j))
    (he1 : ∀ t1 ≤ W S (2 * C + 1), m (a1 + t1) = enc (F S γ (2 * C + 1) w t1))
    (j t1 : ℕ) (hj : j ≤ W S (2 * C)) :
    Cnd m z t (ysize S C w) (Loc S C w w) (dU S C (2 * C)) (dR S C (2 * C) w)
      (dU S C (2 * C + 1)) (dR S C (2 * C + 1) w) (W S (2 * C)) (W S (2 * C + 1)) a0 a1 j t1 ↔
    GoodN S γ C w z t j t1 := by
  have hb : ∀ C', IsBoundary S γ C' w := fun C' g hg => hw g (recent_groups S C' g hg)
  constructor
  · rintro ⟨e1, e2, e3, e4, e5⟩
    have ht1W : t1 ≤ W S (2 * C + 1) := by exact_mod_cast e2
    rw [he0 j hj] at e3 e5
    rw [he1 t1 ht1W] at e4 e5
    obtain ⟨n0, c0⟩ := enc_nonneg_ne_bot _ e3
    obtain ⟨n1, c1⟩ := enc_nonneg_ne_bot _ e4
    refine ⟨hj, ht1W, by omega, n0, n1, ?_⟩
    unfold childTerm
    try simp only [xChild_self]
    rw [c0, c1]
    have : z = Loc S C w w + (enc (F S γ (2 * C) w j) + ((j : ℤ) * (dU S C (2 * C) - dR S C (2 * C) w) +
        ((W S (2 * C) : ℤ) - j) * dR S C (2 * C) w)) + (enc (F S γ (2 * C + 1) w t1) +
        ((t1 : ℤ) * (dU S C (2 * C + 1) - dR S C (2 * C + 1) w) +
        ((W S (2 * C + 1) : ℤ) - t1) * dR S C (2 * C + 1) w)) := by
      linear_combination (-1 : ℤ) * e5
    rw [this]; push_cast; rfl
  · rintro ⟨hj', ht1, hsum, n0, n1, heq⟩
    obtain ⟨z0, c0, -⟩ := F_fin S γ (2 * C) w j (hb _) n0
    obtain ⟨z1, c1, -⟩ := F_fin S γ (2 * C + 1) w t1 (hb _) n1
    refine ⟨by push_cast; omega, by exact_mod_cast ht1, ?_, ?_, ?_⟩
    · rw [he0 j hj, c0, enc_coe]; positivity
    · rw [he1 t1 ht1, c1, enc_coe]; positivity
    · rw [he0 j hj, he1 t1 ht1, c0, c1, enc_coe, enc_coe]
      unfold childTerm at heq
      try simp only [xChild_self] at heq
      rw [c0, c1] at heq
      have heq' : z = Loc S C w w + ((z0 : ℤ) + ((j : ℤ) * (dU S C (2 * C) - dR S C (2 * C) w) +
          ((W S (2 * C) : ℤ) - j) * dR S C (2 * C) w)) + ((z1 : ℤ) +
          ((t1 : ℤ) * (dU S C (2 * C + 1) - dR S C (2 * C + 1) w) +
          ((W S (2 * C + 1) : ℤ) - t1) * dR S C (2 * C + 1) w)) := by
        exact_mod_cast heq
      linear_combination (-1 : ℤ) * heq'

def iSrch : ℕ := 32
def iSum : ℕ := 33
def iCell : ℕ := 34
def iEval : ℕ := 35

def std5 : List Expr := [v 0, v 1, v 2, v 3, v 4]

theorem std5_safe {lim : Limits} {σ : State} : ∀ e ∈ std5, e.Safe lim σ := by
  simp [std5, Expr.Safe]

theorem std5_map {σ : State} {n K b p q : ℕ} (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K)
    (h2 : σ.loc 2 = b) (h3 : σ.loc 3 = p) (h4 : σ.loc 4 = q) :
    std5.map (·.val σ) = stdArgs n K b p q := by
  simp [std5, stdArgs, Expr.val, h0, h1, h2, h3, h4]

theorem callV {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {p : ℕ} {args : List Expr} {x : ℕ} {body s : Stmt} (c : ℤ) (T₁ : ℕ)
    (hargs : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum + 2 + T₁ ≤ T)
    (hcall : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T₁
      (fun σ' => σ'.loc 0 = c ∧ σ'.mem = σ.mem))
    (h : Ends lim P d s (σ.setv x c) (T - ((args.map Expr.cost).sum + 2 + T₁)) Q) :
    Ends lim P d (.seq (.call p args x) s) σ T Q :=
  Ends.callB hargs hp hd hT (Ends.mono hcall le_rfl (fun σ' ⟨h1, h2⟩ => by rw [h1, h2]; exact h))

theorem callSum {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x y : ℕ} {s : Stmt} (hSum : P[iSum]? = some bodySum) (n jl ja : ℕ) (L : List (Fin n))
    (f : Fin n → ℤ) (h0 : σ.loc 0 = n) (hy : σ.loc y = L.length)
    (hwl : ((3 + (2 + jl) * n + (2 + jl) : ℕ) : ℤ) ≤ lim.word)
    (hwa : ((3 + (2 + ja) * n + (2 + ja) : ℕ) : ℤ) ≤ lim.word)
    (hL : ArrL σ.mem (vb n jl) L) (hlb : vb n jl + L.length ≤ lim.space)
    (hab : vb n ja + n ≤ lim.space)
    (hf : ∀ g ∈ L, σ.mem (vb n ja + g) = f g ∧ 0 ≤ f g ∧ f g ≤ n)
    (hw : (lim.space : ℤ) + ((L.length : ℤ) + 1) * ((n : ℤ) + 1) ≤ lim.word)
    (hd : d < lim.depth) (hT : 18 + 40 * (L.length + 1) ≤ T)
    (h : Ends lim P d s (σ.setv x (L.map f).sum) (T - (18 + 40 * (L.length + 1))) Q) :
    Ends lim P d (.seq (.call iSum (std5 ++ [aV jl, v y, aV ja]) x) s) σ T Q := by
  have hc : ((std5 ++ [aV jl, v y, aV ja]).map Expr.cost).sum = 16 := by
    simp [std5, Expr.cost]
  refine callV (L.map f).sum (40 * (L.length + 1)) ?_ hSum hd (by rw [hc]; omega) ?_
    (by rw [hc]; exact h)
  · simp only [List.mem_append]
    rintro e (he | he)
    · exact std5_safe e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact (aV_ok σ n jl h0 hwl).1
      · trivial
      · exact (aV_ok σ n ja h0 hwa).1
  · apply sum_run lim P (d + 1) _ (vb n jl) (vb n ja) L f
    · simp [frame, std5, h0, vb]; try ring
    · simp [frame, std5, hy]
    · simp [frame, std5, h0, vb]; try ring
    · exact hL
    · exact hlb
    · exact hab
    · exact hf
    · exact hw

theorem callLoc {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x : ℕ} {s : Stmt} (hLoc : SpecLocG P) {d0 n K b p q : ℕ} {S : Setup n} (C : ℕ)
    (w : Fin n → ℕ) (hok : Ok lim n K b p q d0) (hSb : S.b = b) (hθ : S.θ < 2 * bigM n)
    (hsm : StructMem σ.mem n K S p q) (hC1 : 1 ≤ C) (hCK : C < K)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h2 : σ.loc 2 = b) (h3 : σ.loc 3 = p)
    (h4 : σ.loc 4 = q) (h5 : σ.loc 5 = C)
    (hOwn : ArrL σ.mem (vb n 18) (ownList S C)) (hRec : ArrL σ.mem (vb n 19) (recList S C))
    (hlo : σ.mem (lensB n K b) = (ownList S C).length)
    (hlr : σ.mem (lensB n K b + 1) = (recList S C).length)
    (hw : ∀ g ∈ own S C ∪ recent S C, σ.mem (vb n 16 + g) = w g ∧ w g ≤ gsize S g)
    (hd : d < lim.depth) (hT : 8 + 100 * ((own S C).card + (recent S C).card + 1) ^ 2 ≤ T)
    (h : Ends lim P d s (σ.setv x (Loc S C w w))
      (T - (8 + 100 * ((own S C).card + (recent S C).card + 1) ^ 2)) Q) :
    Ends lim P d (.seq (.call iLoc (std5 ++ [v 5]) x) s) σ T Q := by
  obtain ⟨bL, hPL, HL⟩ := hLoc
  have hc : ((std5 ++ [v 5]).map Expr.cost).sum = 6 := by simp [std5, Expr.cost]
  refine callV (Loc S C w w) (100 * ((own S C).card + (recent S C).card + 1) ^ 2) ?_ hPL hd
    (by rw [hc]; omega) ?_ (by rw [hc]; exact h)
  · simp only [List.mem_append]
    rintro e (he | he)
    · exact std5_safe e he
    · simp at he; subst he; trivial
  · have hmap : (std5 ++ [v 5]).map (·.val σ) = stdArgs n K b p q ++ [(C : ℤ)] := by
      rw [List.map_append, std5_map h0 h1 h2 h3 h4]; simp [Expr.val, h5]
    rw [hmap]
    exact HL lim (d + 1) d0 n K b p q S σ.mem C w hok hSb hθ hsm hC1 hCK hOwn hRec hlo hlr hw

theorem callH {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {x y : ℕ} {s : Stmt} (hH : SpecHornerG P) {d0 n K b p q : ℕ} {S : Setup n} (j : ℕ)
    (L : List (Fin n)) (w : Fin n → ℕ) (hok : Ok lim n K b p q d0) (hSb : S.b = b)
    (hθ : S.θ < 2 * bigM n) (hsm : StructMem σ.mem n K S p q)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h2 : σ.loc 2 = b) (h3 : σ.loc 3 = p)
    (h4 : σ.loc 4 = q) (hy : σ.loc y = L.length)
    (hwj : ((3 + (2 + j) * n + (2 + j) : ℕ) : ℤ) ≤ lim.word)
    (hL : ArrL σ.mem (vb n j) L) (hsp : vb n j + L.length ≤ lim.space)
    (hdig : ∀ g ∈ L, g ∈ groups S ∧ σ.mem (vb n 17 + g) = ddig S (gam p q) g (w g) ∧
      w g ∈ Dset S (gam p q) g)
    (hprod : (L.map (fun g => (Dset S (gam p q) g).card)).prod ≤ lim.space)
    (hd : d < lim.depth) (hT : 13 + 50 * (L.length + 1) ≤ T)
    (h : Ends lim P d s (σ.setv x (idxOf S (gam p q) L w)) (T - (13 + 50 * (L.length + 1))) Q) :
    Ends lim P d (.seq (.call iHorner (std5 ++ [aV j, v y]) x) s) σ T Q := by
  obtain ⟨bH, hPH, HH⟩ := hH
  have hc : ((std5 ++ [aV j, v y]).map Expr.cost).sum = 11 := by simp [std5, Expr.cost]
  refine callV (idxOf S (gam p q) L w) (50 * (L.length + 1)) ?_ hPH hd
    (by rw [hc]; omega) ?_ (by rw [hc]; exact h)
  · simp only [List.mem_append]
    rintro e (he | he)
    · exact std5_safe e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (aV_ok σ n j h0 hwj).1
      · trivial
  · have hmap : (std5 ++ [aV j, v y]).map (·.val σ) =
        stdArgs n K b p q ++ [((vb n j : ℕ) : ℤ), (L.length : ℤ)] := by
      rw [List.map_append, std5_map h0 h1 h2 h3 h4]
      simp only [List.map_cons, List.map_nil, (aV_ok σ n j h0 hwj).2]
      simp [Expr.val, hy]
    rw [hmap]
    exact HH lim (d + 1) d0 n K b p q S σ.mem (vb n j) L w hok hSb hθ hsm hL hsp hdig hprod

theorem mem_recList (S : Setup n) (C : ℕ) (g : Fin n) : g ∈ recList S C ↔ g ∈ recent S C :=
  Finset.mem_sort _

theorem mem_ownList (S : Setup n) (C : ℕ) (g : Fin n) : g ∈ ownList S C ↔ g ∈ own S C :=
  Finset.mem_sort _

theorem mem_onList (S : Setup n) (C C' : ℕ) (g : Fin n) :
    g ∈ onList S C C' ↔ g ∈ old S C' \ old S C :=
  Finset.mem_sort _

theorem idxOf_lt' (S : Setup n) (γ : ℝ) (x : Fin n → ℕ) :
    ∀ L : List (Fin n), (∀ g ∈ L, x g ∈ Dset S γ g) →
      idxOf S γ L x < (L.map (fun g => (Dset S γ g).card)).prod
  | [], _ => by simp [idxOf]
  | g :: gs, h => by
    have h1 := ddig_lt_card S γ g (x g) (h g (by simp))
    have h2 := idxOf_lt' S γ x gs (fun g' hg' => h g' (by simp [hg']))
    simp only [idxOf, List.map_cons, List.prod_cons]
    have : (Dset S γ g).card * idxOf S γ gs x + (Dset S γ g).card ≤
        (Dset S γ g).card * (gs.map (fun g => (Dset S γ g).card)).prod := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

theorem enc_bounds (S : Setup n) (γ : ℝ) (C : ℕ) (x : Fin n → ℕ) (t : ℕ) (hx : IsBoundary S γ C x) :
    -1 ≤ enc (F S γ C x t) ∧ enc (F S γ C x t) ≤ ((n : ℤ) + 1) ^ 3 := by
  by_cases h : F S γ C x t = ⊥
  · rw [h, enc_bot]
    have : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 3 := by positivity
    constructor <;> linarith
  · obtain ⟨z, hz, hb⟩ := F_fin S γ C x t hx h
    rw [hz, enc_coe]
    have : (0 : ℤ) ≤ n := by positivity
    constructor <;> nlinarith

theorem ysize_bound (S : Setup n) (γ : ℝ) (C : ℕ) (w : Fin n → ℕ)
    (hw : ∀ g ∈ groups S, w g ∈ Dset S γ g) :
    (0 : ℤ) ≤ ysize S C w ∧ (ysize S C w : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by
  have := sum_bound (own S C) (fun g => (w g : ℤ)) n (by positivity) fun g hg =>
    ⟨by positivity, by
      have := mem_Dset_le S γ g _ (hw g (own_groups S C g hg))
      have := gsize_le S g
      exact_mod_cast (by omega : w g ≤ n)⟩
  unfold ysize; push_cast
  constructor
  · exact this.1
  · nlinarith [this.2]

theorem dU_bound (S : Setup n) (C C' : ℕ) :
    0 ≤ dU S C C' ∧ dU S C C' ≤ ((n : ℤ) + 1) ^ 2 := by
  have := sum_bound (old S C' \ old S C) (fun g => (gsize S g : ℤ)) n (by positivity) fun g _ =>
    ⟨by positivity, by exact_mod_cast gsize_le S g⟩
  unfold dU
  exact ⟨this.1, by nlinarith [this.2]⟩

theorem dR_bound (S : Setup n) (γ : ℝ) (C C' : ℕ) (w : Fin n → ℕ)
    (hw : ∀ g ∈ groups S, w g ∈ Dset S γ g) :
    0 ≤ dR S C C' w ∧ dR S C C' w ≤ ((n : ℤ) + 1) ^ 2 := by
  have := sum_bound (old S C' \ old S C) (fun g => (w g : ℤ)) n (by positivity) fun g hg =>
    ⟨by positivity, by
      have := mem_Dset_le S γ g _ (hw g (old_groups S C' g (Finset.mem_sdiff.1 hg).1))
      have := gsize_le S g
      exact_mod_cast (by omega : w g ≤ n)⟩
  unfold dR
  exact ⟨this.1, by nlinarith [this.2]⟩

def stmtLF : Stmt := .ite (v 8 =' v 7) (.ite (v 9 =' v 6) (.set 10 (k 1)) .skip) .skip ;; .set 0 (v 10)

def stmtNL2 : Stmt :=
  .set 28 (aC 5 (v 25)) ;; .set 17 (M (v 28)) ;;
  .set 28 (aC 5 (v 25 +' k 1)) ;; .set 18 (M (v 28)) ;;
  .set 28 (aC 6 (v 25)) ;; .set 19 (M (v 28)) ;; .set 19 (v 19 +' v 11 *' (v 17 +' k 1)) ;;
  .set 28 (aC 6 (v 25 +' k 1)) ;; .set 20 (M (v 28)) ;; .set 20 (v 20 +' v 12 *' (v 18 +' k 1)) ;;
  tailN

def stmtNL : Stmt :=
  .set 28 (aL 2) ;; .set 27 (M (v 28)) ;; .call iHorner (std5 ++ [aV 20, v 27]) 11 ;;
  .set 28 (aL 3) ;; .set 27 (M (v 28)) ;; .call iHorner (std5 ++ [aV 21, v 27]) 12 ;;
  .set 28 (aL 4) ;; .set 27 (M (v 28)) ;;
  .call iSum (std5 ++ [aV 22, v 27, aV 13]) 13 ;; .call iSum (std5 ++ [aV 22, v 27, aV 16]) 14 ;;
  .set 28 (aL 5) ;; .set 27 (M (v 28)) ;;
  .call iSum (std5 ++ [aV 23, v 27, aV 13]) 15 ;; .call iSum (std5 ++ [aV 23, v 27, aV 16]) 16 ;;
  stmtNL2

def bodyEval : Stmt :=
  .set 28 (aL 0) ;; .set 27 (M (v 28)) ;;
  .call iSum (std5 ++ [aV 18, v 27, aV 16]) 8 ;;
  .call iLoc (std5 ++ [v 5]) 9 ;;
  .set 10 (k 0) ;;
  .set 25 (k 2 *' v 5) ;;
  .ite (v 25 <' v 1) stmtNL stmtLF

theorem okB {lim : Limits} {n K b p q d : ℕ} (hok : Ok lim n K b p q d) :
    (∀ a : ℕ, a ≤ lim.space + 40 → (a : ℤ) ≤ lim.word) ∧
    (∀ j ≤ 30, ((3 + (2 + j) * n + (2 + j) : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ j ≤ 26, vb n j + n ≤ lim.space) ∧
    (∀ j ≤ 10, ((lensB n K b + j + 30 : ℕ) : ℤ) ≤ lim.word) ∧
    (∀ j ≤ 5, lensB n K b + j < lim.space) ∧
    (∀ j ≤ 7, ∀ c : ℕ, c ≤ K → ((cb n K j : ℕ) : ℤ) + c + 30 ≤ lim.word) ∧
    (∀ len : ℕ, len ≤ n → (lim.space : ℤ) + ((len : ℤ) + 1) * ((n : ℤ) + 1) ≤ lim.word) := by
  have hK := hok.hK
  have hM := F3.bigM_pos n
  have hMn := F3.bigM_ge n
  have hwd := okW hok
  have hsS := okS hok
  obtain ⟨hN1, hN2, hN3⟩ := pow4_ge n
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have haw : ∀ a : ℕ, a ≤ lim.space + 40 → (a : ℤ) ≤ lim.word := fun a ha => by
    have : (a : ℤ) ≤ lim.space + 40 := by exact_mod_cast ha
    have h1 : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    linarith
  refine ⟨haw, fun j hj => haw _ (by nlinarith [Nat.mul_le_mul_right n (show 2 + j ≤ 32 by omega)]),
    fun j hj => by unfold vb; nlinarith [Nat.mul_le_mul_right n (show j ≤ 26 by omega)],
    fun j hj => haw _ (by unfold lensB upB; omega),
    fun j hj => by unfold lensB upB; omega,
    fun j hj c hc => ?_, fun len hl => ?_⟩
  · have := haw (cb n K j + c + 30) (by unfold cb; nlinarith [Nat.mul_le_mul_right K (show j ≤ 7 by omega)])
    push_cast at this; exact this
  · have : (len : ℤ) ≤ n := by exact_mod_cast hl
    nlinarith

set_option maxHeartbeats 1000000 in
theorem nl2_run (P : Program)
    (lim : Limits) (d d0 n K b p q : ℕ) (S : Setup n) (m : ℕ → ℤ) (C : ℕ) (w : Fin n → ℕ)
    (z : ℤ) (t : ℕ) (σ : State)
    (hok : Ok lim n K b p q d0) (hSb : S.b = b) (hθ : S.θ < 2 * bigM n)
    (hsp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space)
    (hsm : StructMem m n K S p q) (htm : TablesMem m n K b S (gam p q))
    (hC1 : 1 ≤ C) (hnl : 2 * C < K) (hinv : InvW S (gam p q) m w) (ht : t ≤ n)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h6 : σ.loc 6 = z) (h7 : σ.loc 7 = t)
    (h8 : σ.loc 8 = (ysize S C w : ℤ))
    (h9 : σ.loc 9 = Loc S C w w) (h10 : σ.loc 10 = 0)
    (h11 : σ.loc 11 = idxOf S (gam p q) (recList S (2 * C)) w)
    (h12 : σ.loc 12 = idxOf S (gam p q) (recList S (2 * C + 1)) w)
    (h13 : σ.loc 13 = dU S C (2 * C)) (h14 : σ.loc 14 = dR S C (2 * C) w)
    (h15 : σ.loc 15 = dU S C (2 * C + 1)) (h16 : σ.loc 16 = dR S C (2 * C + 1) w)
    (h25 : σ.loc 25 = ((2 * C : ℕ) : ℤ))
    (hm : σ.mem = m) :
    Ends lim P d stmtNL2 σ (250 * (n + 1) + 300) (fun σ' =>
      (∀ a, a ≠ cb n K 7 + 2 * C → a ≠ cb n K 7 + 2 * C + 1 → σ'.mem a = m a) ∧
      ((σ'.loc 0 = 1 ∧ GoodM S (gam p q) K C w z t σ'.mem) ∨
       (σ'.loc 0 = 0 ∧ ¬ Good S (gam p q) C w z t))) := by
  set γ := gam p q with hγ
  have hK := hok.hK
  have hM := F3.bigM_pos n
  have hMn := F3.bigM_ge n
  have hCK : C < K := by omega
  have hcell : IsCell n C := ⟨hC1, by omega⟩
  have hnleaf : ¬ IsLeaf n C := by rw [leaf_iff C hcell]; omega
  have hwd := okW hok
  have hsS := okS hok
  obtain ⟨-, -, -, -, -, hcw, -⟩ := okB hok
  obtain ⟨hN1, hN2, hN3⟩ := pow4_ge n
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hq0 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hspw : (lim.space : ℤ) ≤ lim.word := by linarith
  have hw : ∀ g ∈ groups S, w g ∈ Dset S γ g := fun g hg => (hinv g hg).2.2
  have hdig : ∀ C', ∀ g ∈ recList S C', w g ∈ Dset S γ g := fun C' g hg =>
    hw g (recent_groups S C' g ((mem_recList S C' g).1 hg))
  unfold stmtNL2
  have hW0 : m (cb n K 5 + 2 * C) = (W S (2 * C) : ℤ) := hsm.wc _ (by omega) (by omega)
  have hW1 : m (cb n K 5 + (2 * C + 1)) = (W S (2 * C + 1) : ℤ) := hsm.wc _ (by omega) (by omega)
  obtain ⟨tA1, tA0, tA2, tAE⟩ := htm (2 * C) (by omega) (by omega)
  obtain ⟨tB1, tB0, tB2, tBE⟩ := htm (2 * C + 1) (by omega) (by omega)
  set tb0 := (m (cb n K 6 + 2 * C)).toNat with htb0
  set tb1 := (m (cb n K 6 + (2 * C + 1))).toNat with htb1
  have htb0z : m (cb n K 6 + 2 * C) = (tb0 : ℤ) := by omega
  have htb1z : m (cb n K 6 + (2 * C + 1)) = (tb1 : ℤ) := by omega
  set i0 := idxOf S γ (recList S (2 * C)) w with hi0
  set i1 := idxOf S γ (recList S (2 * C + 1)) w with hi1
  have hi0lt : i0 < nRows S γ (2 * C) := idxOf_lt' S γ w _ fun g hg => hdig _ g hg
  have hi1lt : i1 < nRows S γ (2 * C + 1) := idxOf_lt' S γ w _ fun g hg => hdig _ g hg
  have hWa := W_le S (2 * C)
  have hWb := W_le S (2 * C + 1)
  have hroom0 : tb0 + i0 * (W S (2 * C) + 1) + W S (2 * C) < tbl0 n K b + tableTotal S γ := by
    have : (i0 + 1) * (W S (2 * C) + 1) ≤ nRows S γ (2 * C) * (W S (2 * C) + 1) :=
      Nat.mul_le_mul_right _ hi0lt
    linarith [this, tA2]
  have hroom1 : tb1 + i1 * (W S (2 * C + 1) + 1) + W S (2 * C + 1) < tbl0 n K b + tableTotal S γ := by
    have : (i1 + 1) * (W S (2 * C + 1) + 1) ≤ nRows S γ (2 * C + 1) * (W S (2 * C + 1) + 1) :=
      Nat.mul_le_mul_right _ hi1lt
    linarith [this, tB2]
  have h2C : ((2 * C : ℕ) : ℤ) + 1 = ((2 * C + 1 : ℕ) : ℤ) := by push_cast; ring
  have hC0 : (0 : ℤ) ≤ (C : ℤ) := by positivity
  have h2Cw : 2 * (C : ℤ) + 1 ≤ lim.word := by
    have : 2 * C + 1 ≤ lim.space := by omega
    have : ((2 * C + 1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    push_cast at this; linarith
  have hW0z : (W S (2 * C) : ℤ) ≤ n := by exact_mod_cast hWa
  have hW1z : (W S (2 * C + 1) : ℤ) ≤ n := by exact_mod_cast hWb
  have hr0z : (tb0 : ℤ) + (i0 : ℤ) * ((W S (2 * C) : ℤ) + 1) + (W S (2 * C) : ℤ) + 1 ≤ lim.space := by
    have : tb0 + i0 * (W S (2 * C) + 1) + W S (2 * C) + 1 ≤ lim.space := by omega
    exact_mod_cast this
  have hr1z : (tb1 : ℤ) + (i1 : ℤ) * ((W S (2 * C + 1) : ℤ) + 1) + (W S (2 * C + 1) : ℤ) + 1
      ≤ lim.space := by
    have : tb1 + i1 * (W S (2 * C + 1) + 1) + W S (2 * C + 1) + 1 ≤ lim.space := by omega
    exact_mod_cast this
  have hi0z : (0 : ℤ) ≤ (i0 : ℤ) * ((W S (2 * C) : ℤ) + 1) := by positivity
  have hi1z : (0 : ℤ) ≤ (i1 : ℤ) * ((W S (2 * C + 1) : ℤ) + 1) := by positivity
  have htb0p : (0 : ℤ) ≤ (tb0 : ℤ) := by positivity
  have htb1p : (0 : ℤ) ≤ (tb1 : ℤ) := by positivity
  have hWa0 : (0 : ℤ) ≤ (W S (2 * C) : ℤ) := by positivity
  have hA0 : |(W S (2 * C) : ℤ) + 1| = (W S (2 * C) : ℤ) + 1 := abs_of_nonneg (by positivity)
  have hA1 : |(W S (2 * C + 1) : ℤ) + 1| = (W S (2 * C + 1) : ℤ) + 1 := abs_of_nonneg (by positivity)
  have hWb0 : (0 : ℤ) ≤ (W S (2 * C + 1) : ℤ) := by positivity
  refine setC n K 5 (v 25) ((2 * C : ℕ) : ℤ) (by simp [h0]) (by simp [h1]) trivial (by simp [h25])
    (by positivity) (by norm_num) (hcw 5 (by norm_num) _ (by omega)) (by simp <;> omega) ?_
  refine ldB (cb n K 5 + 2 * C) (by simp) (by unfold cb; omega)
    (by simp <;> omega) ?_
  refine setC n K 5 (v 25 +' k 1) ((2 * C + 1 : ℕ) : ℤ) (by simp [h0]) (by simp [h1])
    (by simp [h25, abs_le]; constructorm* _ ∧ _ <;> linarith) (by simp [h25]) (by positivity) (by norm_num)
    (hcw 5 (by norm_num) _ (by omega)) (by simp <;> omega) ?_
  refine ldB (cb n K 5 + (2 * C + 1)) (by simp) (by unfold cb; omega)
    (by simp <;> omega) ?_
  refine setC n K 6 (v 25) ((2 * C : ℕ) : ℤ) (by simp [h0]) (by simp [h1]) trivial (by simp [h25])
    (by positivity) (by norm_num) (hcw 6 (by norm_num) _ (by omega)) (by simp <;> omega) ?_
  refine ldB (cb n K 6 + 2 * C) (by simp) (by unfold cb; omega)
    (by simp <;> omega) ?_
  refine setV ((tb0 + i0 * (W S (2 * C) + 1) : ℕ) : ℤ)
    (by simp [hm, htb0z, hW0, h11, hA0, abs_le]; constructorm* _ ∧ _ <;> linarith)
    (by simp [hm, htb0z, hW0, h11]) (by simp <;> omega) ?_
  refine setC n K 6 (v 25 +' k 1) ((2 * C + 1 : ℕ) : ℤ) (by simp [h0]) (by simp [h1])
    (by simp [h25, abs_le]; constructorm* _ ∧ _ <;> linarith) (by simp [h25]) (by positivity) (by norm_num)
    (hcw 6 (by norm_num) _ (by omega)) (by simp <;> omega) ?_
  refine ldB (cb n K 6 + (2 * C + 1)) (by simp) (by unfold cb; omega)
    (by simp <;> omega) ?_
  refine setV ((tb1 + i1 * (W S (2 * C + 1) + 1) : ℕ) : ℤ)
    (by simp [hm, htb1z, hW1, h12, hA1, abs_le]; constructorm* _ ∧ _ <;> linarith)
    (by simp [hm, htb1z, hW1, h12]) (by simp <;> omega) ?_

  set a0 := tb0 + i0 * (W S (2 * C) + 1) with ha0
  set a1 := tb1 + i1 * (W S (2 * C + 1) + 1) with ha1
  have hbd : ∀ C', IsBoundary S γ C' w := fun C' g hg => hw g (recent_groups S C' g hg)
  have he0 : ∀ j ≤ W S (2 * C), m (a0 + j) = enc (F S γ (2 * C) w j) := fun j hj =>
    tAE w (hbd _) j hj
  have he1 : ∀ j ≤ W S (2 * C + 1), m (a1 + j) = enc (F S γ (2 * C + 1) w j) := fun j hj =>
    tBE w (hbd _) j hj
  obtain ⟨blo, bhi⟩ := Loc_bound S C w fun g hg => by
    rcases Finset.mem_union.1 hg with h | h
    · exact mem_Dset_le S γ g _ (hw g (own_groups S C g h))
    · exact mem_Dset_le S γ g _ (hw g (recent_groups S C g h))
  refine Ends.mono (tailN_run lim P d _ n K z t (ysize S C w) (Loc S C w w) (dU S C (2 * C))
    (dR S C (2 * C) w) (dU S C (2 * C + 1)) (dR S C (2 * C + 1) w) (W S (2 * C)) (W S (2 * C + 1))
    a0 a1 (2 * C)
    (by simp [h0]) (by simp [h1]) (by simp [h6]) (by simp [h7]) (by simp [h8]) (by simp [h9])
    (by simp [h10]) (by simp [h13]) (by simp [h14]) (by simp [h15]) (by simp [h16])
    (by simp [hm, hW0]) (by simp [hm, hW1]) (by simp) (by simp) (by simp [h25])
    hwd ⟨by positivity, by exact_mod_cast ht⟩ (ysize_bound S γ C w hw) hWa hWb ⟨blo, bhi⟩
    (dU_bound S C _) (dR_bound S γ C _ w hw) (dU_bound S C _) (dR_bound S γ C _ w hw)
    (by omega) (by omega)
    (fun j hj => by simp only [State.setv_mem, hm]; rw [he0 j hj]; exact enc_bounds S γ _ w j (hbd _))
    (fun j hj => by simp only [State.setv_mem, hm]; rw [he1 j hj]; exact enc_bounds S γ _ w j (hbd _))
    (by unfold cb; omega)) (by simp <;> omega) ?_
  rintro σ' ⟨hfr, hres⟩
  simp only [State.setv_mem, hm] at hfr hres
  refine ⟨fun a ha1' ha2' => hfr a ha1' ha2', ?_⟩
  rcases hres with ⟨hf1, j, t1, hj, hC, hs0, hs1⟩ | ⟨hf0, hno⟩
  · left
    refine ⟨hf1, ?_⟩
    unfold GoodM; rw [if_neg hnleaf]
    exact ⟨j, t1, hs0, hs1, (cnd_iff S γ C w hw m z t a0 a1 he0 he1 j t1 hj).1 hC⟩
  · right
    refine ⟨hf0, ?_⟩
    unfold Good; rw [if_neg hnleaf]
    rintro ⟨t0, t1, hg⟩
    exact hno t0 hg.1 t1 ((cnd_iff S γ C w hw m z t a0 a1 he0 he1 t0 t1 hg.1).2 hg)
end IntervalMaxCutEPTAS.Impl.F6
end


