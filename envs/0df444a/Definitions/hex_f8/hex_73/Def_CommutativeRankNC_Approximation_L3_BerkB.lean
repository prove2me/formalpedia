-- Prove2me | Definitions.hex_f8.hex_73.Def_CommutativeRankNC_Approximation_L3_BerkB
-- name    : CommutativeRankNC_Approximation_L3_BerkB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:27:04.555252+00:00
-- url     : https://prove2.me/theorems/f873a2b0-9933-59b3-9db6-7fcfbf328d45
-- title:
--   Berkowitz circuit block: correctness, depth and size
-- statement:
--   Correctness of the Berkowitz block: every output coefficient $d\le s$ is congruent modulo $2^W$ to the coefficient of $X^d$ in $\det(I-XA)$, and the nonzero flags are $[\,c_d \bmod 2^W\neq 0\,]$; the depth is at most $D+64(G+1)(G+L+1)$ with $s\le2^G$, $W\le2^L$; and polynomial size bounds hold.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_c2.hex_51.Def_CommutativeRankNC_Approximation_L3_BerkA
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Berk
open Blk CS PowerSeries
section m4
variable {P : Prog} {x : List Bool} {self : ℕ} {top : List (ℕ × Block)} {R t : ℕ}
  {pfx : List ℕ} {sE GE LE WE : E} {X : E → E → E → E → BRef} {s G L W : ℕ}
  (hs : ∀ σ, sE.eval x.length σ = s) (hG : ∀ σ, GE.eval x.length σ = G)
  (hL : ∀ σ, LE.eval x.length σ = L) (hW : ∀ σ, WE.eval x.length σ = W)
  (env : SubEnv P x.length self top R t pfx (berk t sE GE LE WE X))
  {xb : ℕ → ℕ → ℕ → ℕ → Bool}
  (hX : ∀ (ctx2 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E),
      eu.eval x.length (padN R (pfx ++ rest)) < s → ev.eval x.length (padN R (pfx ++ rest)) < s →
      ep.eval x.length (padN R (pfx ++ rest)) < 2 → eb.eval x.length (padN R (pfx ++ rest)) < W →
      ROk P x.length self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refV P x self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) =
        xb (eu.eval x.length (padN R (pfx ++ rest))) (ev.eval x.length (padN R (pfx ++ rest)))
          (ep.eval x.length (padN R (pfx ++ rest))) (eb.eval x.length (padN R (pfx ++ rest))))
  (hsG : s ≤ 2 ^ G) (hWL : W ≤ 2 ^ L) (A : Matrix (Fin s) (Fin s) ℤ)
  (hA : ∀ u v : Fin s, (csv (xb u v) W : ℤ) ≡ A u v [ZMOD 2 ^ W])
include hs hG hL hW env hX hsG hWL hA in
theorem pm0_val (k d : ℕ) (hk : k < 2 ^ G) (hd : d ≤ s) :
    ((csv (fun p b => vl P x self R pfx [5, 0, 1, k, d, p, b]) W : ℕ) : ZMod (2 ^ W)) =
      ((coeff d (fq A k) : ℤ) : ZMod (2 ^ W)) := by
  have hlen := SubEnv.len env
  rcases Nat.eq_zero_or_pos W with hW0 | hW0
  · subst hW0; exact @Subsingleton.elim (ZMod 1) _ _ _
  obtain ⟨ctx, hgood, e⟩ := envPM env 0 k d (by simp [E.eval, hG]) (by simp [E.eval, hG, hk])
    (by simp [E.eval, hs]; omega)
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have hv := fun p b (hp : p < 2) (hb : b < W) =>
    LeafEnv.hval e x rfl [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
  rw [coeff_fq]
  by_cases hks : k < s
  · rw [dif_pos hks, qcoef]
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · rcases Nat.lt_succ_iff.1 hd2 |> Nat.le_one_iff_eq_zero_or_eq_one.1 with rfl | rfl
      · 
        rw [csv_congr _ (fun p b => decide (p = 0 ∧ b = 0) && true) W, csv_unit W hW0]
        · simp
        intro p hp b hb
        unfold vl
        rw [hv p b hp hb]
        · simp only [pmBody, bv, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen, hs,
            List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
            Nat.zero_lt_one]
          by_cases h1 : p = 0 <;> by_cases h2 : b = 0 <;> simp [h1, h2] <;> omega
        · simp only [pmBody, BOk, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen, hs,
            List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
            Nat.zero_lt_one, ite_self]
      · 
        have hr := fun p b (hp : p < 2) (hb : b < W) =>
          ref_ok P x self ctx R t pfx [5, 0, 1, k, 1, p, b] _ hlen hc [3]
            [.v (t + 3), .c 1, .c 1, .c 0, .add (.c 8) (.v (t + 5)), .v (t + 6)]
            [3, k, 1, 1, 0, 8 + p, b]
            (by simp only [berk, walk, walkL, ng1Leaf, csSum, List.map, E.eval,
                  getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
                  List.getD_cons_zero])
            (inrNG1 (fun σ => hs σ) hG hW env k p b hks hp hb) (by simp [lexS])
        rw [csv_congr _ (fun p b => vl P x self R pfx [3, k, 1, 1, 0, 8 + p, b]) W,
          ng1_val hs hG hL hW env hX A hA k hks]
        · simp [An, hks]
        intro p hp b hb
        unfold vl
        rw [hv p b hp hb]
        · simp only [pmBody, bv, cpy, E.eval, getD_padN_add R t pfx _ hlen, hs,
            List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
            Nat.zero_lt_one, Bool.or_self, Nat.one_lt_two]
          exact (hr p b hp hb).2
        · simp only [pmBody, BOk, cpy, E.eval, getD_padN_add R t pfx _ hlen, hs,
            List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
            Nat.zero_lt_one, Nat.one_lt_two]
          exact ⟨(hr p b hp hb).1, (hr p b hp hb).1⟩
    · 
      have hd2' : d - 2 < s := by omega
      have hr := fun p b (hp : p < 2) (hb : b < W) =>
        ref_ok P x self ctx R t pfx [5, 0, 1, k, d, p, b] _ hlen hc [4]
          [.v (t + 3), .sub (.v (t + 4)) (.c 2), .c 1, .c 1, .c 0, .add (.c 8) (.v (t + 5)), .v (t + 6)]
          [4, k, d - 2, 1, 1, 0, 8 + p, b]
          (by simp only [berk, walk, walkL, loop2, ng2Leaf, csSum, List.map, E.eval,
                getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
                List.getD_cons_zero])
          (inrNG2 (fun σ => hs σ) hG hW env k (d - 2) p b hks hd2' hp hb) (by simp [lexS])
      rw [csv_congr _ (fun p b => vl P x self R pfx [4, k, d - 2, 1, 1, 0, 8 + p, b]) W,
        ng2_val hs hG hL hW env hX hsG hWL A hA k (d - 2) hks hd2']
      · rw [if_neg (by omega), if_neg (by omega)]
      intro p hp b hb
      have n1 : ¬ d < 1 := by omega
      have n2 : ¬ d < 2 := by omega
      unfold vl
      rw [hv p b hp hb]
      · simp only [pmBody, bv, cpy, E.eval, getD_padN_add R t pfx _ hlen, hs,
          List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
          Nat.zero_lt_one, Bool.or_self, n1, n2]
        exact (hr p b hp hb).2
      · simp only [pmBody, BOk, cpy, E.eval, getD_padN_add R t pfx _ hlen, hs,
          List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
          Nat.zero_lt_one, n1, n2]
        exact ⟨(hr p b hp hb).1, (hr p b hp hb).1⟩
  · rw [dif_neg hks]
    rw [csv_congr _ (fun p b => decide (p = 0 ∧ b = 0) && decide (d = 0)) W, csv_unit W hW0]
    · by_cases hd0 : d = 0 <;> simp [hd0]
    intro p hp b hb
    unfold vl
    rw [hv p b hp hb]
    · simp only [pmBody, bv, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen, hs,
        List.getD_cons_succ, List.getD_cons_zero, hks, if_false, Nat.lt_irrefl, if_true,
        Nat.zero_lt_one]
      by_cases h1 : p = 0 <;> by_cases h2 : b = 0 <;> by_cases h3 : d = 0 <;> simp [h1, h2, h3] <;> omega
    · simp only [pmBody, BOk, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen, hs,
        List.getD_cons_succ, List.getD_cons_zero, hks, if_false, Nat.lt_irrefl, if_true,
        Nat.zero_lt_one, ite_self]
include hs hG hL hW env hX in
theorem pmS_bit (g k d p b : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ G) (hk : k < 2 ^ G) (hd : d ≤ s)
    (hp : p < 2) (hb : b < W) :
    vl P x self R pfx [5, g, 1, k, d, p, b] =
      vl P x self R pfx [5, g, 0, k, d, G + 2 + L, 1, 0, 8 + p, b] := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envPM env g k d (by simp [E.eval, hG]; omega) (by simp [E.eval, hG, hk])
    (by simp [E.eval, hs]; omega)
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have hv := LeafEnv.hval e x rfl [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
  have hr := ref_ok P x self ctx R t pfx [5, g, 1, k, d, p, b] _ hlen hc [5, 0]
    [.v (t + 1), .v (t + 3), .v (t + 4), hQ GE LE, .c 1, .c 0, .add (.c 8) (.v (t + 5)), .v (t + 6)]
    [5, g, 0, k, d, G + 2 + L, 1, 0, 8 + p, b]
    (by simp only [berk, polyBlk, loop2, walk, walkL, ppLeaf, csSum, List.map, E.eval, hQ, dotH, hL,
          hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
        simp only [List.cons.injEq, and_true, true_and]; omega)
    (inrPP hs hG hL hW env g k d p b hg hk hd hp hb) (by simp [lexS])
  have ng : ¬ g < 1 := by omega
  unfold vl
  rw [hv]
  · simp only [pmBody, bv, cpy, E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ,
      List.getD_cons_zero, ng, if_false, Bool.or_self]
    exact hr.2
  · simp only [pmBody, BOk, cpy, E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ,
      List.getD_cons_zero, ng, if_false]
    exact ⟨hr.1, hr.1⟩
include hs hG hL hW env hX hsG hWL in
theorem pp_val (g k d : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ G) (hk : k < 2 ^ (G - g)) (hd : d ≤ s)
    (IH : ∀ k' d', k' < 2 ^ (G - (g - 1)) → d' ≤ s →
      ((csv (fun p b => vl P x self R pfx [5, g - 1, 1, k', d', p, b]) W : ℕ) : ZMod (2 ^ W)) =
        ((coeff d' (pnode A (g - 1) k') : ℤ) : ZMod (2 ^ W))) :
    ((csv (fun p b => vl P x self R pfx [5, g, 0, k, d, G + 2 + L, 1, 0, 8 + p, b]) W : ℕ) :
      ZMod (2 ^ W)) = ((coeff d (pnode A g k) : ℤ) : ZMod (2 ^ W)) := by
  have hlen := SubEnv.len env
  have hGg : 2 ^ (G - (g - 1)) = 2 * 2 ^ (G - g) := by
    rw [← pow_succ']; congr 1; omega
  have hkG : 2 * k + 1 < 2 ^ G := by
    have : 2 ^ (G - (g - 1)) ≤ 2 ^ G := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨ctx, hgood, e⟩ := envPP env g k d (by simp [E.eval, hG]; omega)
    (by simp [E.eval, hG]; have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.sub_le G g); omega)
    (by simp [E.eval, hs]; omega)
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have key := csDot_val P x self ctx R (t + 5) (pfx ++ [5, g, 0, k, d]) (.add GE (.c 1)) LE WE _ _ _
    (G + 1) L W (fun σ => by simp [E.eval, hG]) hL hW hWL e
    (fun e' p j => vl P x self R pfx [5, g - 1, 1, 2 * k, e', p, j])
    (fun e' q j => vl P x self R pfx [5, g - 1, 1, 2 * k + 1, d - e', q, j])
    (fun e' => decide (e' ≤ d))
    (by
      intro s' k' p b _ _ _ _
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, leE, eval_dotI,
        E.eval, hL, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero]
      split_ifs <;> simp_all <;> omega)
    (by
      intro s' k' p b _ _ hp hb hkb hm
      simp only [decide_eq_true_eq] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine ref_ok P x self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrPM (fun σ => hs σ) hG hW env (g - 1) (2 * k) (k' / (2 * 2 ^ L)) p (k' % 2 ^ L) (by omega)
          (by omega) (by omega) hp (by omega)) ?_
      · simp only [rPM, berk, polyBlk, loop2, walk, walkL, pmLeaf, List.map, E.eval, dotI, dotJ,
          hL, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
      · simp [lexS]; omega)
    (by
      intro s' k' p b _ _ hp hb hkb hm
      simp only [decide_eq_true_eq] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine ref_ok P x self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrPM (fun σ => hs σ) hG hW env (g - 1) (2 * k + 1) (d - k' / (2 * 2 ^ L)) (k' / 2 ^ L % 2)
          (b - k' % 2 ^ L) (by omega) hkG (le_trans (Nat.sub_le _ _) hd) (Nat.mod_lt _ (by omega))
          (by omega)) ?_
      · simp only [rPM, berk, polyBlk, loop2, walk, walkL, pmLeaf, List.map, E.eval, dotI, dotJ, dotQ,
          hL, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
      · simp [lexS]; omega)
  rw [modEq_iff_zmod] at key
  have e1 : (fun p b => val P x self (padN R ((pfx ++ [5, g, 0, k, d]) ++
      csSumOut (G + 1 + 1 + L) p b))) =
      (fun p b => vl P x self R pfx [5, g, 0, k, d, G + 2 + L, 1, 0, 8 + p, b]) := by
    funext p b; simp only [vl, csSumOut, List.append_assoc, List.cons_append, List.nil_append]
  rw [e1] at key
  push_cast at key
  rw [key]
  have hrw : ∀ j ∈ Finset.range (2 ^ (G + 1)),
      (if decide (j ≤ d) = true then
        ((csv (fun p j' => vl P x self R pfx [5, g - 1, 1, 2 * k, j, p, j']) W : ℕ) : ZMod (2 ^ W)) *
        ((csv (fun q j' => vl P x self R pfx [5, g - 1, 1, 2 * k + 1, d - j, q, j']) W : ℕ) :
          ZMod (2 ^ W)) else 0) =
      (if j < d + 1 then ((coeff j (pnode A (g - 1) (2 * k)) *
          coeff (d - j) (pnode A (g - 1) (2 * k + 1)) : ℤ) : ZMod (2 ^ W)) else 0) := by
    intro j _
    by_cases hj : j ≤ d
    · rw [if_pos (by simpa using hj), if_pos (by omega), IH _ _ (by omega) (by omega),
        IH _ _ (by omega) (by omega)]
      push_cast; ring
    · rw [if_neg (by simpa using hj), if_neg (by omega)]
  have hd2 : d + 1 ≤ 2 ^ (G + 1) := by rw [pow_succ]; omega
  rw [Finset.sum_congr rfl hrw, sum_range_mask _ _ hd2, ← Int.cast_sum, ← coeff_mul_range,
    ← pnode_succ, Nat.sub_add_cancel hg1]
include hs hG hL hW env hX hsG hWL hA in
theorem pm_val : ∀ g ≤ G, ∀ k d, k < 2 ^ (G - g) → d ≤ s →
    ((csv (fun p b => vl P x self R pfx [5, g, 1, k, d, p, b]) W : ℕ) : ZMod (2 ^ W)) =
      ((coeff d (pnode A g k) : ℤ) : ZMod (2 ^ W)) := by
  intro g
  induction g with
  | zero =>
    intro _ k d hk hd
    rw [pnode_zero]
    exact pm0_val hs hG hL hW env hX hsG hWL A hA k d (by simpa using hk) hd
  | succ g ih =>
    intro hg k d hk hd
    have hkG : k < 2 ^ G := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    rw [csv_congr _ _ W (fun p hp b hb =>
      pmS_bit hs hG hL hW env hX (g + 1) k d p b (by omega) hg hkG hd hp hb)]
    exact pp_val hs hG hL hW env hX hsG hWL A (g + 1) k d (by omega) hg hk hd
      (fun k' d' h1 h2 => ih (by omega) k' d' (by simpa using h1) h2)
include hs hG hL hW env hX hsG hWL hA in
theorem coef_val (d : ℕ) (hd : d ≤ s) :
    (csv (fun p b => val P x self (padN R (pfx ++ coefIdx G d p b))) W : ℤ) ≡
      A.charpolyRev.coeff d [ZMOD 2 ^ W] := by
  rw [modEq_iff_zmod]
  have := pm_val hs hG hL hW env hX hsG hWL A hA G le_rfl 0 d (by simp) hd
  rw [pnode_top A G hsG, ← charpolyRev_coeff_prod] at this
  push_cast
  exact this
include hs hG hL hW env hX hsG hWL hA in
theorem nz_val (hW0 : 0 < W) (d : ℕ) (hd : d ≤ s) :
    val P x self (padN R (pfx ++ nzIdx L W d)) = decide (A.charpolyRev.coeff d % 2 ^ W ≠ 0) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envBIN env d (by simp [E.eval, hs]; omega)
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have key := csBin_val P x self ctx R (t + 2) (pfx ++ [6, d]) LE WE _ L W hL hW hWL e
    (fun p i => vl P x self R pfx [5, G, 1, 0, d, p, i])
    (by
      intro g i p _ hi hp
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ref_ok P x self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrPM (fun σ => hs σ) hG hW env G 0 d p i le_rfl (by positivity) hd hp hi) ?_
      · simp only [rPM, berk, polyBlk, loop2, walk, walkL, pmLeaf, List.map, E.eval, hG,
          getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
      · simp [lexS])
  have h2 := key.2.1 hW0
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
  rw [nzIdx, h2]
  have hcv := coef_val hs hG hL hW env hX hsG hWL A hA d hd
  simp only [coefIdx] at hcv
  have hmod : ((csv (fun p i => vl P x self R pfx [5, G, 1, 0, d, p, i]) W % 2 ^ W : ℕ) : ℤ) =
      A.charpolyRev.coeff d % 2 ^ W := by
    push_cast
    exact hcv
  congr 1
  apply propext
  rw [← hmod]
  constructor
  · intro h h'; exact h (by exact_mod_cast h')
  · intro h h'; exact h (by rw [h']; rfl)
end m4
theorem berk_val_proof (P : Prog) (x : List Bool) (self : ℕ) (top : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef) (s G L W : ℕ)
    (hs : ∀ σ, sE.eval x.length σ = s) (hG : ∀ σ, GE.eval x.length σ = G)
    (hL : ∀ σ, LE.eval x.length σ = L) (hW : ∀ σ, WE.eval x.length σ = W)
    (hsG : s ≤ 2 ^ G) (hWL : W ≤ 2 ^ L)
    (env : SubEnv P x.length self top R t pfx (berk t sE GE LE WE X))
    (A : Matrix (Fin s) (Fin s) ℤ) (xb : ℕ → ℕ → ℕ → ℕ → Bool)
    (hX : ∀ (ctx2 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E),
      eu.eval x.length (padN R (pfx ++ rest)) < s → ev.eval x.length (padN R (pfx ++ rest)) < s →
      ep.eval x.length (padN R (pfx ++ rest)) < 2 → eb.eval x.length (padN R (pfx ++ rest)) < W →
      ROk P x.length self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refV P x self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) =
        xb (eu.eval x.length (padN R (pfx ++ rest))) (ev.eval x.length (padN R (pfx ++ rest)))
          (ep.eval x.length (padN R (pfx ++ rest))) (eb.eval x.length (padN R (pfx ++ rest))))
    (hA : ∀ u v : Fin s, (csv (xb u v) W : ℤ) ≡ A u v [ZMOD 2 ^ W]) :
    (∀ d ≤ s, (csv (fun p b => val P x self (padN R (pfx ++ coefIdx G d p b))) W : ℤ) ≡
      A.charpolyRev.coeff d [ZMOD 2 ^ W]) ∧
    (0 < W → ∀ d ≤ s, val P x self (padN R (pfx ++ nzIdx L W d)) =
      decide (A.charpolyRev.coeff d % 2 ^ W ≠ 0)) :=
  ⟨fun d hd => coef_val hs hG hL hW env hX hsG hWL A hA d hd,
   fun hW0 d hd => nz_val hs hG hL hW env hX hsG hWL A hA hW0 d hd⟩
end Berk
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Berk
open Blk CS
theorem berk_val (P : Prog) (x : List Bool) (self : ℕ) (top : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef) (s G L W : ℕ)
    (hs : ∀ σ, sE.eval x.length σ = s) (hG : ∀ σ, GE.eval x.length σ = G)
    (hL : ∀ σ, LE.eval x.length σ = L) (hW : ∀ σ, WE.eval x.length σ = W)
    (hsG : s ≤ 2 ^ G) (hWL : W ≤ 2 ^ L)
    (env : SubEnv P x.length self top R t pfx (berk t sE GE LE WE X))
    (A : Matrix (Fin s) (Fin s) ℤ) (xb : ℕ → ℕ → ℕ → ℕ → Bool)
    (hX : ∀ (ctx2 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E),
      eu.eval x.length (padN R (pfx ++ rest)) < s → ev.eval x.length (padN R (pfx ++ rest)) < s →
      ep.eval x.length (padN R (pfx ++ rest)) < 2 → eb.eval x.length (padN R (pfx ++ rest)) < W →
      ROk P x.length self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refV P x self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) =
        xb (eu.eval x.length (padN R (pfx ++ rest))) (ev.eval x.length (padN R (pfx ++ rest)))
          (ep.eval x.length (padN R (pfx ++ rest))) (eb.eval x.length (padN R (pfx ++ rest))))
    (hA : ∀ u v : Fin s, (csv (xb u v) W : ℤ) ≡ A u v [ZMOD 2 ^ W]) :
    (∀ d ≤ s, (csv (fun p b => val P x self (padN R (pfx ++ coefIdx G d p b))) W : ℤ) ≡
      A.charpolyRev.coeff d [ZMOD 2 ^ W]) ∧
    (0 < W → ∀ d ≤ s, val P x self (padN R (pfx ++ nzIdx L W d)) =
      decide (A.charpolyRev.coeff d % 2 ^ W ≠ 0))  :=
  @CommutativeRankNC.Approximation.UC.Berk.berk_val_proof P x self top R t pfx sE GE LE WE X s G L W hs hG hL hW hsG hWL env A xb hX hA
end CommutativeRankNC.Approximation.UC.Berk
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Berk
open Blk CS
section d5
variable {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ}
  {pfx : List ℕ} {sE GE LE WE : E} {X : E → E → E → E → BRef} {s G L W : ℕ}
  (hs : ∀ σ, sE.eval N σ = s) (hG : ∀ σ, GE.eval N σ = G)
  (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W)
  (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) {D : ℕ}
  (hX : ∀ (ctx2 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E),
      eu.eval N (padN R (pfx ++ rest)) < s → ev.eval N (padN R (pfx ++ rest)) < s →
      ep.eval N (padN R (pfx ++ rest)) < 2 → eb.eval N (padN R (pfx ++ rest)) < W →
      ROk P N self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refD P N self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ≤ D)
  (hsG : s ≤ 2 ^ G) (hWL : W ≤ 2 ^ L)
def dp (P : Prog) (N self R : ℕ) (pfx rel : List ℕ) : ℕ := dep P N self (padN R (pfx ++ rel))
include hX in
theorem useXd (c3 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E)
    (hu : eu.eval N (padN R (pfx ++ rest)) < s) (hv : ev.eval N (padN R (pfx ++ rest)) < s)
    (hp : ep.eval N (padN R (pfx ++ rest)) < 2) (hb : eb.eval N (padN R (pfx ++ rest)) < W) :
    ROk P N self (top ++ (t, berk t sE GE LE WE X) :: c3) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refD P N self (top ++ (t, berk t sE GE LE WE X) :: c3) R (padN R (pfx ++ rest)) (X eu ev ep eb) ≤ D :=
  hX _ rest eu ev ep eb hu hv hp hb
theorem refD_le_of (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) (tg : List ℕ)
    (htg : (walk Bk p d).map (E.eval N (padN R (pfx ++ rest))) = tg)
    (hin : List.Forall₂ (· < ·) (padN R (pfx ++ tg)) ((declAt P self).dimsN N))
    (hlex : lexS tg rest) (B : ℕ) (hB : dep P N self (padN R (pfx ++ tg)) ≤ B) :
    ROk P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) ∧
      refD P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) ≤ B := by
  have := ref_dep P N self ctx R t pfx rest Bk hlen hc p d tg htg hin hlex
  exact ⟨this.1, this.2 ▸ hB⟩
include hs hG hL hW env hX in
theorem mx0_dep (i l u w p b : ℕ) (hi : i < s) (hl : l < s) (hu : u < s) (hw : w < s)
    (hp : p < 2) (hb : b < W) :
    dp P N self R pfx [0, 0, 1, i, l, u, w, p, b] ≤ D + 1 := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envMX env 0 i l u w (by simp [E.eval, hG]) (by simp [hs, hi])
    (by simp [hs, hl]) (by simp [hs, hu]) (by simp [hs, hw])
  obtain ⟨c3, rfl⟩ := hgood
  have hv := LeafEnv.hdep e [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
  have hXp := hX ((t, berk t sE GE LE WE X) :: c3) [0, 0, 1, i, l, u, w, p, b] (.v (t + 5)) (.v (t + 6)) (.v (t + 7)) (.v (t + 8))
    (by simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; exact hu)
    (by simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; exact hw)
    (by simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; exact hp)
    (by simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; exact hb)
  have hXd := hXp.2
  unfold dp
  refine le_trans (hv ?_) ?_
  · simp only [mxBody, BOk, cpy, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen,
      List.getD_cons_succ, List.getD_cons_zero, Nat.zero_lt_one, if_true]
    split_ifs <;> first | trivial | exact ⟨hXp.1, hXp.1⟩
  · simp only [mxBody, bd, cpy, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen,
      List.getD_cons_succ, List.getD_cons_zero, Nat.zero_lt_one, if_true]
    split_ifs <;> first | omega | (simp only [max_self]; omega)
include hs hG hL hW env hX in
theorem mxS_dep (g i l u w p b : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ G) (hi : i < s) (hl : l < s)
    (hu : u < s) (hw : w < s) (hp : p < 2) (hb : b < W) (B : ℕ)
    (hB : dp P N self R pfx [0, g, 0, i, l, u, w, G + 1 + L, 1, 0, 8 + p, b] ≤ B) :
    dp P N self R pfx [0, g, 1, i, l, u, w, p, b] ≤ B + 1 := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envMX env g i l u w (by simp [E.eval, hG]; omega) (by simp [hs, hi])
    (by simp [hs, hl]) (by simp [hs, hu]) (by simp [hs, hw])
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have hv := LeafEnv.hdep e [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
  have hr := refD_le_of P N self ctx R t pfx [0, g, 1, i, l, u, w, p, b] _ hlen hc [0, 0]
    [.v (t + 1), .v (t + 3), .v (t + 4), .v (t + 5), .v (t + 6), hM GE LE, .c 1, .c 0,
      .add (.c 8) (.v (t + 7)), .v (t + 8)]
    [0, g, 0, i, l, u, w, G + 1 + L, 1, 0, 8 + p, b]
    (by simp only [berk, powBlk, loop4, walk, walkL, prdLeaf, csSum, List.map, E.eval, hM, dotH, hL,
          hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero])
    (inrPRD hs hG hL hW env _ _ _ _ _ _ _ hg hi hl hu hw hp hb) (by simp [lexS]) B hB
  have ng : ¬ g < 1 := by omega
  unfold dp
  refine le_trans (hv ?_) ?_
  · simp only [mxBody, BOk, cpy, E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ,
      List.getD_cons_zero, ng, if_false]
    exact ⟨hr.1, hr.1⟩
  · simp only [mxBody, bd, cpy, E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ,
      List.getD_cons_zero, ng, if_false, max_self]
    exact Nat.add_le_add_right hr.2 1
include hs hG hL hW env hX hWL in
theorem prd_dep (g i l u w : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ G) (hi : i < s) (hl : l < s) (hu : u < s)
    (hw : w < s) (B : ℕ)
    (IH : ∀ l u w p b, l < s → u < s → w < s → p < 2 → b < W →
      dp P N self R pfx [0, g - 1, 1, i, l, u, w, p, b] ≤ B) :
    ∀ p < 2, ∀ b < W, dp P N self R pfx [0, g, 0, i, l, u, w, G + 1 + L, 1, 0, 8 + p, b] ≤
      B + 1 + 12 * (G + 1 + L) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envPRD env g i l u w (by simp [E.eval, hG]; omega) (by simp [hs, hi])
    (by simp [hs, hl]) (by simp [hs, hu]) (by simp [hs, hw])
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have key := csDot_dep P N self ctx R (t + 7) (pfx ++ [0, g, 0, i, l, u, w]) GE LE WE _ _ _ G L W
    hG hL hW e B
    (by
      intro s' k p b _ _ hp hb hm hkb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, ltE, eval_dotI,
        E.eval, hL, hs, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero] at hm
      have hm' : k / (2 * 2 ^ L) < s := by by_contra h; simp [h] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine refD_le_of P N self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrMX hs hG hW env (g - 1) i ((l + 1) / 2) u (k / (2 * 2 ^ L)) p (k % 2 ^ L) (by omega) hi
          (by omega) hu hm' hp (by omega)) ?_ B
        (IH ((l + 1) / 2) u (k / (2 * 2 ^ L)) p (k % 2 ^ L) (by omega) hu hm' hp (by omega))
      · simp only [rMX, berk, powBlk, loop4, walk, walkL, mxLeaf, List.map, E.eval, dotI, dotJ, hL,
          getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
      · simp [lexS]; omega)
    (by
      intro s' k p b _ _ hp hb hm hkb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, ltE, eval_dotI,
        E.eval, hL, hs, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero] at hm
      have hm' : k / (2 * 2 ^ L) < s := by by_contra h; simp [h] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine refD_le_of P N self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrMX hs hG hW env (g - 1) i (l / 2) (k / (2 * 2 ^ L)) w (k / 2 ^ L % 2) (b - k % 2 ^ L)
          (by omega) hi (by omega) hm' hw (Nat.mod_lt _ (by omega)) (by omega)) ?_ B
        (IH (l / 2) (k / (2 * 2 ^ L)) w (k / 2 ^ L % 2) (b - k % 2 ^ L) (by omega) hm' hw
          (Nat.mod_lt _ (by omega)) (by omega))
      · simp only [rMX, berk, powBlk, loop4, walk, walkL, mxLeaf, List.map, E.eval, dotI, dotJ, dotQ,
          hL, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
      · simp [lexS]; omega)
  intro p hp b hb
  have := key p hp b hb
  simpa only [dp, csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
include hs hG hL hW env hX hWL in
theorem mx_dep : ∀ g ≤ G, ∀ i l u w p b, i < s → l < s → u < s → w < s → p < 2 → b < W →
    dp P N self R pfx [0, g, 1, i, l, u, w, p, b] ≤ D + 1 + g * (12 * (G + 1 + L) + 2) := by
  intro g
  induction g with
  | zero =>
    intro _ i l u w p b hi hl hu hw hp hb
    simpa using mx0_dep hs hG hL hW env hX i l u w p b hi hl hu hw hp hb
  | succ g ih =>
    intro hg i l u w p b hi hl hu hw hp hb
    have h1 := prd_dep hs hG hL hW env hX hWL (g + 1) i l u w (by omega) hg hi hl hu hw
      (D + 1 + g * (12 * (G + 1 + L) + 2))
      (fun l' u' w' p' b' h1 h2 h3 h4 h5 => ih (by omega) i l' u' w' p' b' hi h1 h2 h3 h4 h5) p hp b hb
    have h2 := mxS_dep hs hG hL hW env hX (g + 1) i l u w p b (by omega) hg hi hl hu hw hp hb _ h1
    calc _ ≤ _ := h2
      _ = D + 1 + (g + 1) * (12 * (G + 1 + L) + 2) := by ring
include hs hG hL hW env hX hWL in
theorem wv_dep (i l w : ℕ) (hi : i < s) (hl : l < s) (hw : w < s) :
    ∀ p < 2, ∀ b < W, dp P N self R pfx [1, i, l, w, G + 1 + L, 1, 0, 8 + p, b] ≤
      D + 1 + G * (12 * (G + 1 + L) + 2) + 1 + 12 * (G + 1 + L) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envWV env i l w (by simp [hs, hi]) (by simp [hs, hl]) (by simp [hs, hw])
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  obtain ⟨c3, hctx⟩ := hgood
  have key := csDot_dep P N self ctx R (t + 4) (pfx ++ [1, i, l, w]) GE LE WE _ _ _ G L W
    hG hL hW e (D + 1 + G * (12 * (G + 1 + L) + 2))
    (by
      intro s' k p b _ _ hp hb hm hkb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, mkR, andE, ltE, eval_dotI,
        E.eval, hL, hs, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero] at hm
      have hm' : k / (2 * 2 ^ L) < s := by by_contra h; simp [h] at hm
      have hσ : lv0 R (pfx ++ [1, i, l, w]) s' k p b =
          padN R (pfx ++ [1, i, l, w, 0, s', k, 8 + p, b]) := by simp [lv0]
      rw [hσ, hctx]
      have h := hX ((t, berk t sE GE LE WE X) :: c3) [1, i, l, w, 0, s', k, 8 + p, b]
        (.v (t + 1)) (dotI LE (.v (t + 4 + 2))) (.c p) (dotJ LE (.v (t + 4 + 2)))
        (by simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; exact hi)
        (by simp only [eval_dotI, E.eval, hL, Nat.add_assoc, Nat.reduceAdd,
              getD_padN_add R t pfx _ hlen]; exact hm')
        hp
        (by simp only [eval_dotJ, E.eval, hL, Nat.add_assoc, Nat.reduceAdd,
              getD_padN_add R t pfx _ hlen]; simp; omega)
      exact ⟨h.1, by omega⟩)
    (by
      intro s' k p b _ _ hp hb hm hkb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, mkR, andE, ltE, eval_dotI,
        E.eval, hL, hs, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero] at hm
      have hm' : k / (2 * 2 ^ L) < s := by by_contra h; simp [h] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine refD_le_of P N self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrMX hs hG hW env G i l (k / (2 * 2 ^ L)) w (k / 2 ^ L % 2) (b - k % 2 ^ L) le_rfl hi hl
          hm' hw (Nat.mod_lt _ (by omega)) (by omega)) ?_ _
        (mx_dep hs hG hL hW env hX hWL G le_rfl i l (k / (2 * 2 ^ L)) w (k / 2 ^ L % 2)
          (b - k % 2 ^ L) hi hl hm' hw (Nat.mod_lt _ (by omega)) (by omega))
      · simp only [rMX, berk, powBlk, loop4, walk, walkL, mxLeaf, List.map, E.eval, dotI, dotJ, dotQ,
          hL, hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
      · simp [lexS])
  intro p hp b hb
  have := key p hp b hb
  simpa only [dp, csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
include hs hG hL hW env hX hWL in
theorem tt_dep (i l : ℕ) (hi : i < s) (hl : l < s) :
    ∀ p < 2, ∀ b < W, dp P N self R pfx [2, i, l, G + 1 + L, 1, 0, 8 + p, b] ≤
      D + 1 + G * (12 * (G + 1 + L) + 2) + 1 + 12 * (G + 1 + L) + 1 + 12 * (G + 1 + L) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envTT env i l (by simp [hs, hi]) (by simp [hs, hl])
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  obtain ⟨c3, hctx⟩ := hgood
  have key := csDot_dep P N self ctx R (t + 3) (pfx ++ [2, i, l]) GE LE WE _ _ _ G L W
    hG hL hW e (D + 1 + G * (12 * (G + 1 + L) + 2) + 1 + 12 * (G + 1 + L))
    (by
      intro s' k p b _ _ hp hb hm hkb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, mkR, andE, ltE, eval_dotI,
        E.eval, hL, hs, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero] at hm
      have hm' : k / (2 * 2 ^ L) < s := by by_contra h; simp [h] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine refD_le_of P N self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrWV hs hG hL hW env i l (k / (2 * 2 ^ L)) p (k % 2 ^ L) hi hl hm' hp (by omega)) ?_ _
        (wv_dep hs hG hL hW env hX hWL i l (k / (2 * 2 ^ L)) hi hl hm' p hp (k % 2 ^ L) (by omega))
      · simp only [rWV, berk, loop3, walk, walkL, wvLeaf, csSum, List.map, E.eval, dotI, dotJ, hM,
          dotH, hL, hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
          List.getD_cons_succ, List.getD_cons_zero]
      · simp [lexS])
    (by
      intro s' k p b _ _ hp hb hm hkb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, mkR, andE, ltE, eval_dotI,
        E.eval, hL, hs, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero] at hm
      have hm' : k / (2 * 2 ^ L) < s := by by_contra h; simp [h] at hm
      have hσ : lv0 R (pfx ++ [2, i, l]) s' k p b = padN R (pfx ++ [2, i, l, 0, s', k, 8 + p, b]) := by
        simp [lv0]
      rw [hσ, hctx]
      have h := hX ((t, berk t sE GE LE WE X) :: c3) [2, i, l, 0, s', k, 8 + p, b]
        (dotI LE (.v (t + 3 + 2))) (.v (t + 1)) (dotQ LE (.v (t + 3 + 2)))
        (.sub (.v (t + 3 + 4)) (dotJ LE (.v (t + 3 + 2))))
        (by simp only [eval_dotI, E.eval, hL, Nat.add_assoc, Nat.reduceAdd,
              getD_padN_add R t pfx _ hlen]; exact hm')
        (by simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; exact hi)
        (by simp only [eval_dotQ, E.eval, hL, Nat.add_assoc, Nat.reduceAdd,
              getD_padN_add R t pfx _ hlen]; exact Nat.mod_lt _ (by omega))
        (by simp only [eval_dotJ, E.eval, hL, Nat.add_assoc, Nat.reduceAdd,
              getD_padN_add R t pfx _ hlen]; simp; omega)
      exact ⟨h.1, by omega⟩)
  intro p hp b hb
  have := key p hp b hb
  simpa only [dp, csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
include hs hG hL hW env hX in
theorem ng1_dep (i : ℕ) (hi : i < s) :
    ∀ p < 2, ∀ b < W, dp P N self R pfx [3, i, 1, 1, 0, 8 + p, b] ≤ D + 13 := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envNG1 env i (by simp [hs, hi])
  obtain ⟨c3, hctx⟩ := hgood
  have key := csNeg_dep P N self ctx R (t + 2) (pfx ++ [3, i]) WE _ W hW e D
    (by
      intro s' p b _ hp hb
      have hσ : lv0 R (pfx ++ [3, i]) s' 0 p b = padN R (pfx ++ [3, i, 0, s', 0, 8 + p, b]) := by
        simp [lv0]
      rw [hσ, hctx]
      exact hX ((t, berk t sE GE LE WE X) :: c3) _ _ _ _ _
        (by simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; exact hi)
        (by simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; exact hi) hp
        (by simp only [E.eval, Nat.add_assoc, Nat.reduceAdd]; rw [getD_padN_add R t pfx _ hlen]; exact hb))
  intro p hp b hb
  have := key p hp b hb
  simpa only [dp, csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
include hs hG hL hW env hX hWL in
theorem ng2_dep (i l : ℕ) (hi : i < s) (hl : l < s) :
    ∀ p < 2, ∀ b < W, dp P N self R pfx [4, i, l, 1, 1, 0, 8 + p, b] ≤
      D + 1 + G * (12 * (G + 1 + L) + 2) + 1 + 12 * (G + 1 + L) + 1 + 12 * (G + 1 + L) + 13 := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envNG2 env i l (by simp [hs, hi]) (by simp [hs, hl])
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have key := csNeg_dep P N self ctx R (t + 3) (pfx ++ [4, i, l]) WE _ W hW e _
    (by
      intro s' p b _ hp hb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine refD_le_of P N self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrTT hs hG hL hW env i l p b hi hl hp hb) ?_ _
        (tt_dep hs hG hL hW env hX hWL i l hi hl p hp b hb)
      · simp only [rTT, berk, loop2, walk, walkL, ttLeaf, csSum, List.map, E.eval, hM,
          dotH, hL, hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
          List.getD_cons_succ, List.getD_cons_zero]
      · simp [lexS])
  intro p hp b hb
  have := key p hp b hb
  simpa only [dp, csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
include hs hG hL hW env hX hWL in
theorem pm0_dep (k d p b : ℕ) (hk : k < 2 ^ G) (hd : d ≤ s) (hp : p < 2) (hb : b < W) :
    dp P N self R pfx [5, 0, 1, k, d, p, b] ≤
      D + 1 + G * (12 * (G + 1 + L) + 2) + 1 + 12 * (G + 1 + L) + 1 + 12 * (G + 1 + L) + 14 := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envPM env 0 k d (by simp [E.eval, hG]) (by simp [E.eval, hG, hk])
    (by simp [E.eval, hs]; omega)
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have hv := LeafEnv.hdep e [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
  unfold dp
  by_cases hks : k < s
  · rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · rcases Nat.lt_succ_iff.1 hd2 |> Nat.le_one_iff_eq_zero_or_eq_one.1 with rfl | rfl
      · refine le_trans (hv ?_) ?_
        · simp only [pmBody, BOk, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen, hs,
            List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
            Nat.zero_lt_one, ite_self]
        · simp only [pmBody, bd, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen, hs,
            List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
            Nat.zero_lt_one, ite_self]
          omega
      · have hr := refD_le_of P N self ctx R t pfx [5, 0, 1, k, 1, p, b] _ hlen hc [3]
            [.v (t + 3), .c 1, .c 1, .c 0, .add (.c 8) (.v (t + 5)), .v (t + 6)]
            [3, k, 1, 1, 0, 8 + p, b]
            (by simp only [berk, walk, walkL, ng1Leaf, csSum, List.map, E.eval,
                  getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
                  List.getD_cons_zero])
            (inrNG1 hs hG hW env k p b hks hp hb) (by simp [lexS]) _
            (ng1_dep hs hG hL hW env hX k hks p hp b hb)
        refine le_trans (hv ?_) ?_
        · simp only [pmBody, BOk, cpy, E.eval, getD_padN_add R t pfx _ hlen, hs,
            List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
            Nat.zero_lt_one, Nat.one_lt_two]
          exact ⟨hr.1, hr.1⟩
        · simp only [pmBody, bd, cpy, E.eval, getD_padN_add R t pfx _ hlen, hs,
            List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
            Nat.zero_lt_one, Nat.one_lt_two, max_self]
          have := hr.2; unfold rNG1; omega
    · have hd2' : d - 2 < s := by omega
      have hr := refD_le_of P N self ctx R t pfx [5, 0, 1, k, d, p, b] _ hlen hc [4]
          [.v (t + 3), .sub (.v (t + 4)) (.c 2), .c 1, .c 1, .c 0, .add (.c 8) (.v (t + 5)), .v (t + 6)]
          [4, k, d - 2, 1, 1, 0, 8 + p, b]
          (by simp only [berk, walk, walkL, loop2, ng2Leaf, csSum, List.map, E.eval,
                getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
                List.getD_cons_zero])
          (inrNG2 hs hG hW env k (d - 2) p b hks hd2' hp hb) (by simp [lexS]) _
          (ng2_dep hs hG hL hW env hX hWL k (d - 2) hks hd2' p hp b hb)
      have n1 : ¬ d < 1 := by omega
      have n2 : ¬ d < 2 := by omega
      refine le_trans (hv ?_) ?_
      · simp only [pmBody, BOk, cpy, E.eval, getD_padN_add R t pfx _ hlen, hs,
          List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
          Nat.zero_lt_one, n1, n2]
        exact ⟨hr.1, hr.1⟩
      · simp only [pmBody, bd, cpy, E.eval, getD_padN_add R t pfx _ hlen, hs,
          List.getD_cons_succ, List.getD_cons_zero, hks, if_true, Nat.lt_irrefl, if_false,
          Nat.zero_lt_one, n1, n2, max_self]
        have := hr.2; unfold rNG2; omega
  · refine le_trans (hv ?_) ?_
    · simp only [pmBody, BOk, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen, hs,
        List.getD_cons_succ, List.getD_cons_zero, hks, if_false, Nat.lt_irrefl, if_true,
        Nat.zero_lt_one, ite_self]
    · simp only [pmBody, bd, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen, hs,
        List.getD_cons_succ, List.getD_cons_zero, hks, if_false, Nat.lt_irrefl, if_true,
        Nat.zero_lt_one, ite_self]
      omega
include hs hG hL hW env hX in
theorem pmS_dep (g k d p b : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ G) (hk : k < 2 ^ G) (hd : d ≤ s)
    (hp : p < 2) (hb : b < W) (B : ℕ)
    (hB : dp P N self R pfx [5, g, 0, k, d, G + 2 + L, 1, 0, 8 + p, b] ≤ B) :
    dp P N self R pfx [5, g, 1, k, d, p, b] ≤ B + 1 := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envPM env g k d (by simp [E.eval, hG]; omega) (by simp [E.eval, hG, hk])
    (by simp [E.eval, hs]; omega)
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have hv := LeafEnv.hdep e [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
  have hr := refD_le_of P N self ctx R t pfx [5, g, 1, k, d, p, b] _ hlen hc [5, 0]
    [.v (t + 1), .v (t + 3), .v (t + 4), hQ GE LE, .c 1, .c 0, .add (.c 8) (.v (t + 5)), .v (t + 6)]
    [5, g, 0, k, d, G + 2 + L, 1, 0, 8 + p, b]
    (by simp only [berk, polyBlk, loop2, walk, walkL, ppLeaf, csSum, List.map, E.eval, hQ, dotH, hL,
          hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
        simp only [List.cons.injEq, and_true, true_and]; omega)
    (inrPP hs hG hL hW env g k d p b hg hk hd hp hb) (by simp [lexS]) B hB
  have ng : ¬ g < 1 := by omega
  unfold dp
  refine le_trans (hv ?_) ?_
  · simp only [pmBody, BOk, cpy, E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ,
      List.getD_cons_zero, ng, if_false]
    exact ⟨hr.1, hr.1⟩
  · simp only [pmBody, bd, cpy, E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ,
      List.getD_cons_zero, ng, if_false, max_self]
    exact Nat.add_le_add_right hr.2 1
include hs hG hL hW env hX hWL in
theorem pp_dep (g k d : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ G) (hk : k < 2 ^ (G - g)) (hd : d ≤ s) (B : ℕ)
    (IH : ∀ k' d' p b, k' < 2 ^ (G - (g - 1)) → d' ≤ s → p < 2 → b < W →
      dp P N self R pfx [5, g - 1, 1, k', d', p, b] ≤ B) :
    ∀ p < 2, ∀ b < W, dp P N self R pfx [5, g, 0, k, d, G + 2 + L, 1, 0, 8 + p, b] ≤
      B + 1 + 12 * (G + 1 + 1 + L) := by
  have hlen := SubEnv.len env
  have hGg : 2 ^ (G - (g - 1)) = 2 * 2 ^ (G - g) := by
    rw [← pow_succ']; congr 1; omega
  have hkG : 2 * k + 1 < 2 ^ G := by
    have : 2 ^ (G - (g - 1)) ≤ 2 ^ G := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨ctx, hgood, e⟩ := envPP env g k d (by simp [E.eval, hG]; omega)
    (by simp [E.eval, hG]; have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.sub_le G g); omega)
    (by simp [E.eval, hs]; omega)
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have key := csDot_dep P N self ctx R (t + 5) (pfx ++ [5, g, 0, k, d]) (.add GE (.c 1)) LE WE _ _ _
    (G + 1) L W (fun σ => by simp [E.eval, hG]) hL hW e B
    (by
      intro s' k' p b _ _ hp hb hm hkb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, leE, eval_dotI,
        E.eval, hL, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero] at hm
      have hm' : k' / (2 * 2 ^ L) ≤ d := by by_contra h; simp [show d < k' / (2 * 2 ^ L) by omega] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine refD_le_of P N self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrPM hs hG hW env (g - 1) (2 * k) (k' / (2 * 2 ^ L)) p (k' % 2 ^ L) (by omega)
          (by omega) (by omega) hp (by omega)) ?_ B
        (IH (2 * k) (k' / (2 * 2 ^ L)) p (k' % 2 ^ L) (by omega) (by omega) hp (by omega))
      · simp only [rPM, berk, polyBlk, loop2, walk, walkL, pmLeaf, List.map, E.eval, dotI, dotJ,
          hL, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
      · simp [lexS]; omega)
    (by
      intro s' k' p b _ _ hp hb hm hkb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, leE, eval_dotI,
        E.eval, hL, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine refD_le_of P N self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrPM hs hG hW env (g - 1) (2 * k + 1) (d - k' / (2 * 2 ^ L)) (k' / 2 ^ L % 2)
          (b - k' % 2 ^ L) (by omega) hkG (le_trans (Nat.sub_le _ _) hd) (Nat.mod_lt _ (by omega))
          (by omega)) ?_ B
        (IH (2 * k + 1) (d - k' / (2 * 2 ^ L)) (k' / 2 ^ L % 2) (b - k' % 2 ^ L) (by omega)
          (le_trans (Nat.sub_le _ _) hd) (Nat.mod_lt _ (by omega)) (by omega))
      · simp only [rPM, berk, polyBlk, loop2, walk, walkL, pmLeaf, List.map, E.eval, dotI, dotJ, dotQ,
          hL, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
      · simp [lexS]; omega)
  intro p hp b hb
  have := key p hp b hb
  simp only [dp, csSumOut, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
  exact this
include hs hG hL hW env hX hWL in
theorem pm_dep : ∀ g ≤ G, ∀ k d p b, k < 2 ^ (G - g) → d ≤ s → p < 2 → b < W →
    dp P N self R pfx [5, g, 1, k, d, p, b] ≤
      D + 1 + G * (12 * (G + 1 + L) + 2) + 1 + 12 * (G + 1 + L) + 1 + 12 * (G + 1 + L) + 14 +
        g * (12 * (G + 2 + L) + 2) := by
  intro g
  induction g with
  | zero =>
    intro _ k d p b hk hd hp hb
    simpa using pm0_dep hs hG hL hW env hX hWL k d p b (by simpa using hk) hd hp hb
  | succ g ih =>
    intro hg k d p b hk hd hp hb
    have hkG : k < 2 ^ G := lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
    have h1 := pp_dep hs hG hL hW env hX hWL (g + 1) k d (by omega) hg hk hd _
      (fun k' d' p' b' h1 h2 h3 h4 => ih (by omega) k' d' p' b' (by simpa using h1) h2 h3 h4) p hp b hb
    have h2 := pmS_dep hs hG hL hW env hX (g + 1) k d p b (by omega) hg hkG hd hp hb _ h1
    calc _ ≤ _ := h2
      _ = _ := by ring
end d5
theorem dep_arith (D G L : ℕ) :
    D + 1 + G * (12 * (G + 1 + L) + 2) + 1 + 12 * (G + 1 + L) + 1 + 12 * (G + 1 + L) + 14 +
        G * (12 * (G + 2 + L) + 2) + 3 * L + 10 ≤ D + 64 * (G + 1) * (G + L + 1) := by
  nlinarith [Nat.zero_le (G * L), Nat.zero_le (G * G)]
theorem berk_dep_proof (P : Prog) (N self : ℕ) (top : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef) (s G L W : ℕ)
    (hs : ∀ σ, sE.eval N σ = s) (hG : ∀ σ, GE.eval N σ = G)
    (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W)
    (hsG : s ≤ 2 ^ G) (hWL : W ≤ 2 ^ L)
    (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (D : ℕ)
    (hX : ∀ (ctx2 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E),
      eu.eval N (padN R (pfx ++ rest)) < s → ev.eval N (padN R (pfx ++ rest)) < s →
      ep.eval N (padN R (pfx ++ rest)) < 2 → eb.eval N (padN R (pfx ++ rest)) < W →
      ROk P N self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refD P N self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ≤ D) :
    (∀ d ≤ s, ∀ p < 2, ∀ b < W,
      dep P N self (padN R (pfx ++ coefIdx G d p b)) ≤ D + 64 * (G + 1) * (G + L + 1)) ∧
    (0 < W → ∀ d ≤ s,
      dep P N self (padN R (pfx ++ nzIdx L W d)) ≤ D + 64 * (G + 1) * (G + L + 1)) := by
  have hpm := pm_dep hs hG hL hW env hX hWL G le_rfl 0
  have ha := dep_arith D G L
  refine ⟨fun d hd p hp b hb => ?_, fun hW0 d hd => ?_⟩
  · have := hpm d p b (by simp) hd hp hb
    simp only [dp] at this
    rw [coefIdx]; omega
  · have hlen := SubEnv.len env
    obtain ⟨ctx, hgood, e⟩ := envBIN env d (by simp [E.eval, hs]; omega)
    have hc := ctxFind_good (SubEnv.topLt env) hgood
    have key := csBin_dep P N self ctx R (t + 2) (pfx ++ [6, d]) LE WE _ L W hL hW hWL e _
      (by
        intro g i p _ hi hp
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        refine refD_le_of P N self ctx R t pfx _ _ hlen hc _ _ _ ?_
          (inrPM hs hG hW env G 0 d p i le_rfl (by positivity) hd hp hi) ?_ _
          (hpm d p i (by simp) hd hp hi)
        · simp only [rPM, berk, polyBlk, loop2, walk, walkL, pmLeaf, List.map, E.eval, hG,
            getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
            List.getD_cons_zero]
        · simp [lexS])
    have h2 := key.2.1 hW0
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    rw [nzIdx]; omega
theorem berk_inr_proof (P : Prog) (N self : ℕ) (top : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef) (s G L W : ℕ)
    (hs : ∀ σ, sE.eval N σ = s) (hG : ∀ σ, GE.eval N σ = G)
    (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W)
    (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) :
    (∀ d ≤ s, ∀ p < 2, ∀ b < W,
      List.Forall₂ (· < ·) (padN R (pfx ++ coefIdx G d p b)) ((declAt P self).dimsN N)) ∧
    (0 < W → ∀ d ≤ s,
      List.Forall₂ (· < ·) (padN R (pfx ++ nzIdx L W d)) ((declAt P self).dimsN N)) := by
  refine ⟨fun d hd p hp b hb => ?_, fun hW0 d hd => ?_⟩
  · rw [coefIdx]; exact inrPM hs hG hW env G 0 d p b le_rfl (by positivity) hd hp hb
  · rw [nzIdx]; exact inrNZ (hs := hs) (hG := hG) (hW := hW) (hL := hL) (env := env) d hd hW0
end Berk
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Berk
open Blk CS
theorem berk_dep (P : Prog) (N self : ℕ) (top : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef) (s G L W : ℕ)
    (hs : ∀ σ, sE.eval N σ = s) (hG : ∀ σ, GE.eval N σ = G)
    (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W)
    (hsG : s ≤ 2 ^ G) (hWL : W ≤ 2 ^ L)
    (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (D : ℕ)
    (hX : ∀ (ctx2 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E),
      eu.eval N (padN R (pfx ++ rest)) < s → ev.eval N (padN R (pfx ++ rest)) < s →
      ep.eval N (padN R (pfx ++ rest)) < 2 → eb.eval N (padN R (pfx ++ rest)) < W →
      ROk P N self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refD P N self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ≤ D) :
    (∀ d ≤ s, ∀ p < 2, ∀ b < W,
      dep P N self (padN R (pfx ++ coefIdx G d p b)) ≤ D + 64 * (G + 1) * (G + L + 1)) ∧
    (0 < W → ∀ d ≤ s,
      dep P N self (padN R (pfx ++ nzIdx L W d)) ≤ D + 64 * (G + 1) * (G + L + 1))  :=
  @CommutativeRankNC.Approximation.UC.Berk.berk_dep_proof P N self top R t pfx sE GE LE WE X s G L W hs hG hL hW hsG hWL env D hX
theorem berk_inr (P : Prog) (N self : ℕ) (top : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef) (s G L W : ℕ)
    (hs : ∀ σ, sE.eval N σ = s) (hG : ∀ σ, GE.eval N σ = G)
    (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W)
    (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) :
    (∀ d ≤ s, ∀ p < 2, ∀ b < W,
      List.Forall₂ (· < ·) (padN R (pfx ++ coefIdx G d p b)) ((declAt P self).dimsN N)) ∧
    (0 < W → ∀ d ≤ s,
      List.Forall₂ (· < ·) (padN R (pfx ++ nzIdx L W d)) ((declAt P self).dimsN N))  :=
  @CommutativeRankNC.Approximation.UC.Berk.berk_inr_proof P N self top R t pfx sE GE LE WE X s G L W hs hG hL hW env
end CommutativeRankNC.Approximation.UC.Berk
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Berk
open Blk CS
@[simp] theorem cmax_loc (a : ℕ) (p : List ℕ) (d : List E) :
    BRef.cmax (.loc a p d) = p.foldr max 0 := rfl
theorem exprs_loc (a : ℕ) (p : List ℕ) (d : List E) :
    BRef.exprs (.loc a p d) = d := rfl
theorem cmax_csSum (t : ℕ) (hE WE : E) (S : E → E → E → BBody) (C : ℕ)
    (h : ∀ p, BBody.cmax (S (.v (t + 2)) (.c p) (.v (t + 4))) ≤ C) :
    cmax (csSum t hE WE S) ≤ C := by
  have h0 := h 0; have h1 := h 1
  simp [csSum, cmax, csSumBody, faBody, BBody.cmax, cpy]
  omega
theorem cmax_dotS (LW : E) (mk : E → E) (X Y : E → E → E → BRef) (k p b : E) (C : ℕ)
    (hX : ∀ a b c, BRef.cmax (X a b c) ≤ C) (hY : ∀ a b c, BRef.cmax (Y a b c) ≤ C) :
    BBody.cmax (dotS LW mk X Y k p b) ≤ C := by
  simp [dotS, BBody.cmax, hX, hY]
theorem cmax_csBin (t : ℕ) (LE WE : E) (X : E → E → BRef) (C : ℕ)
    (h : ∀ p i, BRef.cmax (X p i) ≤ C) :
    cmax (csBin t LE WE X) ≤ C := by
  simp [csBin, cmax, csBinBody, BBody.cmax, cpy, h]
theorem berk_cmax_proof (t : ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef) (cX : ℕ)
    (hX : ∀ eu ev ep eb, BRef.cmax (X eu ev ep eb) ≤ cX) :
    cmax (berk t sE GE LE WE X) ≤ max 7 cX := by
  have hX' : ∀ eu ev ep eb, BRef.cmax (X eu ev ep eb) ≤ max 7 cX :=
    fun eu ev ep eb => le_trans (hX eu ev ep eb) (le_max_right _ _)
  have h7 : ∀ n, n ≤ 7 → n ≤ max 7 cX := fun n hn => le_trans hn (le_max_left _ _)
  have hPRD := cmax_csSum (t + 7) (hM GE LE) WE _ (max 7 cX) fun p =>
    cmax_dotS LE (fun w => ltE w sE)
      (fun w p b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
        (.div (.add (.v (t + 4)) (.c 1)) (.c 2)) (.v (t + 5)) w p b)
      (fun w q b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
        (.div (.v (t + 4)) (.c 2)) w (.v (t + 6)) q b) _ _ _ _ (fun a b c => h7 _ (by simp [rMX, cmax_loc]))
      (fun a b c => h7 _ (by simp [rMX, cmax_loc]))
  have hWV := cmax_csSum (t + 4) (hM GE LE) WE _ (max 7 cX) fun p =>
    cmax_dotS LE (mkR sE (.v (t + 1)))
      (fun u p b => X (.v (t + 1)) u p b)
      (fun u q b => rMX t GE (.v (t + 1)) (.v (t + 2)) u (.v (t + 3)) q b) _ _ _ _ (fun a b c => hX' _ _ _ _)
      (fun a b c => h7 _ (by simp [rMX, cmax_loc]))
  have hTT := cmax_csSum (t + 3) (hM GE LE) WE _ (max 7 cX) fun p =>
    cmax_dotS LE (mkR sE (.v (t + 1)))
      (fun w p b => rWV t GE LE (.v (t + 1)) (.v (t + 2)) w p b)
      (fun w q b => X w (.v (t + 1)) q b) _ _ _ _ (fun a b c => h7 _ (by simp [rWV, cmax_loc]))
      (fun a b c => hX' _ _ _ _)
  have hNG1 := cmax_csSum (t + 2) (.c 1) WE (negS (fun p b => X (.v (t + 1)) (.v (t + 1)) p b))
    (max 7 cX) fun p => by simp [negS, BBody.cmax, bconst, hX']
  have hNG2 := cmax_csSum (t + 3) (.c 1) WE (negS (fun p b => rTT t GE LE (.v (t + 1)) (.v (t + 2)) p b))
    (max 7 cX) fun p => by simp [negS, BBody.cmax, bconst, rTT, cmax_loc]
  have hPP := cmax_csSum (t + 5) (hQ GE LE) WE _ (max 7 cX) fun p =>
    cmax_dotS LE (fun e => leE e (.v (t + 4)))
      (fun e p b => rPM t (.sub (.v (t + 1)) (.c 1)) (.mul (.c 2) (.v (t + 3))) e p b)
      (fun e q b => rPM t (.sub (.v (t + 1)) (.c 1)) (.add (.mul (.c 2) (.v (t + 3))) (.c 1))
        (.sub (.v (t + 4)) e) q b) _ _ _ _ (fun a b c => h7 _ (by simp [rPM, cmax_loc]))
      (fun a b c => h7 _ (by simp [rPM, cmax_loc]))
  have hBIN := cmax_csBin (t + 2) LE WE (fun p i => rPM t GE (.c 0) (.v (t + 1)) p i) (max 7 cX)
    (fun p i => h7 _ (by simp [rPM, cmax_loc]))
  have hMX : BBody.cmax (mxBody t GE LE X) ≤ max 7 cX := by
    simp [mxBody, BBody.cmax, bconst, cpy, rPRD, hX']
  have hPM : BBody.cmax (pmBody t sE GE LE) ≤ max 7 cX := by
    simp [pmBody, BBody.cmax, bconst, cpy, rPP, rNG1, rNG2, cmax_loc]
  simp only [berk, powBlk, polyBlk, loop2, loop3, loop4, prdLeaf, wvLeaf, ttLeaf, ng1Leaf, ng2Leaf,
    ppLeaf, binLeaf, mxLeaf, pmLeaf, cmax, cmaxL, List.length] at *
  simp only [max_le_iff, hPRD, hMX, hWV, hTT, hNG1, hNG2, hPP, hPM, hBIN, true_and]
  exact ⟨h7 _ (by norm_num), ⟨h7 _ (by norm_num), Nat.zero_le _⟩, ⟨h7 _ (by norm_num), Nat.zero_le _⟩,
    Nat.zero_le _⟩
theorem berk_dimExprs_maxv_proof (N B : ℕ) (t : ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef)
    (s G L : ℕ) (hs : sE.eval N [] = s) (hG : GE.eval N [] = G) (hL : LE.eval N [] = L)
    (hB : 10 < B) (hsB : s + 1 < B) (h2 : 2 ^ (G + 2 + L) < B)
    (hsm : sE.maxv N [] < B) (hGm : GE.maxv N [] < B) (hLm : LE.maxv N [] < B)
    (hWm : WE.maxv N [] < B) :
    ∀ e ∈ dimExprs (berk t sE GE LE WE X), e.maxv N [] < B := by
  have hn := Nat.lt_two_pow_self (n := G + 2 + L)
  have hGL : 2 ^ (G + 1 + L) ≤ 2 ^ (G + 2 + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hG2 : 2 ^ G ≤ 2 ^ (G + 2 + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL2 : 4 * 2 ^ L ≤ 2 ^ (G + 2 + L) := by
    rw [show G + 2 + L = G + (L + 2) by omega, pow_add, pow_add]
    have : 2 ^ L * 2 ^ 2 ≤ 2 ^ G * (2 ^ L * 2 ^ 2) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hLL := Nat.lt_two_pow_self (n := L)
  have e1 : 2 ^ (G + (1 + L)) ≤ 2 ^ (G + 2 + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ (G + 1 + (1 + L)) = 2 ^ (G + 2 + L) := by congr 1; omega
  have hA : ∀ e ∈ csSumDims (hM GE LE) WE, e.maxv N [] < B := by
    simp only [csSumDims, hM, dotH, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, E.maxv, E.eval, hG, hL, max_lt_iff]
    omega
  have hQd : ∀ e ∈ csSumDims (hQ GE LE) WE, e.maxv N [] < B := by
    simp only [csSumDims, hQ, dotH, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, E.maxv, E.eval, hG, hL, max_lt_iff]
    omega
  have hC : ∀ e ∈ csSumDims (.c 1) WE, e.maxv N [] < B :=
    csSum_dims_maxv N B (.c 1) WE 1 rfl hB (by simp [E.maxv]; omega) (by omega) hWm
  have hD : ∀ e ∈ csDims WE, e.maxv N [] < B := by
    simp [csDims, E.maxv]; omega
  have hE : ∀ e ∈ csBinDims LE WE, e.maxv N [] < B :=
    csBin_dims_maxv N B LE WE L hL hB hLm (by omega) hWm
  have h1 : (E.add GE (.c 1)).maxv N [] < B := by simp [E.maxv, E.eval, hG]; omega
  have h3 : (E.pow2 GE).maxv N [] < B := by simp [E.maxv, E.eval, hG]; omega
  have h4 : (E.add sE (.c 1)).maxv N [] < B := by simp [E.maxv, E.eval, hs]; omega
  simp only [berk, powBlk, polyBlk, loop2, loop3, loop4, prdLeaf, wvLeaf, ttLeaf, ng1Leaf, ng2Leaf,
    ppLeaf, binLeaf, mxLeaf, pmLeaf, csSum, csBin, dimExprs, dimExprsL, List.forall_mem_append,
    List.forall_mem_cons, List.append_nil]
  simp only [hA, hQd, hC, hD, hE, h1, h3, h4, hsm, implies_true, and_true, true_and]
  exact ⟨⟨hA, hD⟩, hA, hA, hC, hC, ⟨hQd, hD⟩, hE⟩
section ex
variable {N B : ℕ} {σ : List ℕ} (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B)
include hσ hB
theorem getD_lt (j : ℕ) : σ.getD j 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases h : σ[j]? with
  | none => simp; omega
  | some a => simpa using hσ a (List.mem_of_getElem? h)
omit hσ hB in
theorem dotS_bd (LW : E) (L : ℕ) (hL : LW.eval N σ = L) (hLm : LW.maxv N σ < B) (hP : 2 ^ L < B)
    (mk : E → E) (X Y : E → E → E → BRef) (k p b : E) (hk : k.maxv N σ < 2 * B + 2)
    (hb : b.maxv N σ < 2 * B + 2)
    (hmk : (dotI LW k).maxv N σ < 2 * B + 2 → (mk (dotI LW k)).maxv N σ < 2 * B + 2)
    (hX : (dotI LW k).maxv N σ < 2 * B + 2 → (dotJ LW k).maxv N σ < 2 * B + 2 →
      ∀ e ∈ BRef.exprs (X (dotI LW k) p (dotJ LW k)), e.maxv N σ < 2 * B + 2)
    (hY : (dotI LW k).maxv N σ < 2 * B + 2 → (dotQ LW k).maxv N σ < 2 * B + 2 →
      (E.sub b (dotJ LW k)).maxv N σ < 2 * B + 2 →
      ∀ e ∈ BRef.exprs (Y (dotI LW k) (dotQ LW k) (.sub b (dotJ LW k))), e.maxv N σ < 2 * B + 2) :
    ∀ e ∈ BBody.exprs (dotS LW mk X Y k p b), e.maxv N σ < 2 * B + 2 := by
  have hI : (dotI LW k).maxv N σ < 2 * B + 2 := by
    simp only [dotI, E.maxv, E.eval, hL, max_lt_iff]; omega
  have hJ : (dotJ LW k).maxv N σ < 2 * B + 2 := by
    simp only [dotJ, E.maxv, hL, max_lt_iff]; omega
  have hQ' : (dotQ LW k).maxv N σ < 2 * B + 2 := by
    simp only [dotQ, E.maxv, E.eval, hL, max_lt_iff]; omega
  have hS : (E.sub b (dotJ LW k)).maxv N σ < 2 * B + 2 := by
    simp only [E.maxv, max_lt_iff]; omega
  have h1 := hmk hI
  have h2 := hX hI hJ
  have h3 := hY hI hQ' hS
  simp only [dotS, BBody.exprs, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.append_nil]
  exact ⟨by simp only [E.maxv]; omega, h1, hb, hJ, trivial, h2, h3⟩
end ex
theorem body_of_leaf {d dims : List E} {b body : BBody} {q : List ℕ}
    (h : leafAt (.leaf d b) q = some (dims, body)) : body = b := by
  cases q <;> simp [leafAt] at h; exact h.2.symm
theorem berk_exprs_maxv_proof (N B : ℕ) (σ : List ℕ) (t : ℕ) (sE GE LE WE : E)
    (X : E → E → E → E → BRef) (s G L : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hs : ∀ σ', sE.eval N σ' = s) (hG : ∀ σ', GE.eval N σ' = G)
    (hL : ∀ σ', LE.eval N σ' = L)
    (hB : 10 < B) (hsB : s + 1 < B) (h2 : 2 ^ (G + 2 + L) < B)
    (hsm : sE.maxv N σ < B) (hGm : GE.maxv N σ < B) (hLm : LE.maxv N σ < B)
    (hWm : WE.maxv N σ < B)
    (hXe : ∀ eu ev ep eb : E, (∀ e ∈ [eu, ev, ep, eb], e.maxv N σ < 2 * B + 2) →
      ∀ e ∈ BRef.exprs (X eu ev ep eb), e.maxv N σ < 2 * B + 2) :
    ∀ q dims body, leafAt (berk t sE GE LE WE X) q = some (dims, body) →
      ∀ e ∈ BBody.exprs body, e.maxv N σ < 2 * B + 2 := by
  have hX4 : ∀ a b c d : E, a.maxv N σ < 2 * B + 2 → b.maxv N σ < 2 * B + 2 →
      c.maxv N σ < 2 * B + 2 → d.maxv N σ < 2 * B + 2 →
      ∀ e ∈ BRef.exprs (X a b c d), e.maxv N σ < 2 * B + 2 := by
    intro a b c d ha hb hc hd
    exact hXe a b c d (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]; exact ⟨ha, hb, hc, hd⟩)
  have g := getD_lt hσ hB
  have bv : ∀ j, (E.v j).maxv N σ < 2 * B + 2 := fun j => by
    have := g j; simp only [E.maxv]; omega
  have bc : ∀ p, p < 2 → (E.c p).maxv N σ < 2 * B + 2 := fun p hp => by simp only [E.maxv]; omega
  have g1 := g (t + 1); have g2 := g (t + 2); have g3 := g (t + 3); have g4 := g (t + 4)
  have g5 := g (t + 5); have g6 := g (t + 6); have g7 := g (t + 7); have g8 := g (t + 8)
  have := g (t + 2 + 2); have := g (t + 2 + 4); have := g (t + 3 + 2); have := g (t + 3 + 4)
  have := g (t + 4 + 2); have := g (t + 4 + 4); have := g (t + 5 + 2); have := g (t + 5 + 4)
  have := g (t + 7 + 2); have := g (t + 7 + 4)
  have hn := Nat.lt_two_pow_self (n := G + 2 + L)
  have hLL := Nat.lt_two_pow_self (n := L)
  have hL4 : 4 * 2 ^ L ≤ 2 ^ (G + 2 + L) := by
    rw [show G + 2 + L = G + (L + 2) by omega, pow_add, pow_add]
    have : 2 ^ L * 2 ^ 2 ≤ 2 ^ G * (2 ^ L * 2 ^ 2) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hGL : 2 ^ (G + 1 + L) ≤ 2 ^ (G + 2 + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMe : (hM GE LE).eval N σ = G + 1 + L := by simp only [hM, dotH, E.eval, hG, hL]; omega
  have hMm : (hM GE LE).maxv N σ < B := by
    simp only [hM, dotH, E.maxv, E.eval, hG, hL, max_lt_iff]; omega
  have hQe : (hQ GE LE).eval N σ = G + 2 + L := by simp only [hQ, dotH, E.eval, hG, hL]; omega
  have hQm : (hQ GE LE).maxv N σ < B := by
    simp only [hQ, dotH, E.maxv, E.eval, hG, hL, max_lt_iff]; omega
  have hPL : 2 ^ L < B := by omega
  have bPRD := csSum_exprs_maxv N B σ (t + 7) (hM GE LE) _ (G + 1 + L) hσ hB hMe hMm (by omega)
    (fun p hp => dotS_bd LE L (hL σ) hLm hPL (fun w => ltE w sE)
      (fun w p b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
        (.div (.add (.v (t + 4)) (.c 1)) (.c 2)) (.v (t + 5)) w p b)
      (fun w q b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
        (.div (.v (t + 4)) (.c 2)) w (.v (t + 6)) q b) _ _ _ (bv _) (bv _)
      (fun hI => by simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hJ => by have := bc p hp; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hQ' hS => by simp only [E.maxv, max_lt_iff] at hS; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega))
  have bWV := csSum_exprs_maxv N B σ (t + 4) (hM GE LE) _ (G + 1 + L) hσ hB hMe hMm (by omega)
    (fun p hp => dotS_bd LE L (hL σ) hLm hPL (mkR sE (.v (t + 1)))
      (fun u p b => X (.v (t + 1)) u p b)
      (fun u q b => rMX t GE (.v (t + 1)) (.v (t + 2)) u (.v (t + 3)) q b) _ _ _ (bv _) (bv _)
      (fun hI => by simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hJ => hX4 _ _ _ _ (bv _) hI (bc p hp) hJ)
      (fun hI hQ' hS => by simp only [E.maxv, max_lt_iff] at hS; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega))
  have bTT := csSum_exprs_maxv N B σ (t + 3) (hM GE LE) _ (G + 1 + L) hσ hB hMe hMm (by omega)
    (fun p hp => dotS_bd LE L (hL σ) hLm hPL (mkR sE (.v (t + 1)))
      (fun w p b => rWV t GE LE (.v (t + 1)) (.v (t + 2)) w p b)
      (fun w q b => X w (.v (t + 1)) q b) _ _ _ (bv _) (bv _)
      (fun hI => by simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hJ => by have := bc p hp; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hQ' hS => hX4 _ _ _ _ hI (bv _) hQ' hS))
  have bPP := csSum_exprs_maxv N B σ (t + 5) (hQ GE LE) _ (G + 2 + L) hσ hB hQe hQm h2
    (fun p hp => dotS_bd LE L (hL σ) hLm hPL (fun e => leE e (.v (t + 4)))
      (fun e p b => rPM t (.sub (.v (t + 1)) (.c 1)) (.mul (.c 2) (.v (t + 3))) e p b)
      (fun e q b => rPM t (.sub (.v (t + 1)) (.c 1)) (.add (.mul (.c 2) (.v (t + 3))) (.c 1))
        (.sub (.v (t + 4)) e) q b) _ _ _ (bv _) (bv _)
      (fun hI => by simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hJ => by have := bc p hp; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
      (fun hI hQ' hS => by simp only [E.maxv, max_lt_iff] at hS; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega))
  have bNG1 := csSum_exprs_maxv N B σ (t + 2) (.c 1) (negS (fun p b => X (.v (t + 1)) (.v (t + 1)) p b))
    1 hσ hB rfl (by simp only [E.maxv]; omega) (by omega)
    (fun p hp => by
      have hx := hX4 (.v (t + 1)) (.v (t + 1)) (.c p) (.v (t + 2 + 4)) (bv _) (bv _) (bc p hp) (bv _)
      simp only [negS, hx, BBody.exprs, bconst, List.forall_mem_cons, List.forall_mem_append,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
        E.maxv, max_lt_iff]
      simp only [eq_true hx, true_and, and_true]; omega)
  have bNG2 := csSum_exprs_maxv N B σ (t + 3) (.c 1)
    (negS (fun p b => rTT t GE LE (.v (t + 1)) (.v (t + 2)) p b))
    1 hσ hB rfl (by simp only [E.maxv]; omega) (by omega)
    (fun p hp => by have := bc p hp; simp only [negS, rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
  have bBIN := csBin_exprs_maxv N B σ (t + 2) LE WE (fun p i => rPM t GE (.c 0) (.v (t + 1)) p i) L
    hσ hB (hL σ) hLm (by omega) hWm
    (fun p hp => by have := bc p hp; simp only [rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]; omega)
  have bMX : ∀ e ∈ BBody.exprs (mxBody t GE LE X), e.maxv N σ < 2 * B + 2 := by
    have hx := hX4 (.v (t + 5)) (.v (t + 6)) (.v (t + 7)) (.v (t + 8)) (bv _) (bv _) (bv _) (bv _)
    simp only [mxBody, hx, rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]
    simp only [eq_true hx, true_and, and_true]; omega
  have bPM : ∀ e ∈ BBody.exprs (pmBody t sE GE LE), e.maxv N σ < 2 * B + 2 := by
    simp only [pmBody, rMX, rPRD, rWV, rTT, rNG1, rNG2, rPM, rPP, hM, hQ, dotH, ltE, leE, andE, eqE, mkR,
          bconst, cpy, exprs_loc, BBody.exprs, List.forall_mem_cons, List.forall_mem_append,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and, List.append_nil,
          E.maxv, E.eval, hG, hL, hs, max_lt_iff]
    omega
  intro q dims body hq
  rcases q with _ | ⟨c, q⟩
  · simp [berk, leafAt] at hq
  rcases c with _ | _ | _ | _ | _ | _ | _ | c
  · rcases q with _ | ⟨c, q⟩
    · simp [berk, leafAt, leafAtL, powBlk] at hq
    rcases c with _ | _ | c
    · simp only [berk, leafAt, leafAtL, powBlk, loop4, prdLeaf, csSum] at hq
      rw [body_of_leaf hq]; exact bPRD
    · simp only [berk, leafAt, leafAtL, powBlk, loop4, mxLeaf] at hq
      rw [body_of_leaf hq]; exact bMX
    · simp [berk, leafAt, leafAtL, powBlk] at hq
  · simp only [berk, leafAt, leafAtL, loop3, wvLeaf, csSum] at hq
    rw [body_of_leaf hq]; exact bWV
  · simp only [berk, leafAt, leafAtL, loop2, ttLeaf, csSum] at hq
    rw [body_of_leaf hq]; exact bTT
  · simp only [berk, leafAt, leafAtL, ng1Leaf, csSum] at hq
    rw [body_of_leaf hq]; exact bNG1
  · simp only [berk, leafAt, leafAtL, loop2, ng2Leaf, csSum] at hq
    rw [body_of_leaf hq]; exact bNG2
  · rcases q with _ | ⟨c, q⟩
    · simp [berk, leafAt, leafAtL, polyBlk] at hq
    rcases c with _ | _ | c
    · simp only [berk, leafAt, leafAtL, polyBlk, loop2, ppLeaf, csSum] at hq
      rw [body_of_leaf hq]; exact bPP
    · simp only [berk, leafAt, leafAtL, polyBlk, loop2, pmLeaf] at hq
      rw [body_of_leaf hq]; exact bPM
    · simp [berk, leafAt, leafAtL, polyBlk] at hq
  · simp only [berk, leafAt, leafAtL, binLeaf, csBin] at hq
    rw [body_of_leaf hq]; exact bBIN
  · simp [berk, leafAt, leafAtL] at hq
end Berk
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Berk
open Blk CS
theorem berk_cmax (t : ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef) (cX : ℕ)
    (hX : ∀ eu ev ep eb, BRef.cmax (X eu ev ep eb) ≤ cX) :
    cmax (berk t sE GE LE WE X) ≤ max 7 cX  :=
  @CommutativeRankNC.Approximation.UC.Berk.berk_cmax_proof t sE GE LE WE X cX hX
theorem berk_dimExprs_maxv (N B : ℕ) (t : ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef)
    (s G L : ℕ) (hs : sE.eval N [] = s) (hG : GE.eval N [] = G) (hL : LE.eval N [] = L)
    (hB : 10 < B) (hsB : s + 1 < B) (h2 : 2 ^ (G + 2 + L) < B)
    (hsm : sE.maxv N [] < B) (hGm : GE.maxv N [] < B) (hLm : LE.maxv N [] < B)
    (hWm : WE.maxv N [] < B) :
    ∀ e ∈ dimExprs (berk t sE GE LE WE X), e.maxv N [] < B  :=
  @CommutativeRankNC.Approximation.UC.Berk.berk_dimExprs_maxv_proof N B t sE GE LE WE X s G L hs hG hL hB hsB h2 hsm hGm hLm hWm
theorem berk_exprs_maxv (N B : ℕ) (σ : List ℕ) (t : ℕ) (sE GE LE WE : E)
    (X : E → E → E → E → BRef) (s G L : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hs : ∀ σ', sE.eval N σ' = s) (hG : ∀ σ', GE.eval N σ' = G)
    (hL : ∀ σ', LE.eval N σ' = L)
    (hB : 10 < B) (hsB : s + 1 < B) (h2 : 2 ^ (G + 2 + L) < B)
    (hsm : sE.maxv N σ < B) (hGm : GE.maxv N σ < B) (hLm : LE.maxv N σ < B)
    (hWm : WE.maxv N σ < B)
    (hXe : ∀ eu ev ep eb : E, (∀ e ∈ [eu, ev, ep, eb], e.maxv N σ < 2 * B + 2) →
      ∀ e ∈ BRef.exprs (X eu ev ep eb), e.maxv N σ < 2 * B + 2) :
    ∀ q dims body, leafAt (berk t sE GE LE WE X) q = some (dims, body) →
      ∀ e ∈ BBody.exprs body, e.maxv N σ < 2 * B + 2  :=
  @CommutativeRankNC.Approximation.UC.Berk.berk_exprs_maxv_proof N B σ t sE GE LE WE X s G L hσ hs hG hL hB hsB h2 hsm hGm hLm hWm hXe
end CommutativeRankNC.Approximation.UC.Berk
end


