-- Prove2me | Definitions.hex_58.hex_57.Def_ForgetAltPkB_L02_001
-- name    : ForgetAltPkB_L02_001
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:23:02.98299+00:00
-- url     : https://prove2.me/theorems/58574280-c2bc-5e5b-8447-a1c1d087d6f6
-- title:
--   Forgetting Alternation packaged proof, part 02_001
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkB_L02_001` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_d4.hex_33.Def_ForgetAltPkB_L01_000
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
def brBody : Stmt := .seq (.call 42 [C 0, V 3, V 2] 5)
  (.ite (.eq (V 5) (C 1)) (wrP (V 1) 4 (rdE rXU (V 3)) (rdE rXV (V 3))) .skip)
def brLoopB : Stmt := .seq (forL 3 (C 0) (hdE 3) brBody) (.set 0 (V 4))
noncomputable def brsUpTo {n : ℕ} (x : AugInstance n) (j : ℕ) : List (Fin (n0 x) × Fin (n0 x)) :=
  ((x0 x).edges.take j).filterMap (bridgeOf x)
theorem brsUpTo_succ {n : ℕ} (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) :
    brsUpTo x (j + 1) = brsUpTo x j ++ (bridgeOf x (ej x j hj)).toList :=
  filterMap_take_succ _ _ j _
theorem brsUpTo_all {n : ℕ} (x : AugInstance n) :
    brsUpTo x x.edges.length = (dpInst x).bridges := by
  unfold brsUpTo; rw [← x0_len, List.take_length]; rfl
theorem brsUpTo_len {n : ℕ} (x : AugInstance n) (j : ℕ) : (brsUpTo x j).length ≤ j :=
  length_filterMap_take_le _ _ _
set_option maxHeartbeats 400000 in
theorem brLoop_spec (c : Ctx) (P : Program) (hP48 : P[48]? = some testArcB)
    (hP41 : P[41]? = some arcProcB) (hP42 : P[42]? = some brProcB) {n : ℕ}
    (x : AugInstance n) (hx : x.Valid) (hext : M_extRep) (hm : c.m = x.edges.length)
    (base : ℕ) (hbase : base ≤ 5 * c.m + 5) (mn : ℤ) (hmn : MnOK x mn) :
    SpecP c P 6 brLoopB [(base : ℤ), mn] (St2 c x) (fun _ => 1000 * (c.m + 1))
      (fun μ μ' r => Same c [] [] (stgR c base (base + 2 * c.m)) μ μ' ∧
        r = (dpInst x).bridges.length ∧ PairsAt c μ' base (dpInst x).bridges) := by
  intro hargs d μ hd hstd hst
  have hB := c.B_ge
  have hcB := c.hB
  have hn0 := n0_le x
  have h3 := st_m hst
  have hPB0 := PB_frame [(base : ℤ), mn] hargs hstd
  have hmnB : 0 ≤ mn ∧ mn ≤ c.B := hargs mn (by simp)
  let I : ℕ → State → Prop := fun j σ' =>
    σ'.loc 1 = base ∧ σ'.loc 2 = mn ∧ σ'.loc 3 = j ∧ σ'.loc 0 = 0 ∧ PB c.B σ' ∧ Std c σ'.mem ∧
      Same c [] [] (stgR c base (base + 2 * j)) μ σ'.mem ∧ σ'.loc 4 = (brsUpTo x j).length ∧
      PairsAt c σ'.mem base (brsUpTo x j)
  have hfr : ∀ j, SmallFrame [] [] (stgR c base (base + 2 * j)) c :=
    fun j => ⟨by simp, by simp, fun a ⟨i, _, _, h⟩ => ⟨i, h⟩⟩
  unfold brLoopB
  refine Ends.seq' (990 * (c.m + 1)) 10 (Ends.forL' 0 c.m (Nat.zero_le _) I (fun _ => 900)
    (sfe hPB0 _ rfl (by decide)) (by simp) ?_ ?_ ?_ ?_ ?_ ?_)
    (by show 990 * (c.m + 1) + 10 ≤ 1000 * (c.m + 1); omega)
  · refine ⟨by simp, by simp, by simp, by simp [frame], PB_set hPB0 3 (by simp) (by simp; omega),
      hstd, Same.refl _ _ _ _ _, by simp [brsUpTo, frame], ?_⟩
    simp only [brsUpTo, List.take_zero, List.filterMap_nil]
    exact pairsAt_nil c _ base _
  · intro j σ' _ hj ⟨h1, h2, h3', h0, hp, hs, hsame, h4c, hpairs⟩
    refine ⟨h3', sfe hp _ rfl (by decide), ?_⟩
    have : σ'.mem 3 = μ 3 := same_hdr hsame (by simp) (by norm_num)
      (fun ⟨i, _, _, h⟩ => by have := @cell_ge c.m rSTG i; omega)
    simp only [val_hdE, this, h3, hm]
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj ⟨h1, h2, h3', h0, hp, hs, hsame, h4c, hpairs⟩
    have hj' : j < x.edges.length := hm ▸ hj
    have hst' : St2 c x σ'.mem := St2_of_same (hfr j) hsame hst
    have hjB : (j : ℤ) ≤ c.B := by push_cast; omega
    have hk := brsUpTo_len x j
    obtain ⟨hu, hv, -⟩ := st_edge hst' j hj'
    have h4 := hs.2
    have hsu := brsUpTo_succ x j hj'
    rw [bridgeOf_eq] at hsu
    unfold brBody
    refine Ends.seq' 700 190 (SpecP.call (brProc_spec c P hP48 hP41 x hx hext hm j hj' mn hmn)
      hP42 (by omega) (by omega) (sf_all hp _ rfl) (by simp [h3', h2])
      (by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨by positivity, hjB⟩
        · exact hmnB)
      hs hst' ?_ (by decide)) (by norm_num)
    rintro μ' r _ hr0 hrB ⟨hμ, hr⟩
    subst hμ
    have hPB5 := PB_set hp 5 hr0 hrB
    have hea : (((ej x j hj').1 : ℕ) : ℤ) ≤ c.B := by have := (ej x j hj').1.2; push_cast; omega
    have heb : (((ej x j hj').2.1 : ℕ) : ℤ) ≤ c.B := by have := (ej x j hj').2.1.2; push_cast; omega
    refine Ends.ite' 180 (sfq hPB5 _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
      (by decide)
    · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at g
      rw [← hr, if_pos g] at hsu
      refine Ends.mono' (wrP_ok (T := 80) (o := base) (k := (brsUpTo x j).length)
        (v1 := (((ej x j hj').1 : ℕ) : ℤ)) (v2 := (((ej x j hj').2.1 : ℕ) : ℤ)) hPB5 hs
        (fun _ => by simp [h1]) (by simp [h4c]) rfl (by decide) rfl (by decide) rfl (by decide)
        rfl (by decide)
        (val_rdE (σ := ⟨Function.update σ'.loc 5 r, σ'.mem⟩) h4 _ _ j (by simp [h3']) |>.trans hu)
        ((val_rdE_upd h4 (by simp [h3']) (by decide) (by decide) (by decide)).trans hv)
        ⟨by positivity, hea⟩ ⟨by positivity, heb⟩ (by push_cast; omega) (by decide))
        (by norm_num) ?_
      rintro σ'' rfl
      have b1 := hea
      have b2 := heb
      refine ⟨by simp [h3'], by simp [h1], by simp [h2], by simp, by simp [h0], ?_, ?_, ?_, ?_, ?_⟩
      · refine PB_set (PB_set (PB_store (PB_store hPB5 _ (by positivity) b1) _ (by positivity) b2)
          4 (by positivity) (by push_cast; omega)) 3 (by positivity) (by push_cast; omega)
      · exact Std.store_arr (Std.store_arr hs (by positivity) b1) (by positivity) b2
      · refine (hsame.mono (by simp) (by simp) (fun a ⟨i, hi1, hi2, hi3⟩ =>
          ⟨i, hi1, by omega, hi3⟩)).trans ((Same.store_extra ⟨_, by omega, by omega, rfl⟩ _ _).trans
            (Same.store_extra ⟨_, by omega, by omega, rfl⟩ _ _))
      · simp [hsu]
      · rw [show brsUpTo x (j + 1) = brsUpTo x j ++ [((ej x j hj').1, (ej x j hj').2.1)] by
          rw [hsu]; rfl]
        exact pairsAt_snoc hpairs _
    · simp only [Cond.Holds, val_V, val_C, Function.update_self, Nat.cast_one] at g
      rw [← hr, if_neg g] at hsu
      refine Ends.skip' ⟨by simp [h3'], by simp [h1], by simp [h2], by simp, by simp [h0],
        PB_set hPB5 3 (by positivity) (by push_cast; omega), hs,
        hsame.mono (by simp) (by simp) (fun a ⟨i, hi1, hi2, hi3⟩ => ⟨i, hi1, by omega, hi3⟩),
        by simp [h4c, hsu], by simpa [hsu] using hpairs⟩
  · intro σ' ⟨h1, h2, h3', h0, hp, hs, hsame, h4c, hpairs⟩
    refine e_set hp rfl (by decide) rfl (by decide) ?_
    have hall : brsUpTo x c.m = (dpInst x).bridges := hm ▸ brsUpTo_all x
    have hlen := brsUpTo_len x c.m
    rw [hall] at h4c hpairs hlen
    exact ⟨hs, by simp [h4c], by simp [h4c]; omega, hsame, by simp [h4c], hpairs⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, hdE, Expr.cost, Nat.sub_zero]
    nlinarith
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.ABD
open ForgetAlt BergeMatching.Core
theorem flat_pairs_get {N : ℕ} (L : List (Fin N × Fin N)) (i : ℕ) (hi : i < L.length) :
    (L.flatMap (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)]))[2 * i]? = some ((L[i].1 : ℕ) : ℤ) ∧
    (L.flatMap (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)]))[2 * i + 1]? = some ((L[i].2 : ℕ) : ℤ) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons p L ih =>
    rcases i with _ | i
    · simp
    · simp only [List.length_cons] at hi
      have := ih i (by omega)
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by ring]
      simpa [List.getElem?_cons_succ] using this
theorem flat_pairs_len {N : ℕ} (L : List (Fin N × Fin N)) :
    (L.flatMap (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)])).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons p L ih => simp [List.flatMap_cons] at ih ⊢; omega
variable {n : ℕ} (x : AugInstance n)
noncomputable abbrev nA : ℕ := (dpInst x).arcs.length
noncomputable abbrev nBr : ℕ := (dpInst x).bridges.length
theorem dpWords_eq : dpWords x = ((n0 x : ℤ) :: (((nA x : ℤ) ::
    (dpInst x).arcs.flatMap (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)])) ++
    List.ofFn (fun i : Fin (n0 x) => if i ∈ (dpInst x).sinkSet then (1 : ℤ) else 0) ++
    ((nBr x : ℤ) :: (dpInst x).bridges.flatMap (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)])))) :=
  rfl
theorem hlA : ((dpInst x).arcs.flatMap (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)])).length =
    2 * nA x := flat_pairs_len _
theorem hlB : ((dpInst x).bridges.flatMap (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)])).length =
    2 * nBr x := flat_pairs_len _
theorem dpWords_len : (dpWords x).length = 3 + 2 * nA x + n0 x + 2 * nBr x := by
  rw [dpWords_eq]
  simp only [List.length_cons, List.length_append, List.length_ofFn, hlA, hlB]
  omega
theorem w_n0 : (dpWords x)[0]? = some (n0 x : ℤ) := rfl
theorem w_A : (dpWords x)[1]? = some (nA x : ℤ) := by
  rw [dpWords_eq]; simp
theorem w_arc (i : ℕ) (hi : i < nA x) :
    (dpWords x)[2 + 2 * i]? = some ((((dpInst x).arcs[i]).1 : ℕ) : ℤ) ∧
    (dpWords x)[2 + 2 * i + 1]? = some ((((dpInst x).arcs[i]).2 : ℕ) : ℤ) := by
  have h := flat_pairs_get (dpInst x).arcs i hi
  have hl := hlA x
  rw [dpWords_eq]
  rw [show 2 + 2 * i = (2 * i + 1) + 1 by ring, show 2 * i + 1 + 1 + 1 = (2 * i + 1 + 1) + 1 by ring]
  simp only [List.getElem?_cons_succ, List.append_assoc]
  have l1 : 2 * i + 1 < ((nA x : ℤ) :: (dpInst x).arcs.flatMap
      (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)])).length := by
    simp only [List.length_cons, hl]; omega
  have l2 : 2 * i + 1 + 1 < ((nA x : ℤ) :: (dpInst x).arcs.flatMap
      (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)])).length := by
    simp only [List.length_cons, hl]; omega
  rw [List.getElem?_append_left l1, List.getElem?_append_left l2]
  simpa using h
theorem w_flag (u : ℕ) (hu : u < n0 x) :
    (dpWords x)[2 + 2 * nA x + u]? =
      some (if (⟨u, hu⟩ : Fin (n0 x)) ∈ (dpInst x).sinkSet then (1 : ℤ) else 0) := by
  have hl := hlA x
  rw [dpWords_eq, show 2 + 2 * nA x + u = (1 + 2 * nA x + u) + 1 by ring]
  simp only [List.getElem?_cons_succ]
  have l1 : 1 + 2 * nA x + u < ((nA x : ℤ) :: (dpInst x).arcs.flatMap
      (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)]) ++
      List.ofFn (fun i : Fin (n0 x) => if i ∈ (dpInst x).sinkSet then (1 : ℤ) else 0)).length := by
    simp only [List.length_append, List.length_cons, List.length_ofFn, hl]; omega
  have l2 : ((nA x : ℤ) :: (dpInst x).arcs.flatMap
      (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)])).length ≤ 1 + 2 * nA x + u := by
    simp only [List.length_cons, hl]; omega
  rw [List.getElem?_append_left l1, List.getElem?_append_right l2]
  simp only [List.length_cons, hl]
  rw [show 1 + 2 * nA x + u - (2 * nA x + 1) = u by omega, List.getElem?_ofFn]
  simp [hu]
theorem w_Bc : (dpWords x)[2 + 2 * nA x + n0 x]? = some (nBr x : ℤ) := by
  have hl := hlA x
  rw [dpWords_eq, show 2 + 2 * nA x + n0 x = (1 + 2 * nA x + n0 x) + 1 by ring]
  simp only [List.getElem?_cons_succ]
  have l2 : ((nA x : ℤ) :: (dpInst x).arcs.flatMap
      (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)]) ++
      List.ofFn (fun i : Fin (n0 x) => if i ∈ (dpInst x).sinkSet then (1 : ℤ) else 0)).length ≤
      1 + 2 * nA x + n0 x := by
    simp only [List.length_append, List.length_cons, List.length_ofFn, hl]; omega
  rw [List.getElem?_append_right l2]
  simp only [List.length_append, List.length_cons, List.length_ofFn, hl]
  rw [show 1 + 2 * nA x + n0 x - (2 * nA x + 1 + n0 x) = 0 by omega]
  simp
theorem w_br (i : ℕ) (hi : i < nBr x) :
    (dpWords x)[3 + 2 * nA x + n0 x + 2 * i]? = some ((((dpInst x).bridges[i]).1 : ℕ) : ℤ) ∧
    (dpWords x)[3 + 2 * nA x + n0 x + 2 * i + 1]? =
      some ((((dpInst x).bridges[i]).2 : ℕ) : ℤ) := by
  have h := flat_pairs_get (dpInst x).bridges i hi
  have hl := hlA x
  rw [dpWords_eq, show 3 + 2 * nA x + n0 x + 2 * i = (2 + 2 * nA x + n0 x + 2 * i) + 1 by ring,
    show 2 + 2 * nA x + n0 x + 2 * i + 1 + 1 = (2 + 2 * nA x + n0 x + 2 * i + 1) + 1 by ring]
  simp only [List.getElem?_cons_succ]
  have l2 : ((nA x : ℤ) :: (dpInst x).arcs.flatMap
      (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)]) ++
      List.ofFn (fun i : Fin (n0 x) => if i ∈ (dpInst x).sinkSet then (1 : ℤ) else 0)).length ≤
      2 + 2 * nA x + n0 x + 2 * i := by
    simp only [List.length_append, List.length_cons, List.length_ofFn, hl]; omega
  have l3 : ((nA x : ℤ) :: (dpInst x).arcs.flatMap
      (fun a => [((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)]) ++
      List.ofFn (fun i : Fin (n0 x) => if i ∈ (dpInst x).sinkSet then (1 : ℤ) else 0)).length ≤
      2 + 2 * nA x + n0 x + 2 * i + 1 := by omega
  rw [List.getElem?_append_right l2, List.getElem?_append_right l3]
  simp only [List.length_append, List.length_cons, List.length_ofFn, hl]
  rw [show 2 + 2 * nA x + n0 x + 2 * i - (2 * nA x + 1 + n0 x) = 2 * i + 1 by omega,
    show 2 + 2 * nA x + n0 x + 2 * i + 1 - (2 * nA x + 1 + n0 x) = 2 * i + 1 + 1 by omega]
  simpa using h
theorem nA_le : nA x ≤ x.edges.length := by
  unfold nA dpInst; simp only
  exact (List.length_filterMap_le _ _).trans (by rw [x0_len])
theorem nBr_le : nBr x ≤ x.edges.length := by
  unfold nBr dpInst; simp only
  exact (List.length_filterMap_le _ _).trans (by rw [x0_len])
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
abbrev abdHs : List ℕ := [8, 9, 10, 11, 12, 28, 29, 30, 31, 32, 33, 34, 35]
abbrev abdRs : List ℕ := [32, 34, 35]
theorem abd_small (c : Ctx) : SmallFrame abdHs abdRs (fun _ => False) c :=
  ⟨by simp, by simp, fun a h => h.elim⟩
theorem same_widen {c : Ctx} {extra : ℕ → Prop} {μ μ' : ℕ → ℤ}
    (hex : ∀ a, extra a → ∃ i, a = cell c.m rSTG i) (h : Same c [] [] extra μ μ') :
    Same c abdHs abdRs (fun _ => False) μ μ' := by
  intro a h1 h2 _
  refine h a (by simp) (by simp) (fun he => ?_)
  obtain ⟨i, rfl⟩ := hex a he
  exact h2 32 (by simp) i rfl
def finMem (c : Ctx) (μ : ℕ → ℤ) (N0 A Bc J : ℕ) (h12 : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update μ
      (cell c.m rSTG 0) (N0 : ℤ)) (cell c.m rSTG 1) (A : ℤ)) (cell c.m rSTG (2 + 2 * A + N0)) (Bc : ℤ))
      8 0) 9 ((3 + 2 * A + N0 + 2 * Bc : ℕ) : ℤ)) 10 ((3 * N0 + 1 : ℕ) : ℤ)) 11 (J : ℤ)) 12 h12
theorem getElem_of_getElem? {l : List ℤ} {a : ℕ} {v : ℤ} (ha : a < l.length) (h : l[a]? = some v) :
    l[a] = v := by
  rw [List.getElem?_eq_getElem ha] at h; exact Option.some_injective _ h
theorem mainPost {c : Ctx} {n : ℕ} {x : AugInstance n} {μ : ℕ → ℤ} {J : ℕ} {h12 : ℤ}
    (hm : c.m = x.edges.length) (hstd : Std c μ) (hst : St2 c x μ)
    (hA : PairsAt c μ 2 (dpInst x).arcs)
    (hF : ∀ u (hu : u < n0 x), ar c.m μ rSTG (2 + 2 * nA x + u) =
      if (⟨u, hu⟩ : Fin (n0 x)) ∈ (dpInst x).sinkSet then 1 else 0)
    (hBr : PairsAt c μ (3 + 2 * nA x + n0 x) (dpInst x).bridges)
    (hJ1 : n0 x + 1 ≤ 2 ^ J) (hJ2 : 2 ^ J ≤ 2 * n0 x + 2)
    (h12' : open Classical in h12 = if HasAugPath (M0 x) then 1 else 0) :
    St3 c x (finMem c μ (n0 x) (nA x) (nBr x) J h12) ∧
      Same c abdHs abdRs (fun _ => False) μ (finMem c μ (n0 x) (nA x) (nBr x) J h12) := by
  have hsame : Same c abdHs abdRs (fun _ => False) μ (finMem c μ (n0 x) (nA x) (nBr x) J h12) := by
    unfold finMem
    refine (Same.store_arr (by simp [rSTG]) _ _).trans ((Same.store_arr (by simp [rSTG]) _ _).trans
      ((Same.store_arr (by simp [rSTG]) _ _).trans ((Same.store_hdr (by simp) _ _).trans
      ((Same.store_hdr (by simp) _ _).trans ((Same.store_hdr (by simp) _ _).trans
      ((Same.store_hdr (by simp) _ _).trans (Same.store_hdr (by simp) _ _)))))))
  refine ⟨⟨St2_of_same (abd_small c) hsame hst, by simp [finMem], ?_, by simp [finMem], ⟨J, by
    simp [finMem], hJ1, hJ2⟩, by simpa [finMem] using h12', ?_⟩, hsame⟩
  · simp only [finMem]; simp; rw [dpWords_len]; push_cast; ring
  · intro a ha
    have hlen := dpWords_len x
    have hcm : ∀ a, ar c.m (finMem c μ (n0 x) (nA x) (nBr x) J h12) rSTG a =
        ar c.m (Function.update (Function.update (Function.update μ
          (cell c.m rSTG 0) (n0 x : ℤ)) (cell c.m rSTG 1) (nA x : ℤ))
          (cell c.m rSTG (2 + 2 * nA x + n0 x)) (nBr x : ℤ)) rSTG a := by
      intro a; unfold finMem
      rw [ar_update_hdr (by omega), ar_update_hdr (by omega), ar_update_hdr (by omega),
        ar_update_hdr (by omega), ar_update_hdr (by omega)]
    rw [hcm]
    by_cases h0 : a = 0
    · subst h0
      rw [ar_update_ne (by decide) (by decide) _ _ (Or.inr (by omega)),
        ar_update_ne (by decide) (by decide) _ _ (Or.inr (by omega)), ar_update_same]
      exact (getElem_of_getElem? ha (w_n0 x)).symm
    by_cases h1 : a = 1
    · subst h1
      rw [ar_update_ne (by decide) (by decide) _ _ (Or.inr (by omega)), ar_update_same]
      exact (getElem_of_getElem? ha (w_A x)).symm
    by_cases h2 : a = 2 + 2 * nA x + n0 x
    · subst h2
      rw [ar_update_same]
      exact (getElem_of_getElem? ha (w_Bc x)).symm
    rw [ar_update_ne (by decide) (by decide) _ _ (Or.inr h2),
      ar_update_ne (by decide) (by decide) _ _ (Or.inr h1),
      ar_update_ne (by decide) (by decide) _ _ (Or.inr h0)]
    by_cases r1 : a < 2 + 2 * nA x
    · obtain ⟨i, hi⟩ : ∃ i, a = 2 + 2 * i ∨ a = 2 + 2 * i + 1 := ⟨(a - 2) / 2, by omega⟩
      have hiA : i < nA x := by omega
      obtain ⟨e1, e2⟩ := w_arc x i hiA
      obtain ⟨f1, f2⟩ := hA i hiA
      rcases hi with rfl | rfl
      · rw [f1]; exact (getElem_of_getElem? ha e1).symm
      · rw [f2]; exact (getElem_of_getElem? ha e2).symm
    by_cases r2 : a < 2 + 2 * nA x + n0 x
    · obtain ⟨u, rfl⟩ : ∃ u, a = 2 + 2 * nA x + u := ⟨a - (2 + 2 * nA x), by omega⟩
      rw [hF u (by omega)]
      exact (getElem_of_getElem? ha (w_flag x u (by omega))).symm
    · obtain ⟨i, hi⟩ : ∃ i, a = 3 + 2 * nA x + n0 x + 2 * i ∨ a = 3 + 2 * nA x + n0 x + 2 * i + 1 :=
        ⟨(a - (3 + 2 * nA x + n0 x)) / 2, by omega⟩
      have hiB : i < nBr x := by omega
      obtain ⟨e1, e2⟩ := w_br x i hiB
      obtain ⟨f1, f2⟩ := hBr i hiB
      rcases hi with rfl | rfl
      · rw [f1]; exact (getElem_of_getElem? ha e1).symm
      · rw [f2]; exact (getElem_of_getElem? ha e2).symm
end ForgetAlt.FA.ABD
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.ABD
open Light ECL ForgetAlt BergeMatching.Core
def mainW : Stmt :=
  .seq (wr rSTG (C 0) (hdE 5)) <|
  .seq (wr rSTG (C 1) (V 2)) <|
  .seq (wr rSTG (addE (addE (mulE (C 2) (V 2)) (hdE 5)) (C 2)) (V 4)) <|
  .seq (.store (C 8) (C 0)) <|
  .seq (.store (C 9) (addE (addE (addE (mulE (C 2) (V 2)) (hdE 5)) (mulE (C 2) (V 4))) (C 3))) <|
  .seq (.store (C 10) (addE (mulE (C 3) (hdE 5)) (C 1))) <|
  .seq (.store (C 11) (V 5)) <|
  .ite (.eq (V 1) (C 0)) (.store (C 12) (C 0)) (.store (C 12) (C 1))
def mainB : Stmt :=
  .seq (.call 43 [C 0] 1) <|
  .seq (.call 44 [C 0] 2) <|
  .seq (.call 45 [C 0, addE (mulE (C 2) (V 2)) (C 2)] 3) <|
  .seq (.call 46 [C 0, addE (addE (mulE (C 2) (V 2)) (hdE 5)) (C 3), V 1] 4) <|
  .seq (.call 47 [C 0] 5) mainW
def bodies : List (ℕ × Stmt) :=
  [(40, mainB), (41, arcProcB), (42, brProcB), (43, minB), (44, arcLoopB), (45, flagB),
    (46, brLoopB), (47, jB), (48, testArcB)]
theorem small_ne_cell {m a r i : ℕ} (h : a < 200) : a ≠ cell m r i := by
  have := @cell_ge m r i; omega
theorem mainW_ok (c : Ctx) (P : Program) {d : ℕ} {σ : State} {mn : ℤ} {A Bc J N0 : ℕ}
    (hPB : PB c.B σ) (hstd : Std c σ.mem) (h0 : σ.loc 0 = 0) (h1 : σ.loc 1 = mn)
    (h2 : σ.loc 2 = A) (h4 : σ.loc 4 = Bc) (h5 : σ.loc 5 = J) (hn5 : σ.mem 5 = N0)
    (hb1 : ((3 + 2 * A + N0 + 2 * Bc : ℕ) : ℤ) ≤ c.B) (hb2 : ((3 * N0 + 1 : ℕ) : ℤ) ≤ c.B) :
    Ends c.lim P d mainW σ 300 (fun σ' => σ'.loc 0 = 0 ∧ PB c.B σ' ∧
      σ'.mem = finMem c σ.mem N0 A Bc J (if mn = 0 then 0 else 1)) := by
  have hB := c.B_ge
  have hb4 := hstd.2
  have hJ := (hPB.1 5)
  rw [h5] at hJ
  unfold mainW
  refine Ends.seq' 30 270 (e_wr (i := 0) (w := (N0 : ℤ)) (by decide) hPB hb4 rfl (by decide) rfl
    (by decide) (by simp) (by simp; omega) (by simp [hn5]) (by decide) ?_) (by norm_num)
  have hPB1 := PB_store hPB (cell c.m rSTG 0) (v := (N0 : ℤ)) (by positivity) (by push_cast at hb1 ⊢; omega)
  have m4 : (Function.update σ.mem (cell c.m rSTG 0) (N0 : ℤ)) 4 = BASE c.m := by
    rw [Function.update_of_ne (small_ne_cell (by norm_num))]; exact hb4
  refine Ends.seq' 30 240 (e_wr (i := 1) (w := (A : ℤ)) (by decide) hPB1 m4 rfl (by decide) rfl
    (by decide) (by simp) (by simp; omega) (by simp [h2]) (by decide) ?_) (by norm_num)
  have hPB2 := PB_store hPB1 (cell c.m rSTG 1) (v := (A : ℤ)) (by positivity) (by push_cast at hb1 ⊢; omega)
  have m4' : (Function.update (Function.update σ.mem (cell c.m rSTG 0) (N0 : ℤ)) (cell c.m rSTG 1)
      (A : ℤ)) 4 = BASE c.m := by
    rw [Function.update_of_ne (small_ne_cell (by norm_num))]; exact m4
  have m5 : (Function.update (Function.update σ.mem (cell c.m rSTG 0) (N0 : ℤ)) (cell c.m rSTG 1)
      (A : ℤ)) 5 = N0 := by
    rw [Function.update_of_ne (small_ne_cell (by norm_num)),
      Function.update_of_ne (small_ne_cell (by norm_num))]; exact hn5
  refine Ends.seq' 30 210 (e_wr (i := 2 + 2 * A + N0) (w := (Bc : ℤ)) (by decide) hPB2 m4' rfl
    (by decide) rfl (by decide) (by simp [h2, m5]; ring) (by push_cast at hb1 ⊢; omega)
    (by simp [h4]) (by decide) ?_) (by norm_num)
  have hPB3 := PB_store hPB2 (cell c.m rSTG (2 + 2 * A + N0)) (v := (Bc : ℤ)) (by positivity)
    (by push_cast at hb1 ⊢; omega)
  refine Ends.seq' 20 190 (e_sth (h := 8) (w := 0) (by norm_num) hPB3 rfl (by decide) (by simp)
    (by decide) ?_) (by norm_num)
  have hPB4 := PB_store hPB3 8 (v := 0) le_rfl (by omega)
  refine Ends.seq' 30 160 (e_sth (h := 9) (w := ((3 + 2 * A + N0 + 2 * Bc : ℕ) : ℤ)) (by norm_num)
    hPB4 rfl (by decide) (by
      simp only [val_add, val_mul, val_C, val_V, val_hdE, h2, h4]
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (small_ne_cell (by norm_num)),
        m5]; push_cast; ring)
    (by decide) ?_) (by norm_num)
  have hPB5 := PB_store hPB4 9 (v := ((3 + 2 * A + N0 + 2 * Bc : ℕ) : ℤ)) (by positivity) hb1
  refine Ends.seq' 30 130 (e_sth (h := 10) (w := ((3 * N0 + 1 : ℕ) : ℤ)) (by norm_num)
    hPB5 rfl (by decide) (by
      simp only [val_add, val_mul, val_C, val_V, val_hdE]
      rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
        Function.update_of_ne (small_ne_cell (by norm_num)), m5]; push_cast; ring)
    (by decide) ?_) (by norm_num)
  have hPB6 := PB_store hPB5 10 (v := ((3 * N0 + 1 : ℕ) : ℤ)) (by positivity) hb2
  refine Ends.seq' 20 110 (e_sth (h := 11) (w := (J : ℤ)) (by norm_num) hPB6 rfl (by decide)
    (by simp [h5]) (by decide) ?_) (by norm_num)
  have hPB7 := PB_store hPB6 11 (v := (J : ℤ)) (by positivity) hJ.2
  refine Ends.ite' 100 (sfq hPB7 _ _ rfl (by decide) rfl (by decide)) (fun g => ?_) (fun g => ?_)
    (by decide)
  · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h1] at g
    refine e_sth (h := 12) (w := 0) (by norm_num) hPB7 rfl (by decide) (by simp) (by decide) ?_
    refine ⟨h0, PB_store hPB7 12 le_rfl (by omega), ?_⟩
    simp only [finMem, g, if_true]
  · simp only [Cond.Holds, val_V, val_C, Nat.cast_zero, h1] at g
    refine e_sth (h := 12) (w := 1) (by norm_num) hPB7 rfl (by decide) (by simp) (by decide) ?_
    refine ⟨h0, PB_store hPB7 12 (by norm_num) (by omega), ?_⟩
    simp only [finMem, g, if_false]
theorem sink_iff {n : ℕ} (x : AugInstance n) (u : ℕ) (hu : u < n0 x) :
    (⟨u, hu⟩ : Fin (n0 x)) ∈ (dpInst x).sinkSet ↔ isFree x u := by
  rw [isFree_iff u hu]; simp [dpInst]
theorem stg_keep {c : Ctx} {lo hi : ℕ} {μ μ' : ℕ → ℤ} (hs : Same c [] [] (stgR c lo hi) μ μ')
    (i : ℕ) (hi' : i < lo ∨ hi ≤ i) : ar c.m μ' rSTG i = ar c.m μ rSTG i :=
  same_ar hs (by simp) (by simp) (by decide) (by simp) i (fun h => by
    have := stgR_cell h; omega)
set_option maxHeartbeats 1000000 in
theorem main_spec (hAug : M_hasAug) (hFD : M_freeDist) (hext : M_extRep) (c : Ctx) (P : Program)
    {n : ℕ} (x : AugInstance n) (hx : x.Valid) (hm : c.m = x.edges.length)
    (hP : HasBodies P bodies) :
    SpecP c P 8 mainB [] (St2 c x) (fun _ => 3000 * (c.m + 1))
      (fun μ μ' _ => St3 c x μ' ∧ Same c abdHs abdRs (fun _ => False) μ μ') := by
  intro hargs d μ hd hstd hst
  have hB := c.B_ge
  have hcB := c.hB
  have hn0 := n0_le x
  have hnA := nA_le x
  have hnB := nBr_le x
  have hnA' : (dpInst x).arcs.length ≤ x.edges.length := nA_le x
  have hnB' : (dpInst x).bridges.length ≤ x.edges.length := nBr_le x
  have eA : nA x = (dpInst x).arcs.length := rfl
  have eB : nBr x = (dpInst x).bridges.length := rfl
  have hP41 : P[41]? = some arcProcB := hP (41, arcProcB) (by simp [bodies])
  have hP42 : P[42]? = some brProcB := hP (42, brProcB) (by simp [bodies])
  have hP43 : P[43]? = some minB := hP (43, minB) (by simp [bodies])
  have hP44 : P[44]? = some arcLoopB := hP (44, arcLoopB) (by simp [bodies])
  have hP45 : P[45]? = some flagB := hP (45, flagB) (by simp [bodies])
  have hP46 : P[46]? = some brLoopB := hP (46, brLoopB) (by simp [bodies])
  have hP47 : P[47]? = some jB := hP (47, jB) (by simp [bodies])
  have hP48 : P[48]? = some testArcB := hP (48, testArcB) (by simp [bodies])
  have hPB0 := PB_frame [] hargs hstd
  unfold mainB
  refine Ends.seq' (310 * (c.m + 1)) (2690 * (c.m + 1)) (SpecP.call (minProc_spec c P x hm) hP43
    (by omega) (by omega) (by simp) (by simp) (by simp) hstd hst ?_ (by simp; omega))
    (by show _ ≤ 3000 * (c.m + 1); omega)
  rintro μ1 mn _ hmn0 hmnB ⟨hμ1, hres⟩
  subst μ1
  have hmn : MnOK x mn := mnOK_of hx hAug hFD hst mn hres
  have hPB1 := PB_set hPB0 1 hmn0 hmnB
  refine Ends.seq' (610 * (c.m + 1)) (2080 * (c.m + 1)) (SpecP.call
    (arcLoop_spec c P hP48 hP41 x hx hext hm) hP44
    (by omega) (by omega) (by simp) (by simp) (by simp) hstd hst ?_ (by simp; omega)) (by omega)
  rintro μ2 A hstd2 hA0 hAB ⟨hs2, hAe, hpairs2⟩
  subst hAe
  have hst2 : St2 c x μ2 := St2_of_same ⟨by simp, by simp, fun a ⟨i, _, _, h⟩ => ⟨i, h⟩⟩ hs2 hst
  have hPB2 := PB_set (σ := ⟨Function.update (frame [0]) 1 mn, μ2⟩) ⟨hPB1.1, hstd2.1⟩ 2 hA0 hAB
  refine Ends.seq' (220 * (c.m + 1)) (1860 * (c.m + 1)) (SpecP.call
    (flagLoop_spec c P x hm (2 * nA x + 2) (by omega)) hP45
    (by omega) (by omega) (sf_all hPB2 _ rfl) (by simp; try ring)
    (by simp only [List.mem_singleton]; rintro a rfl; constructor <;> push_cast <;> omega)
    hstd2 hst2 ?_ (by simp [Expr.cost, C, V, addE, mulE]; omega)) (by omega)
  rintro μ3 r3 hstd3 hr30 hr3B ⟨hs3, hfl⟩
  have hst3 : St2 c x μ3 := St2_of_same ⟨by simp, by simp, fun a ⟨i, _, _, h⟩ => ⟨i, h⟩⟩ hs3 hst2
  have hPB3 := PB_set (σ := ⟨Function.update (Function.update (frame [0]) 1 mn) 2
    ((dpInst x).arcs.length : ℤ), μ3⟩) ⟨hPB2.1, hstd3.1⟩ 3 hr30 hr3B
  have h35 := st_n0 hst3
  refine Ends.seq' (1020 * (c.m + 1)) (840 * (c.m + 1)) (SpecP.call
    (brLoop_spec c P hP48 hP41 hP42 x hx hext hm (2 * nA x + n0 x + 3) (by omega) mn hmn) hP46
    (by omega) (by omega) (sf_all hPB3 _ rfl) (by simp [h35]; try ring)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl)
      · constructor <;> push_cast <;> omega
      · exact ⟨hmn0, hmnB⟩)
    hstd3 hst3 ?_ (by simp [Expr.cost, C, V, addE, mulE, hdE]; omega)) (by omega)
  rintro μ4 Bc hstd4 hBc0 hBcB ⟨hs4, hBce, hpairs4⟩
  subst hBce
  have hst4 : St2 c x μ4 :=
    St2_of_same ⟨by simp, by simp, fun a ⟨i, _, _, h⟩ => ⟨i, h⟩⟩ hs4 hst3
  have hPB4 := PB_set (σ := ⟨Function.update (Function.update (Function.update (frame [0]) 1 mn) 2
    ((dpInst x).arcs.length : ℤ)) 3 r3, μ4⟩) ⟨hPB3.1, hstd4.1⟩ 4 hBc0 hBcB
  refine Ends.seq' (310 * (c.m + 1)) (530 * (c.m + 1)) (SpecP.call (jProc_spec c P x hm) hP47
    (by omega) (by omega) (by simp) (by simp) (by simp) hstd4 hst4 ?_ (by simp; omega)) (by omega)
  rintro μ5 J hstd5 hJ0 hJB ⟨hμ5, J', hJe, hJ1, hJ2⟩
  subst μ5
  subst hJe
  have hPB5 := PB_set hPB4 5 hJ0 hJB
  have h45 := st_n0 hst4
  refine Ends.mono' (mainW_ok (mn := mn) (A := nA x) (Bc := nBr x) (J := J') (N0 := n0 x) c P hPB5 hstd4
    (by simp [frame]) (by simp) (by simp) (by simp) (by simp) h45
    (by simp only [nA, nBr]; push_cast; omega) (by push_cast; omega)) (by omega) ?_
  rintro σ' ⟨h0', hp', hmem'⟩
  have hA' : PairsAt c μ4 2 (dpInst x).arcs := by
    refine pairsAt_mono hpairs2 (fun i hi1 hi2 => ?_)
    rw [stg_keep hs4 i (Or.inl (by omega)), stg_keep hs3 i (Or.inl (by omega))]
  have hF' : ∀ u (hu : u < n0 x), ar c.m μ4 rSTG (2 + 2 * nA x + u) =
      if (⟨u, hu⟩ : Fin (n0 x)) ∈ (dpInst x).sinkSet then 1 else 0 := by
    intro u hu
    rw [stg_keep hs4 _ (Or.inl (by omega)), show 2 + 2 * nA x + u = 2 * nA x + 2 + u by ring,
      hfl u hu]
    by_cases hf : isFree x u
    · rw [if_pos ((st_mate hst2 u hu).mpr hf), if_pos ((sink_iff x u hu).mpr hf)]
    · rw [if_neg (fun h => hf ((st_mate hst2 u hu).mp h)), if_neg (fun h => hf ((sink_iff x u hu).mp h))]
  have hBr' : PairsAt c μ4 (3 + 2 * nA x + n0 x) (dpInst x).bridges := by
    rw [show 3 + 2 * nA x + n0 x = 2 * nA x + n0 x + 3 by ring]; exact hpairs4
  have h12 : (open Classical in (if mn = 0 then (0 : ℤ) else 1) =
      if HasAugPath (M0 x) then 1 else 0) := by
    by_cases h : mn = 0
    · rw [if_pos h, if_neg (hmn.1.mp h)]
    · rw [if_neg h, if_pos (by by_contra h'; exact h (hmn.1.mpr h'))]
  obtain ⟨hSt3, hsameF⟩ := mainPost hm hstd4 hst4 hA' hF' hBr' hJ1 hJ2 h12
  rw [← hmem'] at hSt3 hsameF
  refine ⟨⟨hp'.2, st_base hSt3.1⟩, by rw [h0'], by rw [h0']; omega, hSt3, ?_⟩
  exact (same_widen (fun a ⟨i, _, _, h⟩ => ⟨i, h⟩) hs2).trans
    ((same_widen (fun a ⟨i, _, _, h⟩ => ⟨i, h⟩) hs3).trans
    ((same_widen (fun a ⟨i, _, _, h⟩ => ⟨i, h⟩) hs4).trans hsameF))
end ForgetAlt.FA.ABD
theorem ForgetAlt.FA.ABD.ok : ForgetAlt.FA.M_hasAug → ForgetAlt.FA.M_freeDist →
    ForgetAlt.FA.M_extRep → ForgetAlt.FA.S_ABD ForgetAlt.FA.ABD.bodies := by
  intro hAug hFD hext
  refine ⟨?_, 3000, ForgetAlt.FA.ABD.mainB, by simp [ForgetAlt.FA.ABD.bodies], ?_⟩
  · intro p hp
    simp only [ForgetAlt.FA.ABD.bodies, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro c P x hx hm _ hP
    exact ForgetAlt.FA.ABD.main_spec hAug hFD hext c P x hx hm hP
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.PARSE
open ForgetAlt BergeMatching.Core
abbrev DPT (N : ℕ) := List (Fin N) × List (Fin N) × Fin N × Fin N
def blk {N : ℕ} (d : DPT N) : List ℤ :=
  [((d.2.2.1 : ℕ) : ℤ), ((d.2.2.2 : ℕ) : ℤ), (d.1.length : ℤ)] ++ d.1.map (fun v => ((v : ℕ) : ℤ)) ++
    (d.2.1.length : ℤ) :: d.2.1.map (fun v => ((v : ℕ) : ℤ))
theorem encDP_eq {N : ℕ} (D : List (DPT N)) :
    encDP D = (D.length : ℤ) :: D.flatMap blk := rfl
theorem blk_len {N : ℕ} (d : DPT N) :
    (blk d).length = 4 + d.1.length + d.2.1.length := by
  simp [blk]; omega
def posOf {N : ℕ} (D : List (DPT N)) (k : ℕ) : ℕ :=
  1 + ((D.take k).flatMap blk).length
theorem posOf_zero {N : ℕ} (D : List (DPT N)) : posOf D 0 = 1 := by simp [posOf]
theorem posOf_succ {N : ℕ} (D : List (DPT N)) (k : ℕ) (hk : k < D.length) :
    posOf D (k + 1) = posOf D k + (4 + D[k].1.length + D[k].2.1.length) := by
  simp only [posOf, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.flatMap_append, List.length_append, List.flatMap_singleton, blk_len]
  omega
theorem posOf_len {N : ℕ} (D : List (DPT N)) : posOf D D.length = (encDP D).length := by
  simp [posOf, encDP_eq]; omega
theorem posOf_le_succ {N : ℕ} (D : List (DPT N)) (k : ℕ) : posOf D k ≤ posOf D (k + 1) := by
  by_cases hk : k < D.length
  · rw [posOf_succ D k hk]; omega
  · simp only [posOf]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
theorem posOf_mono {N : ℕ} (D : List (DPT N)) {k k' : ℕ} (h : k ≤ k') : posOf D k ≤ posOf D k' :=
  monotone_nat_of_le_succ (posOf_le_succ D) h
theorem flat_split {N : ℕ} (D : List (DPT N)) (k : ℕ) (hk : k < D.length) :
    D.flatMap blk = (D.take k).flatMap blk ++ (blk D[k] ++ (D.drop (k + 1)).flatMap blk) := by
  have hD : D = D.take k ++ D[k] :: D.drop (k + 1) := by simp
  conv_lhs => rw [hD]
  rw [List.flatMap_append, List.flatMap_cons]
theorem enc_get {N : ℕ} (D : List (DPT N)) (k : ℕ) (hk : k < D.length) (i : ℕ)
    (hi : i < (blk D[k]).length) : (encDP D)[posOf D k + i]? = (blk D[k])[i]? := by
  rw [encDP_eq, posOf, show 1 + ((D.take k).flatMap blk).length + i =
    (((D.take k).flatMap blk).length + i) + 1 by omega, List.getElem?_cons_succ, flat_split D k hk,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi]
theorem enc_blk {N : ℕ} (D : List (DPT N)) (k : ℕ) (hk : k < D.length) (i : ℕ)
    (hi : i < (blk D[k]).length) (h : posOf D k + i < (encDP D).length) :
    (encDP D)[posOf D k + i] = (blk D[k])[i] := by
  have h' := enc_get D k hk i hi
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem hi] at h'
  exact Option.some.inj h'
theorem posOf_blk_lt {N : ℕ} (D : List (DPT N)) (k : ℕ) (hk : k < D.length) (i : ℕ)
    (hi : i < (blk D[k]).length) : posOf D k + i < (encDP D).length := by
  have h1 := posOf_succ D k hk
  have h2 := posOf_mono D (show k + 1 ≤ D.length by omega)
  rw [posOf_len] at h2
  rw [blk_len] at hi
  omega
theorem blk_eq {N : ℕ} (d : DPT N) : blk d = [((d.2.2.1 : ℕ) : ℤ), ((d.2.2.2 : ℕ) : ℤ), (d.1.length : ℤ)] ++
    (d.1.map (fun v => ((v : ℕ) : ℤ)) ++ ((d.2.1.length : ℤ) :: d.2.1.map (fun v => ((v : ℕ) : ℤ)))) := by
  simp only [blk, List.append_assoc]
theorem blk_y {N : ℕ} (d : DPT N) : (blk d)[0]? = some ((d.2.2.1 : ℕ) : ℤ) := rfl
theorem blk_z {N : ℕ} (d : DPT N) : (blk d)[1]? = some ((d.2.2.2 : ℕ) : ℤ) := rfl
theorem blk_lp {N : ℕ} (d : DPT N) : (blk d)[2]? = some (d.1.length : ℤ) := rfl
theorem blk_p {N : ℕ} (d : DPT N) (i : ℕ) (hi : i < d.1.length) :
    (blk d)[3 + i]? = some ((d.1[i] : ℕ) : ℤ) := by
  rw [blk_eq, List.getElem?_append_right (by simp), List.length_cons, List.length_cons,
    List.length_singleton, show 3 + i - (1 + 1 + 1) = i by omega,
    List.getElem?_append_left (by simpa using hi)]
  simp [hi, ← List.map_eq_flatMap]
theorem blk_lq {N : ℕ} (d : DPT N) : (blk d)[3 + d.1.length]? = some (d.2.1.length : ℤ) := by
  rw [blk_eq, List.getElem?_append_right (by simp), List.length_cons, List.length_cons,
    List.length_singleton, show 3 + d.1.length - (1 + 1 + 1) = d.1.length by omega,
    List.getElem?_append_right (by simp)]
  simp
theorem blk_q {N : ℕ} (d : DPT N) (i : ℕ) (hi : i < d.2.1.length) :
    (blk d)[4 + d.1.length + i]? = some ((d.2.1[i] : ℕ) : ℤ) := by
  rw [blk_eq, List.getElem?_append_right (by simp; omega), List.length_cons, List.length_cons,
    List.length_singleton, show 4 + d.1.length + i - (1 + 1 + 1) = d.1.length + (i + 1) by omega,
    List.getElem?_append_right (by simp)]
  simp [hi, ← List.map_eq_flatMap]
def vs {N : ℕ} (D : List (DPT N)) : List (Fin N) := D.flatMap (fun d => d.1 ++ d.2.1)
theorem vs_nodup {N : ℕ} {I : DPInstance N} {D : List (DPT N)} (h : I.IsDisjointFamily D) :
    (vs D).Nodup := by
  unfold vs
  rw [List.nodup_flatMap]
  refine ⟨fun d hd => ?_, h.2⟩
  obtain ⟨-, ⟨⟨-, hP, -⟩, -⟩, ⟨⟨-, hQ, -⟩, -⟩, hPQ⟩ := h.1 d hd
  exact List.nodup_append.mpr ⟨hP, hQ, fun a ha b hb hab => hPQ ha (hab ▸ hb)⟩
theorem fam_ne {N : ℕ} {I : DPInstance N} {D : List (DPT N)} (h : I.IsDisjointFamily D) :
    ∀ d ∈ D, d.1 ≠ [] ∧ d.2.1 ≠ [] := by
  intro d hd
  obtain ⟨-, ⟨⟨hP, -⟩, -⟩, ⟨⟨hQ, -⟩, -⟩, -⟩ := h.1 d hd
  exact ⟨hP, hQ⟩
theorem flat_blk_le {N : ℕ} : ∀ D : List (DPT N), (∀ d ∈ D, d.1 ≠ [] ∧ d.2.1 ≠ []) →
    (D.flatMap blk).length ≤ 3 * (vs D).length
  | [], _ => by simp
  | d :: D, h => by
    have ih := flat_blk_le D (fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))
    obtain ⟨h1, h2⟩ := h d (List.mem_cons_self ..)
    have := List.length_pos_of_ne_nil h1
    have := List.length_pos_of_ne_nil h2
    simp only [List.flatMap_cons, List.length_append, blk_len, vs] at ih ⊢
    omega
theorem vs_len {N : ℕ} {I : DPInstance N} {D : List (DPT N)} (h : I.IsDisjointFamily D) :
    (vs D).length ≤ N := by
  simpa using (vs_nodup h).length_le_card
theorem encDP_len {N : ℕ} {I : DPInstance N} {D : List (DPT N)} (h : I.IsDisjointFamily D) :
    (encDP D).length ≤ 3 * N + 1 := by
  have h1 := flat_blk_le D (fam_ne h)
  have h2 := vs_len h
  simp only [encDP_eq, List.length_cons]
  omega
theorem fam_len {N : ℕ} {I : DPInstance N} {D : List (DPT N)} (h : I.IsDisjointFamily D) :
    D.length ≤ N := by
  have := posOf_mono D (Nat.zero_le D.length)
  have hlen := encDP_len h
  suffices hs : ∀ D : List (DPT N), (∀ d ∈ D, d.1 ≠ [] ∧ d.2.1 ≠ []) →
      D.length ≤ (vs D).length by
    exact (hs D (fam_ne h)).trans (vs_len h)
  intro D hD
  induction D with
  | nil => simp
  | cons d D ih =>
    have ih' := ih (fun d' hd' => hD d' (List.mem_cons_of_mem _ hd'))
    have := List.length_pos_of_ne_nil (hD d (List.mem_cons_self ..)).1
    simp only [vs, List.flatMap_cons, List.length_append, List.length_cons] at ih' ⊢
    omega
theorem setAlong_snoc {V : Type} [DecidableEq V] :
    ∀ (L : List V) (p : ExtV V → ExtV V) (a b : V), L.getLast? = some a →
      setAlong p (L ++ [b]) = Function.update (setAlong p L) (.orig a) (.orig b)
  | [], _, _, _, h => by simp at h
  | [a'], p, a, b, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; rfl
  | a1 :: a2 :: rest, p, a, b, h => by
    have h' : (a2 :: rest).getLast? = some a := by
      rw [List.getLast?_cons_cons] at h; exact h
    show setAlong (Function.update p (.orig a1) (.orig a2)) ((a2 :: rest) ++ [b]) = _
    rw [setAlong_snoc (a2 :: rest) _ a b h']
    rfl
theorem setAlong_single {V : Type} [DecidableEq V] (p : ExtV V → ExtV V) (a : V) :
    setAlong p [a] = p := rfl
theorem setAlong_take {V : Type} [DecidableEq V] (p : ExtV V → ExtV V) (l : List V) (j : ℕ)
    (hj1 : 1 ≤ j) (hj : j < l.length) :
    setAlong p (l.take (j + 1)) =
      Function.update (setAlong p (l.take j)) (.orig l[j - 1]) (.orig l[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  apply setAlong_snoc
  rw [List.getLast?_take, if_neg (by omega), List.getElem?_eq_getElem (by omega)]
  rfl
theorem modPar_take_succ {V : Type} [DecidableEq V] (p : ExtV V → ExtV V)
    (D : List (List V × List V × V × V)) (k : ℕ) (hk : k < D.length) :
    modPar p (D.take (k + 1)) = setAlong (setAlong (modPar p (D.take k)) D[k].1) D[k].2.1 := by
  simp only [modPar, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem extIdx_lt {N : ℕ} (v : ExtV (Fin N)) : extIdx v < 2 * N + 1 := by
  cases v with
  | orig u => simp [extIdx]; omega
  | aux u => simp [extIdx]; omega
  | f => simp [extIdx]
theorem extIdx_eq_orig {N : ℕ} (v : ExtV (Fin N)) (a : Fin N) (h : extIdx v = (a : ℕ)) :
    v = .orig a := by
  cases v with
  | orig u => simp [extIdx] at h; rw [Fin.ext h]
  | aux u => simp [extIdx] at h; omega
  | f => simp [extIdx] at h; omega
theorem parOf_congr {N : ℕ} {f g : ℕ → ℤ} (h : ∀ i < 2 * N + 1, f i = g i) :
    parOf N f = parOf N g := by
  funext v; simp only [parOf]; rw [h _ (extIdx_lt v)]
theorem parOf_upd {N : ℕ} (f g : ℕ → ℤ) (a b : Fin N)
    (h : ∀ i, g i = if i = (a : ℕ) then ((b : ℕ) : ℤ) else f i) :
    parOf N g = Function.update (parOf N f) (.orig a) (.orig b) := by
  funext v
  simp only [parOf]
  by_cases hv : v = .orig a
  · subst hv
    rw [h, if_pos (by rfl), Function.update_self, Int.toNat_natCast, ABD.eV_orig _ b.2]
  · rw [h, if_neg (fun h' => hv (extIdx_eq_orig v a h')), Function.update_of_ne hv]
    rfl
end ForgetAlt.FA.PARSE
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.PARSE
open Light ECL ForgetAlt BergeMatching.Core ABD
theorem arF_upd {m r r' i : ℕ} (hr : r < 64) (hr' : r' < 64) (hne : r' ≠ r) (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ (cell m r i) v) r' = ar m μ r' :=
  funext fun _ => ar_update_ne hr hr' μ v (Or.inl hne)
theorem ar_upd_eq {m r a : ℕ} (μ : ℕ → ℤ) (w : ℤ) (i : ℕ) :
    ar m (Function.update μ (cell m r a) w) r i = if i = a then w else ar m μ r i := by
  by_cases h : i = a
  · subst h; rw [if_pos rfl, ar_update_same]
  · rw [if_neg h]; simp only [ar]
    rw [Function.update_of_ne]
    intro he; unfold cell at he; omega
theorem arF_same {c : Ctx} {μ μ' : ℕ → ℤ} {E : ℕ → Prop}
    (h : Same c [] [rPAR2] E μ μ') {r : ℕ} (hr : r < 64) (hne : r ≠ rPAR2)
    (hE : ∀ i, ¬ E (cell c.m r i)) : ar c.m μ' r = ar c.m μ r :=
  funext fun i => same_ar h (by simp) (by simp [rPAR2]) hr (by simpa using hne) i (hE i)
def PBnd (N : ℕ) (f : ℕ → ℤ) : Prop := ∀ i < 2 * N + 1, 0 ≤ f i ∧ f i ≤ 2 * N
theorem pbnd_upd {m N : ℕ} {μ : ℕ → ℤ} (h : PBnd N (ar m μ rPAR2)) (a : ℕ) (w : ℤ) (h0 : 0 ≤ w)
    (h1 : w ≤ 2 * N) : PBnd N (ar m (Function.update μ (cell m rPAR2 a) w) rPAR2) := by
  intro i hi
  rw [ar_upd_eq]
  split_ifs
  · exact ⟨h0, h1⟩
  · exact h i hi
theorem setAlong_take_one {V : Type} [DecidableEq V] (p : ExtV V → ExtV V) (l : List V) :
    setAlong p (l.take 1) = p := by
  cases l <;> rfl
def alBody : Stmt := .seq (wr rPAR2 (rdE rDEC (V 4)) (rdE rDEC (V 3))) (.set 4 (V 3))
def alongB : Stmt := .seq (.set 4 (V 1))
  (.seq (forL 3 (addE (V 1) (C 1)) (addE (V 1) (V 2)) alBody) (.set 0 (rdE rDEC (V 4))))
example : (A rPAR2 (rdE rDEC (V 4))).faOK = true := by decide
set_option maxHeartbeats 400000 in
theorem along_spec (c : Ctx) (P : Program) (N : ℕ) (hN : (2 * N : ℤ) ≤ c.B) (s : ℕ)
    (l : List (Fin N)) (hl : l ≠ []) (hs : ((s + l.length : ℕ) : ℤ) ≤ c.B) :
    SpecP c P 0 alongB [(s : ℤ), (l.length : ℤ)]
      (fun μ => ∀ i (hi : i < l.length), ar c.m μ rDEC (s + i) = ((l[i] : ℕ) : ℤ))
      (fun _ => 100 * (l.length + 1))
      (fun μ μ' r => Same c [] [rPAR2] (fun _ => False) μ μ' ∧
        (∃ t, l.getLast? = some t ∧ r = ((t : ℕ) : ℤ)) ∧
        parOf N (ar c.m μ' rPAR2) = setAlong (parOf N (ar c.m μ rPAR2)) l ∧
        (PBnd N (ar c.m μ rPAR2) → PBnd N (ar c.m μ' rPAR2))) := by
  intro hargs d μ hd hstd hpre
  have hB := c.B_ge
  have hlen : 1 ≤ l.length := List.length_pos_of_ne_nil hl
  have hPB0 := PB_frame _ hargs hstd
  have h4 := hstd.2
  have hvB : ∀ v : Fin N, (((v : ℕ) : ℤ)) ≤ c.B := fun v => by have := v.2; push_cast; omega
  let p0 := parOf N (ar c.m μ rPAR2)
  let I : ℕ → State → Prop := fun j σ' =>
    σ'.loc 3 = j ∧ σ'.loc 4 + 1 = j ∧ σ'.loc 1 = s ∧ σ'.loc 2 = l.length ∧ σ'.loc 0 = 0 ∧
      PB c.B σ' ∧ Std c σ'.mem ∧ Same c [] [rPAR2] (fun _ => False) μ σ'.mem ∧
      parOf N (ar c.m σ'.mem rPAR2) = setAlong p0 (l.take (j - s)) ∧
      (PBnd N (ar c.m μ rPAR2) → PBnd N (ar c.m σ'.mem rPAR2))
  unfold alongB
  refine Ends.seq' 3 (100 * (l.length + 1) - 3) (e_set hPB0 rfl (by decide) rfl (by decide) ?_)
    (by beta_reduce; omega)
  have hPB1 := PB_set hPB0 4 (v := s) (by positivity) (by push_cast at hs ⊢; omega)
  refine Ends.seq' (100 * (l.length + 1) - 13) 10 (Ends.forL' (s + 1) (s + l.length) (by omega) I
    (fun _ => 60) (sfe hPB1 _ rfl (by decide)) (by simp [frame]) ?_ ?_ ?_ ?_ ?_ ?_) (by omega)
  · refine ⟨by simp, by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      PB_set hPB1 3 (by positivity) (by push_cast at hs ⊢; omega), hstd, Same.refl _ _ _ _ _, ?_,
      id⟩
    show parOf N (ar c.m μ rPAR2) = setAlong p0 (l.take (s + 1 - s))
    rw [show s + 1 - s = 1 by omega, setAlong_take_one]
  · intro j σ' _ hj ⟨h3, h4', h1, h2, h0, hp, hst, hsame, hpar, hbnd⟩
    exact ⟨h3, sfe hp _ rfl (by decide), by simp [h1, h2]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast at hs ⊢; omega)
  · intro j σ' hj1 hj ⟨h3, h4', h1, h2, h0, hp, hst, hsame, hpar, hbnd⟩
    have hdec := arF_same hsame (r := rDEC) (by decide) (by decide) (fun _ h => h)
    have hi1 : j - s - 1 < l.length := by omega
    have hi2 : j - s < l.length := by omega
    have ha : ar c.m σ'.mem rDEC (j - 1) = ((l[j - s - 1] : ℕ) : ℤ) := by
      have := hpre _ hi1; rw [show s + (j - s - 1) = j - 1 by omega] at this; rw [hdec]; exact this
    have hb : ar c.m σ'.mem rDEC j = ((l[j - s] : ℕ) : ℤ) := by
      have := hpre _ hi2; rw [show s + (j - s) = j by omega] at this; rw [hdec]; exact this
    have h4j : σ'.loc 4 = ((j - 1 : ℕ) : ℤ) := by push_cast [show 1 ≤ j by omega]; omega
    unfold alBody
    refine Ends.seq' 50 10 (e_wr (i := (l[j - s - 1] : ℕ)) (w := ((l[j - s] : ℕ) : ℤ)) (by decide) hp
      hst.2 (by decide) (by decide) rfl (by decide)
      ((val_rdE hst.2 _ _ (j - 1) (by simp [h4j])).trans ha) (hvB _)
      ((val_rdE hst.2 _ _ j (by simp [h3])).trans hb) (by decide) ?_) (by norm_num)
    refine e_set (v := (j : ℤ)) (PB_store hp _ (by positivity) (hvB _)) rfl (by decide)
      (by simp [h3]) (by decide) ?_
    refine ⟨by simp [h3], by simp [h3], by simp [h3], by simp [h1], by simp [h2], by simp [h0],
      PB_set (PB_set (PB_store hp _ (by positivity) (hvB _)) 4 (by positivity)
        (by push_cast at hs ⊢; omega)) 3 (by positivity) (by push_cast at hs ⊢; omega),
      Std.store_arr hst (by positivity) (hvB _), hsame.trans (Same.store_arr (by simp) _ _), ?_, ?_⟩
    · show parOf N (ar c.m (Function.update σ'.mem (cell c.m rPAR2 (l[j - s - 1] : ℕ)) _) rPAR2) =
        setAlong p0 (l.take (j + 1 - s))
      rw [parOf_upd (ar c.m σ'.mem rPAR2) _ l[j - s - 1] l[j - s] (fun i => ar_upd_eq _ _ i), hpar,
        show j + 1 - s = (j - s) + 1 by omega, setAlong_take p0 l (j - s) (by omega) hi2]
    · intro h
      exact pbnd_upd (hbnd h) _ _ (by positivity) (by have := (l[j - s]).2; push_cast; omega)
  · intro σ' ⟨h3, h4', h1, h2, h0, hp, hst, hsame, hpar, hbnd⟩
    have hdec := arF_same hsame (r := rDEC) (by decide) (by decide) (fun _ h => h)
    have hil : l.length - 1 < l.length := by omega
    have h4j : σ'.loc 4 = ((s + (l.length - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hlen]; push_cast; omega
    have hlast : ar c.m σ'.mem rDEC (s + (l.length - 1)) = ((l[l.length - 1] : ℕ) : ℤ) := by
      rw [hdec]; exact hpre _ hil
    refine e_set (v := ((l[l.length - 1] : ℕ) : ℤ)) hp rfl (by decide)
      ((val_rdE hst.2 _ _ (s + (l.length - 1)) (by simp [h4j])).trans hlast) (by decide) ?_
    refine ⟨hst, by simp, by simpa using hvB _, hsame, ⟨l[l.length - 1], ?_, by simp⟩, ?_, hbnd⟩
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hil]
    · rw [hpar, show s + l.length - s = l.length by omega, List.take_length]
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    simp only [Expr.cost, addE, V, C, rdE, A, hdE, mulE]
    omega
end ForgetAlt.FA.PARSE
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.PARSE
open Light ECL ForgetAlt BergeMatching.Core ABD
def E4 (c : Ctx) (k : ℕ) (a : ℕ) : Prop :=
  a = cell c.m rDY k ∨ a = cell c.m rDZ k ∨ a = cell c.m rDS k ∨ a = cell c.m rDT k
theorem E4_not {c : Ctx} {k : ℕ} {r : ℕ} (hr : r < 64) (h : r ≠ rDY ∧ r ≠ rDZ ∧ r ≠ rDS ∧ r ≠ rDT)
    (i : ℕ) : ¬ E4 c k (cell c.m r i) := by
  rintro (h' | h' | h' | h') <;>
  · have := (cell_inj hr (by decide) h').1; simp_all
def oneB : Stmt :=
  .seq (wr rDY (V 1) (rdE rDEC (V 2)))
  (.seq (wr rDZ (V 1) (rdE rDEC (addE (V 2) (C 1))))
  (.seq (.set 3 (rdE rDEC (addE (V 2) (C 2))))
  (.seq (.call 52 [C 0, addE (V 2) (C 3), V 3] 4)
  (.seq (wr rDS (V 1) (V 4))
  (.seq (.set 5 (addE (addE (V 2) (C 3)) (V 3)))
  (.seq (.set 6 (rdE rDEC (V 5)))
  (.seq (.call 52 [C 0, addE (V 5) (C 1), V 6] 4)
  (.seq (wr rDT (V 1) (V 4))
  (.set 0 (addE (addE (V 5) (C 1)) (V 6)))))))))))
theorem rd_blk {c : Ctx} {μ : ℕ → ℤ} {N pos : ℕ} {dd : DPT N}
    (hpre : ∀ i (hi : i < (blk dd).length), ar c.m μ rDEC (pos + i) = (blk dd)[i]) {i : ℕ} {v : ℤ}
    (h : (blk dd)[i]? = some v) : ar c.m μ rDEC (pos + i) = v := by
  obtain ⟨hi, h'⟩ := List.getElem?_eq_some_iff.mp h
  rw [hpre i hi, h']
set_option maxHeartbeats 1000000 in
theorem one_spec (c : Ctx) (P : Program) (hP52 : P[52]? = some alongB) (N : ℕ)
    (hN : (2 * N : ℤ) ≤ c.B) (k pos : ℕ) (dd : DPT N) (hP : dd.1 ≠ []) (hQ : dd.2.1 ≠ [])
    (hk : (k : ℤ) ≤ c.B) (hpos : ((pos + (4 + dd.1.length + dd.2.1.length) : ℕ) : ℤ) ≤ c.B) :
    SpecP c P 1 oneB [(k : ℤ), (pos : ℤ)]
      (fun μ => ∀ i (hi : i < (blk dd).length), ar c.m μ rDEC (pos + i) = (blk dd)[i])
      (fun _ => 300 * (4 + dd.1.length + dd.2.1.length))
      (fun μ μ' r => Same c [] [rPAR2] (E4 c k) μ μ' ∧
        r = ((pos + (4 + dd.1.length + dd.2.1.length) : ℕ) : ℤ) ∧
        ar c.m μ' rDY k = ((dd.2.2.1 : ℕ) : ℤ) ∧ ar c.m μ' rDZ k = ((dd.2.2.2 : ℕ) : ℤ) ∧
        (∃ s, dd.1.getLast? = some s ∧ ar c.m μ' rDS k = ((s : ℕ) : ℤ)) ∧
        (∃ t, dd.2.1.getLast? = some t ∧ ar c.m μ' rDT k = ((t : ℕ) : ℤ)) ∧
        parOf N (ar c.m μ' rPAR2) = setAlong (setAlong (parOf N (ar c.m μ rPAR2)) dd.1) dd.2.1 ∧
        (PBnd N (ar c.m μ rPAR2) → PBnd N (ar c.m μ' rPAR2))) := by
  intro hargs d μ hd hstd hpre
  beta_reduce
  have hB := c.B_ge
  have h4 := hstd.2
  have ha1 : 1 ≤ dd.1.length := List.length_pos_of_ne_nil hP
  have hb1 : 1 ≤ dd.2.1.length := List.length_pos_of_ne_nil hQ
  have hvB : ∀ v : Fin N, (((v : ℕ) : ℤ)) ≤ c.B := fun v => by have := v.2; push_cast; omega
  have hPB0 := PB_frame _ hargs hstd
  have hy := rd_blk hpre (blk_y dd)
  have hz := rd_blk hpre (blk_z dd)
  have hlp := rd_blk hpre (blk_lp dd)
  have hlq := rd_blk hpre (blk_lq dd)
  have hpp : ∀ i (hi : i < dd.1.length), ar c.m μ rDEC (pos + 3 + i) = ((dd.1[i] : ℕ) : ℤ) := fun i hi => by
    rw [show pos + 3 + i = pos + (3 + i) by omega]; exact rd_blk hpre (blk_p dd i hi)
  have hqq : ∀ i (hi : i < dd.2.1.length), ar c.m μ rDEC (pos + 3 + dd.1.length + 1 + i) = ((dd.2.1[i] : ℕ) : ℤ) :=
    fun i hi => by
      rw [show pos + 3 + dd.1.length + 1 + i = pos + (4 + dd.1.length + i) by omega]; exact rd_blk hpre (blk_q dd i hi)
  have hposB : ∀ j ≤ pos + (4 + dd.1.length + dd.2.1.length), (j : ℤ) ≤ c.B := fun j hj => by
    have : (j : ℤ) ≤ ((pos + (4 + dd.1.length + dd.2.1.length) : ℕ) : ℤ) := by exact_mod_cast hj
    omega
  unfold oneB
  refine Ends.seq' 40 (40 + 30 + (20 + 100 * (dd.1.length + 1)) + 230 + 100 * (dd.2.1.length + 1))
    (e_wr (i := k) (w := ((dd.2.2.1 : ℕ) : ℤ)) (by decide) hPB0 h4 (by decide) (by decide) rfl
      (by decide) (by simp) hk ((val_rdE h4 _ _ pos (by simp)).trans hy) (by decide) ?_) (by omega)
  set μ1 := Function.update μ (cell c.m rDY k) ((dd.2.2.1 : ℕ) : ℤ) with hμ1
  have hPB1 := PB_store hPB0 (cell c.m rDY k) (v := ((dd.2.2.1 : ℕ) : ℤ)) (by positivity) (hvB _)
  have hst1 : Std c μ1 := Std.store_arr hstd (v := ((dd.2.2.1 : ℕ) : ℤ)) (by positivity) (hvB _)
  have d1 : ar c.m μ1 rDEC = ar c.m μ rDEC := arF_upd (by decide) (by decide) (by decide) _ _
  refine Ends.seq' 40 (30 + (20 + 100 * (dd.1.length + 1)) + 230 + 100 * (dd.2.1.length + 1))
    (e_wr (i := k) (w := ((dd.2.2.2 : ℕ) : ℤ)) (by decide) hPB1 hst1.2 (by decide) (by decide) rfl
      (by decide) (by simp) hk ((val_rdE hst1.2 _ _ (pos + 1) (by simp)).trans (by rw [d1, hz]))
      (by decide) ?_) (by omega)
  set μ2 := Function.update μ1 (cell c.m rDZ k) ((dd.2.2.2 : ℕ) : ℤ) with hμ2
  have hPB2 := PB_store hPB1 (cell c.m rDZ k) (v := ((dd.2.2.2 : ℕ) : ℤ)) (by positivity) (hvB _)
  have hst2 : Std c μ2 := Std.store_arr hst1 (v := ((dd.2.2.2 : ℕ) : ℤ)) (by positivity) (hvB _)
  have d2 : ar c.m μ2 rDEC = ar c.m μ rDEC := by
    rw [hμ2, arF_upd (by decide) (by decide) (by decide), d1]
  refine Ends.seq' 30 ((20 + 100 * (dd.1.length + 1)) + 230 + 100 * (dd.2.1.length + 1))
    (e_set (v := (dd.1.length : ℤ)) hPB2 rfl (by decide)
      ((val_rdE hst2.2 _ _ (pos + 2) (by simp)).trans (by rw [d2, hlp])) (by decide) ?_) (by omega)
  have hPB3 := PB_set hPB2 3 (v := (dd.1.length : ℤ)) (by positivity) (hposB dd.1.length (by omega))
  have hsP : (((pos + 3 + dd.1.length : ℕ)) : ℤ) ≤ c.B := hposB _ (by omega)
  have hsQ : (((pos + 3 + dd.1.length + 1 + dd.2.1.length : ℕ)) : ℤ) ≤ c.B := hposB _ (by omega)
  refine Ends.seq' (20 + 100 * (dd.1.length + 1)) (230 + 100 * (dd.2.1.length + 1))
    (SpecP.call (along_spec c P N hN (pos + 3) dd.1 hP hsP) hP52 (by omega) (by omega) (sf_all hPB3 _ rfl)
      (by simp) (by
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨by positivity, by have := hposB (pos + 3) (by omega); push_cast at this ⊢; omega⟩
        · exact ⟨by positivity, hposB dd.1.length (by omega)⟩) hst2
      (fun i hi => by rw [d2]; exact hpp i hi) ?_
      (by simp [Expr.cost, addE, V, C])) (by omega)
  rintro μ3 r3 hst3 hr0 hrB ⟨hs3, ⟨t3, ht3, hrt3⟩, hpar3, hbnd3⟩
  have hPB4 := PB_set (PB_mk hPB3.1 hst3) 4 hr0 hrB
  have d3 : ar c.m μ3 rDEC = ar c.m μ rDEC := by
    rw [arF_same hs3 (by decide) (by decide) (fun _ h => h), d2]
  refine Ends.seq' 30 (200 + 100 * (dd.2.1.length + 1))
    (e_wr (i := k) (w := r3) (by decide) hPB4 hst3.2 (by decide) (by decide) rfl
      (by decide) (by simp) hk (by simp) (by decide) ?_) (by omega)
  set μ4 := Function.update μ3 (cell c.m rDS k) r3 with hμ4
  have hPB5 := PB_store hPB4 (cell c.m rDS k) hr0 hrB
  have hst4 : Std c μ4 := Std.store_arr hst3 hr0 hrB
  have d4 : ar c.m μ4 rDEC = ar c.m μ rDEC := by
    rw [hμ4, arF_upd (by decide) (by decide) (by decide), d3]
  refine Ends.seq' 10 (190 + 100 * (dd.2.1.length + 1))
    (e_set (v := ((pos + 3 + dd.1.length : ℕ) : ℤ)) hPB5 rfl (by decide) (by simp) (by decide) ?_) (by omega)
  have hPB6 := PB_set hPB5 5 (v := ((pos + 3 + dd.1.length : ℕ) : ℤ)) (by positivity) (hposB _ (by omega))
  refine Ends.seq' 30 (160 + 100 * (dd.2.1.length + 1))
    (e_set (v := (dd.2.1.length : ℤ)) hPB6 rfl (by decide)
      ((val_rdE hst4.2 _ _ (pos + 3 + dd.1.length) (by simp)).trans (by
        rw [d4, show pos + 3 + dd.1.length = pos + (3 + dd.1.length) by omega, hlq])) (by decide) ?_) (by omega)
  have hPB7 := PB_set hPB6 6 (v := (dd.2.1.length : ℤ)) (by positivity) (hposB dd.2.1.length (by omega))
  refine Ends.seq' (20 + 100 * (dd.2.1.length + 1)) 140
    (SpecP.call (along_spec c P N hN (pos + 3 + dd.1.length + 1) dd.2.1 hQ hsQ) hP52
      (by omega) (by omega) (sf_all hPB7 _ rfl)
      (by simp) (by
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨by positivity, hposB _ (by omega)⟩
        · exact ⟨by positivity, hposB dd.2.1.length (by omega)⟩) hst4
      (fun i hi => by rw [d4]; exact hqq i hi) ?_
      (by simp [Expr.cost, addE, V, C])) (by omega)
  rintro μ5 r5 hst5 hr50 hr5B ⟨hs5, ⟨t5, ht5, hrt5⟩, hpar5, hbnd5⟩
  have hPB8 := PB_set (PB_mk hPB7.1 hst5) 4 hr50 hr5B
  refine Ends.seq' 30 10
    (e_wr (i := k) (w := r5) (by decide) hPB8 hst5.2 (by decide) (by decide) rfl
      (by decide) (by simp) hk (by simp) (by decide) ?_) (by omega)
  set μ6 := Function.update μ5 (cell c.m rDT k) r5 with hμ6
  have hPB9 := PB_store hPB8 (cell c.m rDT k) hr50 hr5B
  have hst6 : Std c μ6 := Std.store_arr hst5 hr50 hr5B
  refine e_set (v := ((pos + (4 + dd.1.length + dd.2.1.length) : ℕ) : ℤ)) hPB9 rfl (by decide)
    (by simp; push_cast; ring) (by decide) ?_
  have nE : ∀ r, r < 64 → r ≠ rDY ∧ r ≠ rDZ ∧ r ≠ rDS ∧ r ≠ rDT → ∀ i, ¬ E4 c k (cell c.m r i) :=
    fun r hr h i => E4_not hr h i
  have sameF : ∀ {μa μb : ℕ → ℤ}, Same c [] [rPAR2] (fun _ => False) μa μb →
      Same c [] [rPAR2] (E4 c k) μa μb := fun h => h.mono (by simp) (by simp) (fun _ h => h.elim)
  refine ⟨hst6, by simp; positivity, by simpa using hposB _ le_rfl, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((Same.store_extra (Or.inl rfl) _ _).trans (Same.store_extra (Or.inr (Or.inl rfl)) _ _)).trans
      (sameF hs3)).trans (Same.store_extra (Or.inr (Or.inr (Or.inl rfl))) _ _)).trans
      (sameF hs5)).trans (Same.store_extra (Or.inr (Or.inr (Or.inr rfl))) _ _)
  · show ar c.m μ6 rDY k = _
    rw [hμ6, arF_upd (by decide) (by decide) (by decide),
      arF_same hs5 (by decide) (by decide) (fun _ h => h), hμ4, arF_upd (by decide) (by decide)
      (by decide), arF_same hs3 (by decide) (by decide) (fun _ h => h), hμ2,
      arF_upd (by decide) (by decide) (by decide), hμ1, ar_update_same]
  · show ar c.m μ6 rDZ k = _
    rw [hμ6, arF_upd (by decide) (by decide) (by decide),
      arF_same hs5 (by decide) (by decide) (fun _ h => h), hμ4, arF_upd (by decide) (by decide)
      (by decide), arF_same hs3 (by decide) (by decide) (fun _ h => h), hμ2, ar_update_same]
  · refine ⟨t3, ht3, ?_⟩
    show ar c.m μ6 rDS k = _
    rw [hμ6, arF_upd (by decide) (by decide) (by decide),
      arF_same hs5 (by decide) (by decide) (fun _ h => h), hμ4, ar_update_same, hrt3]
  · refine ⟨t5, ht5, ?_⟩
    show ar c.m μ6 rDT k = _
    rw [hμ6, ar_update_same, hrt5]
  · show parOf N (ar c.m μ6 rPAR2) = _
    rw [hμ6, arF_upd (by decide) (by decide) (by decide), hpar5, hμ4,
      arF_upd (by decide) (by decide) (by decide), hpar3, hμ2,
      arF_upd (by decide) (by decide) (by decide), hμ1, arF_upd (by decide) (by decide) (by decide)]
  · intro hb0
    show PBnd N (ar c.m μ6 rPAR2)
    rw [hμ6, arF_upd (by decide) (by decide) (by decide)]
    apply hbnd5
    rw [hμ4, arF_upd (by decide) (by decide) (by decide)]
    apply hbnd3
    rw [hμ2, arF_upd (by decide) (by decide) (by decide), hμ1,
      arF_upd (by decide) (by decide) (by decide)]
    exact hb0
end ForgetAlt.FA.PARSE
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.PARSE
open Light ECL ForgetAlt BergeMatching.Core ABD
def cpBody : Stmt := wr rPAR2 (V 1) (rdE rPAR (V 1))
def mainB : Stmt :=
  .seq (forL 1 (C 0) (hdE 6) cpBody)
  (.seq (.set 2 (C 1))
  (.seq (forL 1 (C 0) (rdE rDEC (C 0)) (.call 51 [C 0, V 1, V 2] 2))
  (.seq (.store (C 14) (rdE rDEC (C 0)))
  (.set 0 (C 0)))))
def bodies : List (ℕ × Stmt) := [(50, mainB), (51, oneB), (52, alongB)]
theorem sum_posOf {N : ℕ} (D : List (DPT N)) (n : ℕ) :
    (∑ i ∈ Finset.range n, (posOf D (i + 1) - posOf D i)) + posOf D 0 = posOf D n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := posOf_le_succ D n
    omega
theorem E4_ne {c : Ctx} {k k' r : ℕ} (hr : r < 64) (h : k' ≠ k) : ¬ E4 c k (cell c.m r k') := by
  rintro (h' | h' | h' | h') <;>
  · exact h (cell_inj hr (by decide) h').2
theorem Same.absorb {c : Ctx} {hs rs : List ℕ} {E : ℕ → Prop} {μ μ' : ℕ → ℤ}
    (h : Same c hs rs E μ μ') (hE : ∀ a, E a → ∃ r ∈ rs, ∃ i, a = cell c.m r i) :
    Same c hs rs (fun _ => False) μ μ' := by
  intro a h1 h2 _
  refine h a h1 h2 (fun he => ?_)
  obtain ⟨r, hr, i, rfl⟩ := hE a he
  exact h2 r hr i rfl
set_option maxHeartbeats 2000000 in
theorem main_spec (c : Ctx) (P : Program) {n : ℕ} (x : AugInstance n) (hm : c.m = x.edges.length)
    (hP : HasBodies P bodies) (D : List (DPT (n0 x))) :
    SpecP c P 8 mainB [] (St4 c x D) (fun _ => 4000 * (c.m + 1))
      (fun μ μ' _ => St5 c x D μ' ∧
        Same c [14, 36, 37, 38, 39] [36, 37, 38, 39, 40] (fun _ => False) μ μ') := by
  intro hargs d μ hd hstd hst4
  have hP51 : P[51]? = some oneB := hP (51, oneB) (by simp [bodies])
  have hP52 : P[52]? = some alongB := hP (52, alongB) (by simp [bodies])
  obtain ⟨hst, hfam, hdec⟩ := hst4
  have hB := c.B_ge
  have hcB := c.hB
  have hn0 := n0_le x
  have hN : (2 * n0 x : ℤ) ≤ c.B := by push_cast; omega
  have h6 : μ 6 = 2 * (n0 x : ℤ) + 1 := hst.1.2.2.2.2.1
  have hparb := hst.2.2.1
  have hlen := encDP_len hfam
  have hDl := fam_len hfam
  have hne := fam_ne hfam
  have hposB : ∀ k, (posOf D k : ℤ) ≤ c.B := fun k => by
    have h1 := posOf_mono D (show k ≤ k + D.length by omega)
    have h2 : posOf D (k + D.length) = posOf D D.length := by
      simp only [posOf]; rw [List.take_of_length_le (by omega), List.take_of_length_le le_rfl]
    rw [h2, posOf_len] at h1
    have : posOf D k ≤ 3 * n0 x + 1 := by omega
    push_cast; omega
  have hdec0 : ar c.m μ rDEC 0 = (D.length : ℤ) := hdec 0 (by simp [encDP_eq])
  have hPB0 := PB_frame [] hargs hstd
  let p0 := parOf (n0 x) (ar c.m μ rPAR)
  unfold mainB
  let Ic : ℕ → State → Prop := fun j σ' =>
    σ'.loc 1 = j ∧ σ'.loc 0 = 0 ∧ PB c.B σ' ∧ Std c σ'.mem ∧
      Same c [] [rPAR2] (fun _ => False) μ σ'.mem ∧ ∀ i < j, ar c.m σ'.mem rPAR2 i = ar c.m μ rPAR i
  refine Ends.seq' (50 * (2 * n0 x + 1) + 10) (4000 * (c.m + 1) - (50 * (2 * n0 x + 1) + 10))
    (Ends.forL' 0 (2 * n0 x + 1) (Nat.zero_le _) Ic (fun _ => 40)
      (sfe hPB0 _ rfl (by decide)) (by simp) ?_ ?_ ?_ ?_ ?_ (by
        simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, hdE, Expr.cost, Nat.sub_zero]
        omega)) (by beta_reduce; omega)
  · exact ⟨by simp, by simp [frame], PB_set hPB0 1 (by simp) (by simp; omega), hstd,
      Same.refl _ _ _ _ _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · intro j σ' _ hj ⟨h1, h0, hp, hs, hsame, hcp⟩
    have : σ'.mem 6 = μ 6 := same_hdr hsame (by simp) (by norm_num) (fun h => h)
    exact ⟨h1, sfe hp _ rfl (by decide), by simp only [val_hdE, this, h6]; push_cast; ring⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj ⟨h1, h0, hp, hs, hsame, hcp⟩
    have hpar' := arF_same hsame (r := rPAR) (by decide) (by decide) (fun _ h => h)
    have hjB : (j : ℤ) ≤ c.B := by push_cast; omega
    have hw := hparb j hj
    have hwB : ar c.m μ rPAR j ≤ c.B := by omega
    unfold cpBody
    refine e_wr (i := j) (w := ar c.m μ rPAR j) (by decide) hp hs.2 (by decide)
      (by decide) rfl (by decide) (by simp [h1]) hjB
      ((val_rdE hs.2 _ _ j (by simp [h1])).trans (by rw [hpar'])) (by decide) ?_
    refine ⟨by simp [h1], by simp, by simp [h0], PB_set (PB_store hp _ hw.1 hwB) 1 (by positivity)
      (by push_cast; omega), Std.store_arr hs hw.1 hwB, hsame.trans (Same.store_arr (by simp) _ _),
      fun i hi => ?_⟩
    show ar c.m (Function.update σ'.mem (cell c.m rPAR2 j) _) rPAR2 i = _
    rw [ar_upd_eq]
    split_ifs with hij
    · rw [hij]
    · exact hcp i (by omega)
  intro σc ⟨hc1, hc0, hcp, hcs, hcsame, hccp⟩
  have hparc : parOf (n0 x) (ar c.m σc.mem rPAR2) = p0 := parOf_congr hccp
  have hbndc : PBnd (n0 x) (ar c.m σc.mem rPAR2) := fun i hi => by rw [hccp i hi]; exact hparb i hi
  refine Ends.seq' 2 (4000 * (c.m + 1) - (50 * (2 * n0 x + 1) + 10) - 2)
    (e_set (v := 1) hcp rfl (by decide) (by simp) (by decide) ?_) (by omega)
  have hcp2 := PB_set hcp 2 (v := 1) (by norm_num) (by omega)
  let Im : ℕ → State → Prop := fun k σ' =>
    σ'.loc 1 = k ∧ σ'.loc 2 = posOf D k ∧ σ'.loc 0 = 0 ∧ PB c.B σ' ∧ Std c σ'.mem ∧
      Same c [] [rPAR2] (fun a => ∃ k' < k, E4 c k' a) μ σ'.mem ∧
      parOf (n0 x) (ar c.m σ'.mem rPAR2) = modPar p0 (D.take k) ∧ PBnd (n0 x) (ar c.m σ'.mem rPAR2) ∧
      ∀ k' (hk' : k' < k) (hkD : k' < D.length),
        ar c.m σ'.mem rDY k' = ((D[k'].2.2.1 : ℕ) : ℤ) ∧ ar c.m σ'.mem rDZ k' = ((D[k'].2.2.2 : ℕ) : ℤ) ∧
        (∃ s, D[k'].1.getLast? = some s ∧ ar c.m σ'.mem rDS k' = ((s : ℕ) : ℤ)) ∧
        (∃ t, D[k'].2.1.getLast? = some t ∧ ar c.m σ'.mem rDT k' = ((t : ℕ) : ℤ))
  have hdecI : ∀ {k : ℕ} {μ' : ℕ → ℤ}, Same c [] [rPAR2] (fun a => ∃ k' < k, E4 c k' a) μ μ' →
      ar c.m μ' rDEC = ar c.m μ rDEC := fun h =>
    arF_same h (by decide) (by decide) (fun i ⟨k', _, hE⟩ => E4_not (by decide) (by decide) i hE)
  have hTm : (C 0).cost + 1 + (∑ k ∈ Finset.Ico 0 D.length, ((rdE rDEC (C 0)).cost + 3 +
      ((20 + 300 * (posOf D (k + 1) - posOf D k)) + 4))) + ((rdE rDEC (C 0)).cost + 3) ≤
      40 * D.length + 300 * (posOf D D.length) + 20 := by
    have hs := sum_posOf D D.length
    rw [← Finset.range_eq_Ico]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      ← Finset.mul_sum]
    simp only [C, rdE, A, hdE, addE, mulE, Expr.cost]
    rw [posOf_zero] at hs
    omega
  refine Ends.seq' (40 * D.length + 300 * (posOf D D.length) + 20)
    (4000 * (c.m + 1) - (50 * (2 * n0 x + 1) + 10) - 2 - (40 * D.length + 300 * (posOf D D.length) + 20))
    (Ends.forL' 0 D.length (Nat.zero_le _) Im (fun k => 20 + 300 * (posOf D (k + 1) - posOf D k))
      (sfe hcp2 _ rfl (by decide)) (by simp) ?_ ?_ ?_ ?_ ?_ hTm) (by
        rw [posOf_len]; omega)
  · refine ⟨by simp, by simp [posOf_zero], by simp [hc0], PB_set hcp2 1 (by simp) (by simp; omega),
      hcs, hcsame.mono (by simp) (by simp) (fun _ h => h.elim), ?_, hbndc,
      fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
    simp only [List.take_zero]; exact hparc
  · intro k σ' _ hk ⟨h1, h2, h0, hp, hs, hsame, hpar, hbnd, hout⟩
    refine ⟨h1, sfe hp _ rfl (by decide), ?_⟩
    rw [val_rdE hs.2 _ _ 0 (by simp), hdecI hsame, hdec0]
  · intro k σ' _ hk _
    exact c.small_word (by push_cast; omega)
  · intro k σ' _ hk ⟨h1, h2, h0, hp, hs, hsame, hpar, hbnd, hout⟩
    have hsucc := posOf_succ D k hk
    have hkB : (k : ℤ) ≤ c.B := by push_cast; omega
    have hpB : ((posOf D k + (4 + D[k].1.length + D[k].2.1.length) : ℕ) : ℤ) ≤ c.B := by
      rw [← hsucc]; exact hposB _
    refine SpecP.call (one_spec c P hP52 (n0 x) hN k (posOf D k) D[k] (hne _ (List.getElem_mem hk)).1
      (hne _ (List.getElem_mem hk)).2 hkB hpB) hP51 (by omega) (by omega) (sf_all hp _ rfl)
      (by simp [h1, h2]) (by
        intro a ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨by positivity, hkB⟩
        · exact ⟨by positivity, hposB k⟩) hs (fun i hi => by
          rw [hdecI hsame, hdec _ (posOf_blk_lt D k hk i hi), enc_blk D k hk i hi]) ?_
      (by simp [Expr.cost, V, C]; rw [hsucc]; omega)
    rintro μ' r hs' hr0 hrB ⟨hsame', hr, hy, hz, hS, hT, hpar', hbnd'⟩
    refine ⟨by simp [h1], by simp, by simp [hr, hsucc], by simp [h0], ?_, hs', ?_, ?_, hbnd' hbnd, ?_⟩
    · exact PB_set (PB_set (PB_mk hp.1 hs') 2 hr0 hrB) 1 (by positivity) (by push_cast; omega)
    · exact (hsame.mono (by simp) (by simp) (fun a ⟨k', hk', h⟩ => ⟨k', by omega, h⟩)).trans
        (hsame'.mono (by simp) (by simp) (fun a h => ⟨k, by omega, h⟩))
    · show parOf (n0 x) (ar c.m μ' rPAR2) = modPar p0 (D.take (k + 1))
      rw [hpar', hpar, modPar_take_succ p0 D k hk]
    · intro k' hk' hkD
      by_cases hkk : k' = k
      · subst hkk
        exact ⟨hy, hz, hS, hT⟩
      · have e : ∀ r, r < 64 → r ≠ rPAR2 → ar c.m μ' r k' = ar c.m σ'.mem r k' := fun r hr hr2 =>
          same_ar hsame' (by simp) (by simp [rPAR2]) hr (by simpa using hr2) k' (E4_ne hr hkk)
        obtain ⟨a1, a2, a3, a4⟩ := hout k' (by omega) hkD
        rw [e rDY (by decide) (by decide), e rDZ (by decide) (by decide),
          e rDS (by decide) (by decide), e rDT (by decide) (by decide)]
        exact ⟨a1, a2, a3, a4⟩
  intro σf ⟨hf1, hf2, hf0, hfp, hfs, hfsame, hfpar, hfbnd, hfout⟩
  have hDB : (D.length : ℤ) ≤ c.B := by push_cast; omega
  have hpl := posOf_len D
  refine Ends.seq' 20 10 (e_sth (by decide) hfp rfl (by decide)
    ((val_rdE hfs.2 _ _ 0 (by simp)).trans (by rw [hdecI hfsame, hdec0])) (by decide) ?_)
    (by omega)
  refine e_set (v := 0) (PB_store hfp 14 (by positivity) hDB) rfl (by decide) (by simp) (by decide) ?_
  have hsF : Same c [14, 36, 37, 38, 39] [36, 37, 38, 39, 40] (fun _ => False) μ
      (Function.update σf.mem 14 (D.length : ℤ)) := by
    refine (Same.absorb (hfsame.mono (hs' := [14, 36, 37, 38, 39]) (rs' := [36, 37, 38, 39, 40])
      (by simp) (by simp [rPAR2]) (fun _ h => h)) ?_).trans (Same.store_hdr (by simp) _ _)
    rintro a ⟨k', _, h | h | h | h⟩
    · exact ⟨39, by simp, k', h⟩
    · exact ⟨40, by simp, k', h⟩
    · exact ⟨37, by simp, k', h⟩
    · exact ⟨38, by simp, k', h⟩
  have hfr : SmallFrame [14, 36, 37, 38, 39] [36, 37, 38, 39, 40] (fun _ => False) c :=
    ⟨by simp, by simp, fun _ h => h.elim⟩
  have hhdr : ∀ r, ar c.m (Function.update σf.mem 14 (D.length : ℤ)) r = ar c.m σf.mem r :=
    fun r => funext fun i => by
      simp only [ar]; rw [Function.update_of_ne (by have := @cell_ge c.m r i; omega)]
  have hkeep : ∀ r, r < 64 → r ∉ [36, 37, 38, 39, 40] →
      ar c.m (Function.update σf.mem 14 (D.length : ℤ)) r = ar c.m μ r := fun r hr hr' =>
    funext fun i => same_ar hsF (by simp) (by simp) hr hr' i id
  refine ⟨Std_hdr hfs (by decide) (by positivity) hDB, by simp, by simp; omega, ⟨⟨St2_of_same hfr hsF hst,
    hfam, fun a ha => by rw [hkeep rDEC (by decide) (by decide)]; exact hdec a ha⟩, by simp, ?_, ?_, ?_⟩,
    hsF⟩
  · intro v
    rw [hhdr, hfpar, List.take_length, hkeep rPAR (by decide) (by decide)]
  · rw [hhdr]; exact hfbnd
  · intro k hk
    rw [hhdr, hhdr, hhdr, hhdr]
    exact hfout k hk hk
end ForgetAlt.FA.PARSE
theorem ForgetAlt.FA.PARSE.ok : ForgetAlt.FA.S_PARSE ForgetAlt.FA.PARSE.bodies := by
  refine ⟨?_, 4000, ForgetAlt.FA.PARSE.mainB, by simp [ForgetAlt.FA.PARSE.bodies], ?_⟩
  · intro p hp
    simp only [ForgetAlt.FA.PARSE.bodies, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp
  · intro c P x hx hm _ hP D
    exact ForgetAlt.FA.PARSE.main_spec c P x hm hP D
end
section

end


