-- Prove2me | Definitions.hex_b5.hex_bc.Def_CommutativeRankNC_Approximation_L3_OutB
-- name    : CommutativeRankNC_Approximation_L3_OutB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:59.520048+00:00
-- url     : https://prove2.me/theorems/b5bc1502-7951-5df7-b2e2-d25d92141fdf
-- title:
--   Output encoding component (part 2): values
-- statement:
--   Correctness of the output encoding component: on an input whose carry-save entries represent integers $z_{uv}$ with $2|z_{uv}|<2^W$, the output array equals the encoding of the $n\times n$ matrix $(z_{uv})$ (unary dimension, then signed binary numerators and denominator $1$ for every entry in row-major order) followed by zero padding.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_a5.hex_a7.Def_CommutativeRankNC_Approximation_L3_OutA
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
abbrev ell (yb : ℕ → ℕ → ℕ → ℕ → Bool) (W u v : ℕ) : ℕ := (mv yb W u v).size
def realB (n u v : ℕ) : Bool := decide (u < n) && decide (v < n)
def sgB (yb : ℕ → ℕ → ℕ → ℕ → Bool) (W u v : ℕ) : Bool := (rv yb W u v).testBit (W - 1)
theorem ell_le (yb : ℕ → ℕ → ℕ → ℕ → Bool) (W u v : ℕ) : ell yb W u v ≤ W :=
  size_le_of_lt _ _ (mv_lt yb W u v)
section
variable {P : Prog} {x : List Bool} {self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H n : ℕ}
  {yb : ℕ → ℕ → ℕ → ℕ → Bool}
theorem Hyp.rBIN_V (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (σ : List ℕ)
    (u w r g i : E) :
    refV P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rBIN u w r g i) =
      val P x self (padN 8 [0, u.eval x.length σ, w.eval x.length σ, r.eval x.length σ,
        g.eval x.length σ, i.eval x.length σ]) :=
  h.xV c' 0 σ [u, w, r, g, i] rfl
theorem Hyp.rTH_V (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (σ : List ℕ)
    (u w i : E) :
    refV P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rTH LE u w i) =
      val P x self (padN 8 [1, u.eval x.length σ, w.eval x.length σ, L, i.eval x.length σ]) := by
  rw [rTH, h.xV c' 1 σ [u, w, LE, i] rfl]; simp [h.fL]
theorem Hyp.rNS_V (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (σ : List ℕ) (j : E) :
    refV P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rNS HE j) =
      val P x self (padN 8 [2, H, j.eval x.length σ]) := by
  rw [rNS, h.xV c' 2 σ [HE, j] rfl]; simp [h.fH]
theorem Hyp.rMS_V (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (σ : List ℕ)
    (u w g i : E) :
    refV P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rMS u w g i) =
      val P x self (padN 8 [3, u.eval x.length σ, w.eval x.length σ, g.eval x.length σ,
        i.eval x.length σ]) :=
  h.xV c' 3 σ [u, w, g, i] rfl
theorem Hyp.rST_V (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (σ : List ℕ)
    (u w p b : E) :
    refV P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rST HE u w p b) =
      val P x self (padN 8 [4, u.eval x.length σ, w.eval x.length σ, H, 1, 0,
        8 + p.eval x.length σ, b.eval x.length σ]) := by
  rw [rST, h.xV c' 4 σ _ rfl]; simp [h.fH, E.eval]
theorem Hyp.rSB_V (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (σ : List ℕ)
    (u w i : E) :
    refV P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rSB LE u w i) =
      val P x self (padN 8 [5, u.eval x.length σ, w.eval x.length σ, L + 1, 3,
        i.eval x.length σ]) := by
  rw [rSB, h.xV c' 5 σ _ rfl]; simp [h.fL, E.eval]
theorem Hyp.rONE_V (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (σ : List ℕ)
    (u w j : E) :
    refV P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (rONE LE u w j) =
      val P x self (padN 8 [6, u.eval x.length σ, w.eval x.length σ, j.eval x.length σ, L, 0]) := by
  rw [rONE, h.xV c' 6 σ _ rfl]; simp [h.fL, E.eval]
theorem Hyp.inr4 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v l s k g b : ℕ)
    (hu : u < x.length) (hv : v < x.length) (hl : l < H + 1) (hs : s < 2) (hk : k < 2 ^ H)
    (hg : g < 10) (hb : b < W) :
    List.Forall₂ (· < ·) (padN 8 [4, u, v, l, s, k, g, b]) ((declAt P self).dimsN x.length) :=
  (h.env4 u v hu hv).inr [l, s, k, g, b] (by simp [csSumDims, E.eval, h.fH, h.fW]; omega)
theorem Hyp.inr5 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v r g i : ℕ) (hu : u < x.length)
    (hv : v < x.length) (hr : r < 2 * L + 3) (hg : g < 5) (hi : i < W) :
    List.Forall₂ (· < ·) (padN 8 [5, u, v, r, g, i]) ((declAt P self).dimsN x.length) :=
  (h.env5 u v hu hv).inr [r, g, i] (by simp [csBinDims, E.eval, h.fL, h.fW]; omega)
theorem Hyp.inr6 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v j l k : ℕ) (hu : u < x.length)
    (hv : v < x.length) (hj : j < LoutN x.length W) (hl : l < L + 1) (hk : k < 2 ^ L) :
    List.Forall₂ (· < ·) (padN 8 [6, u, v, j, l, k]) ((declAt P self).dimsN x.length) :=
  (h.env6 u v j hu hv hj).inr [l, k] (by simp [redDims, E.eval, h.fL]; omega)
theorem Hyp.rBIN_Ok (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (l' : List ℕ)
    (u w r g i : E) (hlt : 0 < c')
    (hu : u.eval x.length (padN 8 (c' :: l')) < x.length)
    (hv : w.eval x.length (padN 8 (c' :: l')) < x.length)
    (hr : r.eval x.length (padN 8 (c' :: l')) < 2 * L + 3)
    (hg : g.eval x.length (padN 8 (c' :: l')) < 5)
    (hi : i.eval x.length (padN 8 (c' :: l')) < W) :
    ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rBIN u w r g i) :=
  h.xOk c' 0 _ [u, w, r, g, i] rfl (h.inr0 _ _ _ _ _ hu hv hr hg hi) l' rfl hlt
theorem Hyp.rTH_Ok (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (l' : List ℕ)
    (u w i : E) (hlt : 1 < c')
    (hu : u.eval x.length (padN 8 (c' :: l')) < x.length)
    (hv : w.eval x.length (padN 8 (c' :: l')) < x.length)
    (hi : i.eval x.length (padN 8 (c' :: l')) < W) :
    ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rTH LE u w i) := by
  refine h.xOk c' 1 _ [u, w, LE, i] rfl ?_ l' rfl hlt
  have := h.inr1 _ _ L _ hu hv (by omega) hi
  simpa [h.fL] using this
theorem Hyp.rNS_Ok (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (l' : List ℕ)
    (j : E) (hlt : 2 < c') (hj : j.eval x.length (padN 8 (c' :: l')) < x.length + 1) :
    ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rNS HE j) := by
  refine h.xOk c' 2 _ [HE, j] rfl ?_ l' rfl hlt
  have := h.inr2 H _ (by omega) hj
  simpa [h.fH] using this
theorem Hyp.rMS_Ok (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (l' : List ℕ)
    (u w g i : E) (hlt : 3 < c')
    (hu : u.eval x.length (padN 8 (c' :: l')) < x.length)
    (hv : w.eval x.length (padN 8 (c' :: l')) < x.length)
    (hg : g.eval x.length (padN 8 (c' :: l')) < 6)
    (hi : i.eval x.length (padN 8 (c' :: l')) < 2 * W + 7) :
    ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rMS u w g i) :=
  h.xOk c' 3 _ [u, w, g, i] rfl (h.inr3 _ _ _ _ hu hv hg hi) l' rfl hlt
theorem Hyp.rST_Ok (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (l' : List ℕ)
    (u w p b : E) (hlt : 4 < c')
    (hu : u.eval x.length (padN 8 (c' :: l')) < x.length)
    (hv : w.eval x.length (padN 8 (c' :: l')) < x.length)
    (hp : p.eval x.length (padN 8 (c' :: l')) < 2)
    (hb : b.eval x.length (padN 8 (c' :: l')) < W) :
    ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rST HE u w p b) := by
  refine h.xOk c' 4 _ _ rfl ?_ l' rfl hlt
  have := h.inr4 _ _ H 1 0 (8 + p.eval x.length (padN 8 (c' :: l'))) _ hu hv (by omega)
    (by omega) (by positivity) (by omega) hb
  simpa [h.fH, E.eval] using this
theorem Hyp.rSB_Ok (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (l' : List ℕ)
    (u w i : E) (hlt : 5 < c')
    (hu : u.eval x.length (padN 8 (c' :: l')) < x.length)
    (hv : w.eval x.length (padN 8 (c' :: l')) < x.length)
    (hi : i.eval x.length (padN 8 (c' :: l')) < W) :
    ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rSB LE u w i) := by
  refine h.xOk c' 5 _ _ rfl ?_ l' rfl hlt
  have := h.inr5 _ _ (L + 1) 3 _ hu hv (by omega) (by omega) hi
  simpa [h.fL, E.eval] using this
theorem Hyp.rONE_Ok (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' : ℕ) (l' : List ℕ)
    (u w j : E) (hlt : 6 < c')
    (hu : u.eval x.length (padN 8 (c' :: l')) < x.length)
    (hv : w.eval x.length (padN 8 (c' :: l')) < x.length)
    (hj : j.eval x.length (padN 8 (c' :: l')) < LoutN x.length W) :
    ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 (padN 8 (c' :: l'))
      (rONE LE u w j) := by
  refine h.xOk c' 6 _ _ rfl ?_ l' rfl hlt
  have := h.inr6 _ _ _ L 0 hu hv hj (by omega) (by positivity)
  simpa [h.fL, E.eval] using this
theorem Hyp.mselfV (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v g i : ℕ)
    (hu : u < x.length) (hv : v < x.length) (gg : ℕ) (ii : E) :
    refV P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [3]) 8 (padN 8 [3, u, v, g, i])
      (.loc 3 [] [.c gg, ii]) =
      val P x self (padN 8 [3, u, v, gg, ii.eval x.length (padN 8 [3, u, v, g, i])]) :=
  (h.env3 u v hu hv).oe_refv [g, i] [.c gg, ii]
theorem Hyp.mselfOk (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v g i : ℕ)
    (hu : u < x.length) (hv : v < x.length) (gg : ℕ) (ii : E) (hgg : gg < g) (hg : g < 6)
    (hii : ii.eval x.length (padN 8 [3, u, v, g, i]) < 2 * W + 7) :
    ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [3]) 8 (padN 8 [3, u, v, g, i])
      (.loc 3 [] [.c gg, ii]) :=
  (h.env3 u v hu hv).oe_rok [g, i] [.c gg, ii]
    (by simp [miscDims, OE, E.eval, h.fW]; omega) rfl
    (by simp only [List.map, E.eval, lexLt]; exact Or.inl hgg)
theorem Hyp.hdq3 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (g i : ℕ) (hg : g < 6)
    (hi : i < 2 * W + 7) :
    List.Forall₂ (· < ·) [g, i] ((miscDims WE).map (E.eval x.length [])) := by
  simp [miscDims, OE, E.eval, h.fW]; omega
theorem Hyp.v30 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    ∀ i < 2 * W + 7, val P x self (padN 8 [3, u, v, 0, i]) = realB n u v := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [0, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [0, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [0, i])).getD 3 0 = 0 := rfl
  rw [show padN 8 [3, u, v, 0, i] = padN 8 ([3, u, v] ++ [0, i]) from rfl,
    env.hval x rfl [0, i] (h.hdq3 0 i (by norm_num) hi) ?ok]
  · simp only [miscBody, bv, h.rNS_V, E.eval, g1, g2, g3, Nat.reduceLT, ↓reduceIte]
    rw [h.val2 _ (by omega), h.val2 _ (by omega)]
    simp [realB]
  · simp only [miscBody, BOk, E.eval, g3, Nat.reduceLT, ↓reduceIte]
    exact ⟨h.rNS_Ok 3 _ _ (by norm_num) (by show u + 1 < x.length + 1; omega),
      h.rNS_Ok 3 _ _ (by norm_num) (by show v + 1 < x.length + 1; omega)⟩
theorem Hyp.v31 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    ∀ i < 2 * W + 7, val P x self (padN 8 [3, u, v, 1, i]) = !decide (i < ell yb W u v) := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [1, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [1, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [1, i])).getD 3 0 = 1 := rfl
  have g4 : (padN 8 ([3, u, v] ++ [1, i])).getD 4 0 = i := rfl
  have hl := ell_le yb W u v
  have hel : ell yb W u v = (mv yb W u v).size := rfl
  rw [show padN 8 [3, u, v, 1, i] = padN 8 ([3, u, v] ++ [1, i]) from rfl,
    env.hval x rfl [1, i] (h.hdq3 1 i (by norm_num) hi) ?ok]
  · simp only [miscBody, bv, h.rTH_V, E.eval, g1, g2, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases hiW : i < W
    · rw [if_pos hiW, h.val1 u v hu hv i hiW]
    · rw [if_neg hiW, Bool.eq_iff_iff]; simp <;> omega
  · simp only [miscBody, BOk, E.eval, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases hiW : i < W
    · rw [if_pos hiW]; exact h.rTH_Ok 3 _ _ _ _ (by norm_num) hu hv hiW
    · rw [if_neg hiW]; trivial
theorem Hyp.v32 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    ∀ i < 2 * W + 7, val P x self (padN 8 [3, u, v, 2, i]) = decide (i = ell yb W u v + 1) := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [2, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [2, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [2, i])).getD 3 0 = 2 := rfl
  have g4 : (padN 8 ([3, u, v] ++ [2, i])).getD 4 0 = i := rfl
  have hl := ell_le yb W u v
  have hel : ell yb W u v = (mv yb W u v).size := rfl
  rw [show padN 8 [3, u, v, 2, i] = padN 8 ([3, u, v] ++ [2, i]) from rfl,
    env.hval x rfl [2, i] (h.hdq3 2 i (by norm_num) hi) ?ok]
  · simp only [miscBody, bv, cpy, h.rTH_V, E.eval, g1, g2, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    rw [show padN 8 ([3, u, v] ++ [2, i]) = padN 8 [3, u, v, 2, i] from rfl]
    simp only [h.mselfV u v 2 i hu hv, E.eval, show (padN 8 [3, u, v, 2, i]).getD 4 0 = i from rfl]
    by_cases i0 : i < 1
    · rw [if_pos i0, Bool.eq_iff_iff]; simp <;> omega
    · rw [if_neg i0]
      by_cases i1 : i < 2
      · rw [if_pos i1, h.v31 u v hu hv 0 (by omega)]
        obtain rfl : i = 1 := by omega
        rw [Bool.eq_iff_iff]; simp <;> omega
      · rw [if_neg i1]
        by_cases i2 : i - 2 < W
        · rw [if_pos i2, h.v31 u v hu hv (i - 1) (by omega), h.val1 u v hu hv (i - 2) i2]
          rw [Bool.eq_iff_iff]; simp <;> omega
        · rw [if_neg i2, Bool.eq_iff_iff]; simp <;> omega
  · simp only [miscBody, BOk, cpy, E.eval, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases i0 : i < 1
    · rw [if_pos i0]; trivial
    · rw [if_neg i0]
      by_cases i1 : i < 2
      · rw [if_pos i1]
        exact ⟨h.mselfOk u v 2 i hu hv 1 (.c 0) (by norm_num) (by norm_num) (by simp [E.eval] <;> omega),
          h.mselfOk u v 2 i hu hv 1 (.c 0) (by norm_num) (by norm_num) (by simp [E.eval] <;> omega)⟩
      · rw [if_neg i1]
        by_cases i2 : i - 2 < W
        · rw [if_pos i2]
          refine ⟨h.mselfOk u v 2 i hu hv 1 _ (by norm_num) (by norm_num) ?_,
            h.rTH_Ok 3 _ _ _ _ (by norm_num) hu hv ?_⟩
          · show i - 1 < 2 * W + 7; omega
          · show i - 2 < W; exact i2
        · rw [if_neg i2]; trivial
theorem Hyp.v33 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    ∀ o < 2 * W + 7, val P x self (padN 8 [3, u, v, 3, o]) =
      ebSem (sgB yb W u v) (mv yb W u v) o := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [3, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [3, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [3, i])).getD 3 0 = 3 := rfl
  have g4 : (padN 8 ([3, u, v] ++ [3, i])).getD 4 0 = i := rfl
  have hl := ell_le yb W u v
  have hel : ell yb W u v = (mv yb W u v).size := rfl
  have hW3 := h.fW3
  rw [show padN 8 [3, u, v, 3, i] = padN 8 ([3, u, v] ++ [3, i]) from rfl,
    env.hval x rfl [3, i] (h.hdq3 3 i (by norm_num) hi) ?ok]
  · simp only [miscBody, bv, cpy, h.rTH_V, h.rBIN_V, E.eval, g1, g2, g3, g4, h.fW, h.fL,
      Nat.reduceLT, ↓reduceIte, Bool.or_self]
    rw [show padN 8 ([3, u, v] ++ [3, i]) = padN 8 [3, u, v, 3, i] from rfl]
    simp only [h.mselfV u v 3 i hu hv, E.eval, show (padN 8 [3, u, v, 3, i]).getD 4 0 = i from rfl]
    by_cases i0 : i < 1
    · rw [if_pos i0, (h.val0 u v hu hv).1 (W - 1) (by omega)]
      obtain rfl : i = 0 := by omega
      simp [ebSem, sgB]
    · rw [if_neg i0]
      have hq : (i - 1) / 2 < 2 * W + 7 := by omega
      rw [h.v32 u v hu hv _ hq]
      by_cases i2 : (i - 1) / 2 < W
      · rw [if_pos i2]
        by_cases i3 : i % 2 < 1
        · rw [if_pos i3, (h.val0 u v hu hv).2 _ i2]
          simp only [ebSem]; rw [if_neg (by omega), if_neg (by omega)]
        · rw [if_neg i3, h.val1 u v hu hv _ i2]
          simp only [ebSem]; rw [if_neg (by omega), if_pos (by omega)]
      · rw [if_neg i2]
        simp only [ebSem]; rw [if_neg (by omega)]
        split_ifs with i3
        · rw [Bool.eq_iff_iff]; simp <;> omega
        · have : (mv yb W u v).testBit ((i - 1) / 2) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (mv_lt yb W u v)
              (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [this, ell]
  · simp only [miscBody, BOk, cpy, E.eval, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases i0 : i < 1
    · rw [if_pos i0]
      have hok := h.rBIN_Ok 3 [u, v, 3, i] (.v 1) (.v 2) (.add LE (.c 1)) (.c 3) (.sub WE (.c 1))
        (by norm_num) hu hv (by simp [E.eval, h.fL]; omega) (by simp [E.eval]) (by simp [E.eval, h.fW]; omega)
      exact ⟨hok, hok⟩
    · rw [if_neg i0]
      have hq : (i - 1) / 2 < 2 * W + 7 := by omega
      have hme := h.mselfOk u v 3 i hu hv 2 (.div (.sub (.v 4) (.c 1)) (.c 2)) (by norm_num)
        (by norm_num) (by show (i - 1) / 2 < 2 * W + 7; exact hq)
      by_cases i2 : (i - 1) / 2 < W
      · rw [if_pos i2]
        by_cases i3 : i % 2 < 1
        · rw [if_pos i3]
          exact ⟨h.rBIN_Ok 3 [u, v, 3, i] _ _ _ _ _ (by norm_num) hu hv
            (by simp [E.eval, h.fL]) (by simp [E.eval]) i2, hme⟩
        · rw [if_neg i3]
          exact ⟨h.rTH_Ok 3 [u, v, 3, i] _ _ _ (by norm_num) hu hv i2, hme⟩
      · rw [if_neg i2]; exact ⟨hme, hme⟩
theorem Hyp.v34 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    ∀ o < 2 * W + 7, val P x self (padN 8 [3, u, v, 4, o]) =
      (realB n u v && ebSem (sgB yb W u v) (mv yb W u v) o) := by
  intro i hi
  have env := h.env3 u v hu hv
  have g3 : (padN 8 ([3, u, v] ++ [4, i])).getD 3 0 = 4 := rfl
  rw [show padN 8 [3, u, v, 4, i] = padN 8 ([3, u, v] ++ [4, i]) from rfl,
    env.hval x rfl [4, i] (h.hdq3 4 i (by norm_num) hi) ?ok]
  · simp only [miscBody, bv, E.eval, g3, Nat.reduceLT, ↓reduceIte]
    rw [show padN 8 ([3, u, v] ++ [4, i]) = padN 8 [3, u, v, 4, i] from rfl]
    simp only [h.mselfV u v 4 i hu hv, E.eval, show (padN 8 [3, u, v, 4, i]).getD 4 0 = i from rfl]
    rw [h.v30 u v hu hv 0 (by omega), h.v33 u v hu hv i hi]
  · simp only [miscBody, BOk, E.eval, g3, Nat.reduceLT, ↓reduceIte]
    exact ⟨h.mselfOk u v 4 i hu hv 0 (.c 0) (by norm_num) (by norm_num) (by simp [E.eval] <;> omega),
      h.mselfOk u v 4 i hu hv 3 (.v 4) (by norm_num) (by norm_num) hi⟩
theorem Hyp.v35 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    ∀ i < 2 * W + 7, val P x self (padN 8 [3, u, v, 5, i]) =
      (realB n u v && decide (i < ell yb W u v)) := by
  intro i hi
  have env := h.env3 u v hu hv
  have g1 : (padN 8 ([3, u, v] ++ [5, i])).getD 1 0 = u := rfl
  have g2 : (padN 8 ([3, u, v] ++ [5, i])).getD 2 0 = v := rfl
  have g3 : (padN 8 ([3, u, v] ++ [5, i])).getD 3 0 = 5 := rfl
  have g4 : (padN 8 ([3, u, v] ++ [5, i])).getD 4 0 = i := rfl
  have hl := ell_le yb W u v
  have hel : ell yb W u v = (mv yb W u v).size := rfl
  rw [show padN 8 [3, u, v, 5, i] = padN 8 ([3, u, v] ++ [5, i]) from rfl,
    env.hval x rfl [5, i] (h.hdq3 5 i (by norm_num) hi) ?ok]
  · simp only [miscBody, bv, h.rTH_V, E.eval, g1, g2, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    rw [show padN 8 ([3, u, v] ++ [5, i]) = padN 8 [3, u, v, 5, i] from rfl]
    simp only [h.mselfV u v 5 i hu hv, E.eval]
    by_cases hiW : i < W
    · rw [if_pos hiW, h.v30 u v hu hv 0 (by omega), h.val1 u v hu hv i hiW]
    · rw [if_neg hiW, Bool.eq_iff_iff]; simp <;> omega
  · simp only [miscBody, BOk, E.eval, g3, g4, h.fW, Nat.reduceLT, ↓reduceIte]
    by_cases hiW : i < W
    · rw [if_pos hiW]
      exact ⟨h.mselfOk u v 5 i hu hv 0 (.c 0) (by norm_num) (by norm_num) (by simp [E.eval] <;> omega),
        h.rTH_Ok 3 _ _ _ _ (by norm_num) hu hv hiW⟩
    · rw [if_neg hiW]; trivial
end
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
theorem bvN_testBit_and (m : ℕ) (c : Bool) (W : ℕ) :
    bvN (fun b => m.testBit b && c) W = if c then m % 2 ^ W else 0 := by
  cases c
  · simp [bvN]
  · simp only [Bool.and_true, if_true]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bvN_testBit, Nat.testBit_mod_two_pow]
theorem bvN_false (W : ℕ) : bvN (fun _ => false) W = 0 := by simp [bvN]
theorem sum_range_mul_eqN (f : ℕ → ℕ) (b : ℕ) : ∀ a,
    ∑ k ∈ Finset.range (a * b), f k = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i * b + j)
  | 0 => by simp
  | a + 1 => by
    rw [show (a + 1) * b = a * b + b by ring, Finset.sum_range_add, sum_range_mul_eqN f b a,
      Finset.sum_range_succ]
theorem sum_lt_two (W e : ℕ) :
    ∑ i ∈ Finset.range W, (if decide (i < e) = true then 2 else 0) = 2 * min W e := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : W < e
    · simp [h]; omega
    · simp [h]; omega
def stBit (yb : ℕ → ℕ → ℕ → ℕ → Bool) (n N W u v k p b : ℕ) : Bool :=
  if p = 0 then
    if k < N * N * (W + 1) then
      if k % (W + 1) < W then
        ((2 : ℕ).testBit b && (decide (k / (W + 1) < u * N + v) &&
          (realB n (k / (W + 1) / N) (k / (W + 1) % N) &&
            decide (k % (W + 1) < ell yb W (k / (W + 1) / N) (k / (W + 1) % N)))))
      else
        ((7 : ℕ).testBit b && (decide (k / (W + 1) < u * N + v) &&
          realB n (k / (W + 1) / N) (k / (W + 1) % N)))
    else if k - N * N * (W + 1) < N + 1 then
      ((k - N * N * (W + 1) + 1).testBit b && decide (k - N * N * (W + 1) = n))
    else false
  else false
def stZ (yb : ℕ → ℕ → ℕ → ℕ → Bool) (n N W u v k : ℕ) : ℕ :=
  if k < N * N * (W + 1) then
    if k % (W + 1) < W then
      (if decide (k / (W + 1) < u * N + v) && (realB n (k / (W + 1) / N) (k / (W + 1) % N) &&
          decide (k % (W + 1) < ell yb W (k / (W + 1) / N) (k / (W + 1) % N))) then 2 else 0)
    else
      (if decide (k / (W + 1) < u * N + v) && realB n (k / (W + 1) / N) (k / (W + 1) % N)
        then 7 else 0)
  else if k - N * N * (W + 1) < N + 1 then
    (if k - N * N * (W + 1) = n then k - N * N * (W + 1) + 1 else 0)
  else 0
def startN (yb : ℕ → ℕ → ℕ → ℕ → Bool) (n N W u v : ℕ) : ℕ :=
  n + 1 + ∑ u' ∈ Finset.range N, ∑ v' ∈ Finset.range N,
    (if realB n u' v' = true ∧ u' * N + v' < u * N + v then 2 * ell yb W u' v' + 7 else 0)
theorem csv_stBit (yb : ℕ → ℕ → ℕ → ℕ → Bool) (n N W u v k : ℕ) (hW : 3 ≤ W)
    (hNW : N + 1 < 2 ^ W) :
    csv (stBit yb n N W u v k) W = stZ yb n N W u v k := by
  have h1 : ∀ b, stBit yb n N W u v k 1 b = false := by intro b; simp [stBit]
  have h4 : (4 : ℕ) ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  have h8 : (8 : ℕ) ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  unfold csv
  rw [show stBit yb n N W u v k 1 = fun _ => false from funext h1, bvN_false, add_zero]
  by_cases ha : k < N * N * (W + 1)
  · by_cases hb : k % (W + 1) < W
    · have e : stBit yb n N W u v k 0 = fun b => ((2 : ℕ).testBit b &&
          (decide (k / (W + 1) < u * N + v) && (realB n (k / (W + 1) / N) (k / (W + 1) % N) &&
            decide (k % (W + 1) < ell yb W (k / (W + 1) / N) (k / (W + 1) % N))))) := by
        funext b; simp only [stBit, ↓reduceIte, if_pos ha, if_pos hb]
      rw [e, bvN_testBit_and, Nat.mod_eq_of_lt (show 2 < 2 ^ W by omega)]
      simp only [stZ, if_pos ha, if_pos hb]
    · have e : stBit yb n N W u v k 0 = fun b => ((7 : ℕ).testBit b &&
          (decide (k / (W + 1) < u * N + v) && realB n (k / (W + 1) / N) (k / (W + 1) % N))) := by
        funext b; simp only [stBit, ↓reduceIte, if_pos ha, if_neg hb]
      rw [e, bvN_testBit_and, Nat.mod_eq_of_lt (show 7 < 2 ^ W by omega)]
      simp only [stZ, if_pos ha, if_neg hb]
  · by_cases hc : k - N * N * (W + 1) < N + 1
    · have e : stBit yb n N W u v k 0 = fun b => ((k - N * N * (W + 1) + 1).testBit b &&
          decide (k - N * N * (W + 1) = n)) := by
        funext b; simp only [stBit, ↓reduceIte, if_neg ha, if_pos hc]
      rw [e, bvN_testBit_and, Nat.mod_eq_of_lt (show k - N * N * (W + 1) + 1 < 2 ^ W by omega)]
      simp only [stZ, if_neg ha, if_pos hc]
      by_cases hd : k - N * N * (W + 1) = n <;> simp [hd]
    · have e : stBit yb n N W u v k 0 = fun _ => false := by
        funext b; simp only [stBit, ↓reduceIte, if_neg ha, if_neg hc]
      rw [e, bvN_false]
      simp only [stZ, if_neg ha, if_neg hc]
theorem sum_stZ (yb : ℕ → ℕ → ℕ → ℕ → Bool) (n N W u v H : ℕ) (hn : n ≤ N)
    (hH : N * N * (W + 1) + (N + 1) ≤ 2 ^ H) :
    ∑ k ∈ Finset.range (2 ^ H), stZ yb n N W u v k = startN yb n N W u v := by
  obtain ⟨r, hr⟩ : ∃ r, 2 ^ H = N * N * (W + 1) + (N + 1) + r := ⟨_, (Nat.add_sub_of_le hH).symm⟩
  rw [hr, Finset.sum_range_add, Finset.sum_range_add]
  have hz : ∑ x ∈ Finset.range r, stZ yb n N W u v (N * N * (W + 1) + (N + 1) + x) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp only [stZ]; rw [if_neg (by omega), if_neg (by omega)]
  have h3 : ∑ x ∈ Finset.range (N + 1), stZ yb n N W u v (N * N * (W + 1) + x) = n + 1 := by
    rw [Finset.sum_eq_single n]
    · simp only [stZ]; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; omega
    · intro j hj hjn
      simp only [stZ]; rw [if_neg (by omega)]
      split_ifs <;> omega
    · intro hn'; simp at hn'; omega
  have h2 : ∑ k ∈ Finset.range (N * N * (W + 1)), stZ yb n N W u v k =
      ∑ u' ∈ Finset.range N, ∑ v' ∈ Finset.range N,
        (if realB n u' v' = true ∧ u' * N + v' < u * N + v then 2 * ell yb W u' v' + 7 else 0) := by
    rw [sum_range_mul_eqN _ (W + 1) (N * N), sum_range_mul_eqN _ N N]
    apply Finset.sum_congr rfl; intro u' hu'
    apply Finset.sum_congr rfl; intro v' hv'
    simp only [Finset.mem_range] at hu' hv'
    have hl : ell yb W u' v' ≤ W := ell_le yb W u' v'
    have he : u' * N + v' < N * N := by nlinarith
    have hdiv : ∀ i, i < W + 1 → ((u' * N + v') * (W + 1) + i) / (W + 1) = u' * N + v' := by
      intro i hi
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi]; simp
    have hmod : ∀ i, i < W + 1 → ((u' * N + v') * (W + 1) + i) % (W + 1) = i := by
      intro i hi
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have hu2 : (u' * N + v') / N = u' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hv']; simp
    have hv2 : (u' * N + v') % N = v' := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv']
    rw [Finset.sum_range_succ]
    have hk : ∀ i, i < W + 1 → (u' * N + v') * (W + 1) + i < N * N * (W + 1) := by
      intro i hi; nlinarith
    rw [Finset.sum_congr rfl (fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [stZ]
      rw [if_pos (hk i (by omega)), hmod i (by omega), if_pos hi, hdiv i (by omega), hu2, hv2])]
    simp only [stZ]
    rw [if_pos (hk W (by omega)), hmod W (by omega), if_neg (lt_irrefl W), hdiv W (by omega), hu2, hv2]
    by_cases hc : realB n u' v' = true ∧ u' * N + v' < u * N + v
    · rw [if_pos hc]
      have hc2 : (decide (u' * N + v' < u * N + v) && realB n u' v') = true := by simp [hc.1, hc.2]
      rw [if_pos hc2]
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [show (decide (u' * N + v' < u * N + v) && (realB n u' v' &&
            decide (i < ell yb W u' v'))) = decide (i < ell yb W u' v') by simp [hc.1, hc.2]])]
      rw [sum_lt_two]; have := min_eq_right hl; omega
    · rw [if_neg hc]
      have hc2 : (decide (u' * N + v' < u * N + v) && realB n u' v') = false := by
        by_cases h1 : realB n u' v' = true <;> simp_all
      rw [if_neg (by simp [hc2])]
      rw [Finset.sum_eq_zero]
      intro i _
      rw [if_neg]; intro hh; simp only [Bool.and_eq_true] at hh
      exact hc ⟨hh.2.1, by simpa using hh.1⟩
  rw [h2, h3, hz, startN]; ring
theorem testBit_two' (b : ℕ) : (2 : ℕ).testBit b = decide (b = 1) := by
  rcases b with _ | _ | b
  · rfl
  · rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (show 2 ≤ b + 1 + 1 by omega)))]
    simp
theorem testBit_seven (b : ℕ) : (7 : ℕ).testBit b = decide (b < 3) := by
  rcases b with _ | _ | _ | b
  · rfl
  · rfl
  · rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (show 3 ≤ b + 1 + 1 + 1 by omega)))]
    simp
theorem tb_iff (m b H : ℕ) (hm : m < 2 ^ H) :
    (0 < m / 2 ^ (if b < H then b else H) % 2) ↔ m.testBit b = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  split_ifs with hb
  · omega
  · rw [Nat.div_eq_of_lt hm,
      Nat.div_eq_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp
section
variable {P : Prog} {x : List Bool} {self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H n : ℕ}
  {yb : ℕ → ℕ → ℕ → ℕ → Bool}
theorem Hyp.stS (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) (s k p b : ℕ) (hs : s < 2) (hk : k < 2 ^ H) (hp : p < 2) (hb : b < W) :
    BOk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [4]) 8 (lv0 8 [4, u, v] s k p b)
      (startS WE HE nOne (.v (3 + 2)) (.c p) (.v (3 + 4))) ∧
    bv P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [4]) 8 (lv0 8 [4, u, v] s k p b)
      (startS WE HE nOne (.v (3 + 2)) (.c p) (.v (3 + 4))) = stBit yb n x.length W u v k p b := by
  have g1 : (lv0 8 [4, u, v] s k p b).getD 1 0 = u := rfl
  have g2 : (lv0 8 [4, u, v] s k p b).getD 2 0 = v := rfl
  have g5 : (lv0 8 [4, u, v] s k p b).getD (3 + 2) 0 = k := rfl
  have g7 : (lv0 8 [4, u, v] s k p b).getD (3 + 4) 0 = b := rfl
  have hHN := h.fHN
  have hW3 := h.fW3
  have hσ : lv0 8 [4, u, v] s k p b = padN 8 (4 :: [u, v, 0, s, k, 8 + p, b]) := rfl
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  swap
  · simp only [startS, bv, BOk, E.eval, Nat.reduceLT, ↓reduceIte, stBit]
    exact ⟨trivial, rfl⟩
  simp only [startS, bv, BOk, E.eval, g1, g2, g5, g7, h.fW, h.fH, Nat.reduceLT, ↓reduceIte, stBit]
  by_cases ha : k < x.length * x.length * (W + 1)
  · rw [if_pos ha, if_pos ha, if_pos ha]
    have hN0 : 0 < x.length := by
      rcases Nat.eq_zero_or_pos x.length with h0 | h0
      · rw [h0] at ha; simp at ha
      · exact h0
    have he : k / (W + 1) < x.length * x.length := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact ha
    have hu' : k / (W + 1) / x.length < x.length := by rw [Nat.div_lt_iff_lt_mul hN0]; exact he
    have hv' : k / (W + 1) % x.length < x.length := Nat.mod_lt _ hN0
    by_cases hb' : k % (W + 1) < W
    · rw [if_pos hb', if_pos hb', if_pos hb']
      have hGT := h.v35 _ _ hu' hv' (k % (W + 1)) (by omega)
      refine ⟨?_, ?_⟩
      · by_cases b1 : b < 1
        · rw [if_pos b1]; trivial
        · rw [if_neg b1]
          by_cases b2 : b < 2
          · rw [if_pos b2]
            by_cases hl : k / (W + 1) < u * x.length + v
            · rw [if_pos hl]
              have := h.rMS_Ok 4 [u, v, 0, s, k, 8 + 0, b] (.div (.div (.v (3 + 2)) (.add WE (.c 1))) .N)
                (.mod (.div (.v (3 + 2)) (.add WE (.c 1))) .N) (.c 5) (.mod (.v (3 + 2)) (.add WE (.c 1)))
                (by norm_num) (by simp only [E.eval, h.fW]; exact hu')
                (by simp only [E.eval, h.fW]; exact hv') (by simp [E.eval])
                (by simp only [E.eval, h.fW]; show k % (W + 1) < 2 * W + 7; omega)
              exact ⟨this, this⟩
            · rw [if_neg hl]; trivial
          · rw [if_neg b2]; trivial
      · rw [testBit_two']
        simp only [h.rMS_V, E.eval, g5, h.fW, cpy, bv, Bool.or_self]
        rw [show (lv0 8 [4, u, v] s k 0 b).getD (3 + 2) 0 = k from rfl] at *
        by_cases b1 : b < 1
        · rw [if_pos b1]; simp; omega
        · rw [if_neg b1]
          by_cases b2 : b < 2
          · rw [if_pos b2]
            obtain rfl : b = 1 := by omega
            by_cases hl : k / (W + 1) < u * x.length + v
            · rw [if_pos hl, g5, hGT]; simp [hl]
            · rw [if_neg hl]; simp [hl]
          · rw [if_neg b2]; simp; omega
    · rw [if_neg hb', if_neg hb', if_neg hb']
      have hRE := h.v30 _ _ hu' hv' 0 (by omega)
      refine ⟨?_, ?_⟩
      · by_cases b3 : b < 3
        · rw [if_pos b3]
          by_cases hl : k / (W + 1) < u * x.length + v
          · rw [if_pos hl]
            have := h.rMS_Ok 4 [u, v, 0, s, k, 8 + 0, b] (.div (.div (.v (3 + 2)) (.add WE (.c 1))) .N)
              (.mod (.div (.v (3 + 2)) (.add WE (.c 1))) .N) (.c 0) (.c 0)
              (by norm_num) (by simp only [E.eval, h.fW]; exact hu')
              (by simp only [E.eval, h.fW]; exact hv') (by simp [E.eval]) (by simp [E.eval])
            exact ⟨this, this⟩
          · rw [if_neg hl]; trivial
        · rw [if_neg b3]; trivial
      · rw [testBit_seven]
        simp only [h.rMS_V, E.eval, g5, h.fW, cpy, bv, Bool.or_self]
        by_cases b3 : b < 3
        · rw [if_pos b3]
          by_cases hl : k / (W + 1) < u * x.length + v
          · rw [if_pos hl, hRE]; simp [hl, b3]
          · rw [if_neg hl]; simp [hl]
        · rw [if_neg b3]; simp [b3]
  · rw [if_neg ha, if_neg ha, if_neg ha]
    by_cases hc : k - x.length * x.length * (W + 1) < x.length + 1
    · rw [if_pos hc, if_pos hc, if_pos hc]
      have hj1 : k - x.length * x.length * (W + 1) + 1 < 2 ^ H := by omega
      have hn1 := h.fnOne (pathCtx 0 (outRoot WE LE HE nOne Y) [4]) 8 (lv0 8 [4, u, v] s k 0 b)
        (.sub (.v (3 + 2)) (.mul (.mul .N .N) (.add WE (.c 1))))
        (by simp only [E.eval, g5, h.fW]; omega)
      simp only [E.eval, g5, h.fW] at hn1
      rw [pw2c_eval]
      simp only [E.eval, g7, h.fH]
      refine ⟨?_, ?_⟩
      · split_ifs <;> first | exact ⟨hn1.1, hn1.1⟩ | trivial
      · by_cases ht : 0 < (k - x.length * x.length * (W + 1) + 1) / 2 ^ (if b < H then b else H) % 2
        · rw [if_pos ht, cpy, bv, hn1.2, Bool.or_self, (tb_iff _ b H hj1).mp ht]; simp
        · rw [if_neg ht]
          have := mt (tb_iff _ b H hj1).mpr ht
          simp at this; simp [this]
    · rw [if_neg hc, if_neg hc, if_neg hc]
      exact ⟨trivial, rfl⟩
end
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
theorem startN_le (yb : ℕ → ℕ → ℕ → ℕ → Bool) (n N W u v : ℕ) :
    startN yb n N W u v ≤ n + 1 + N * N * (2 * W + 7) := by
  unfold startN
  have : ∑ u' ∈ Finset.range N, ∑ v' ∈ Finset.range N,
      (if realB n u' v' = true ∧ u' * N + v' < u * N + v then 2 * ell yb W u' v' + 7 else 0) ≤
      ∑ u' ∈ Finset.range N, ∑ v' ∈ Finset.range N, (2 * W + 7) := by
    apply Finset.sum_le_sum; intro u' _
    apply Finset.sum_le_sum; intro v' _
    have := ell_le yb W u' v'
    split_ifs <;> omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  rw [← mul_assoc] at this
  omega
section
variable {P : Prog} {x : List Bool} {self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H n : ℕ}
  {yb : ℕ → ℕ → ℕ → ℕ → Bool}
theorem Hyp.startN_lt (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) :
    startN yb n x.length W u v < 2 ^ W := by
  have := startN_le yb n x.length W u v
  have h1 := h.fLW; have h2 := h.fn
  unfold LoutN at h1; omega
theorem Hyp.lout_lt_H (h : Hyp P x self WE LE HE nOne Y W L H n yb) :
    LoutN x.length W < 2 ^ H := by
  have := h.fHN; unfold LoutN; omega
theorem Hyp.val4 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    csv (fun p b => val P x self (padN 8 [4, u, v, H, 1, 0, 8 + p, b])) W % 2 ^ W =
      startN yb n x.length W u v := by
  have hNW : x.length + 1 < 2 ^ W := by
    have := h.fLW; unfold LoutN at this; omega
  have hc := csSum_val P x self _ 8 3 [4, u, v] HE WE (startS WE HE nOne) H W h.fH h.fW
    (h.env4 u v hu hv) (stBit yb n x.length W u v) (fun k => (stZ yb n x.length W u v k : ℤ))
    (fun s k p b hs hk hp hb => h.stS u v hu hv s k p b hs hk hp hb)
    (fun k _ => by rw [csv_stBit _ _ _ _ _ _ _ h.fW3 hNW])
  have hH : x.length * x.length * (W + 1) + (x.length + 1) ≤ 2 ^ H := by
    have := h.fHN
    have : x.length * x.length * (W + 1) ≤ x.length * x.length * (2 * W + 7) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  rw [← Nat.cast_sum, sum_stZ _ _ _ _ _ _ _ h.fn hH] at hc
  simp only [csSumOut, List.cons_append, List.nil_append] at hc
  have hlt := h.startN_lt u v
  unfold Int.ModEq at hc
  have e : (((csv (fun p b => val P x self (padN 8 [4, u, v, H, 1, 0, 8 + p, b])) W) % 2 ^ W : ℕ)
      : ℤ) = ((startN yb n x.length W u v % 2 ^ W : ℕ) : ℤ) := by
    push_cast; exact hc
  rw [Nat.mod_eq_of_lt hlt] at e
  exact_mod_cast e
theorem Hyp.val5 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    ∀ i < W, val P x self (padN 8 [5, u, v, L + 1, 3, i]) =
      (startN yb n x.length W u v).testBit i := by
  have hb := csBin_val P x self _ 8 3 [5, u, v] LE WE _ L W h.fL h.fW h.fWL (h.env5 u v hu hv)
    (fun p b => val P x self (padN 8 [4, u, v, H, 1, 0, 8 + p, b]))
    (fun g i p hg hi hp => by
      refine ⟨h.rST_Ok 5 [u, v, 0, g, i] _ _ _ _ (by norm_num) hu hv hp hi, ?_⟩
      exact h.rST_V 5 _ _ _ _ _)
  rw [h.val4 u v hu hv] at hb
  intro i hi
  have := bvN_eq_testBit _ W _ hb.1 i hi
  simpa only [List.cons_append, List.nil_append] using this
theorem Hyp.val6 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v j : ℕ) (hu : u < x.length)
    (hv : v < x.length) (hj : j < LoutN x.length W) :
    val P x self (padN 8 [6, u, v, j, L, 0]) = decide (startN yb n x.length W u v = j) := by
  have env := h.env6 u v j hu hv hj
  have hjH : j < 2 ^ H := lt_trans hj h.lout_lt_H
  have hjW : j < 2 ^ W := lt_trans hj h.fLW
  have hsW := h.startN_lt u v
  have hr := redTree_val_proof P x self _ 8 4 [6, u, v, j] LE true (oneS WE LE HE) L h.fL env
    (fun k => if k < W then ((startN yb n x.length W u v).testBit k == j.testBit k) else true)
    (fun k hk => by
      have g1 : (padN 8 ([6, u, v, j] ++ [0, k])).getD 1 0 = u := rfl
      have g2 : (padN 8 ([6, u, v, j] ++ [0, k])).getD 2 0 = v := rfl
      have g3 : (padN 8 ([6, u, v, j] ++ [0, k])).getD 3 0 = j := rfl
      have g5 : (padN 8 ([6, u, v, j] ++ [0, k])).getD (4 + 1) 0 = k := rfl
      simp only [oneS, bv, BOk, E.eval, g3, g5, h.fW, h.fH, pw2c_eval, cpy, h.rSB_V, g1, g2]
      by_cases hkW : k < W
      · have hok : ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [6]) 8
            (padN 8 ([6, u, v, j] ++ [0, k])) (rSB LE (.v 1) (.v 2) (.v (4 + 1))) :=
          h.rSB_Ok 6 [u, v, j, 0, k] _ _ _ (by norm_num) hu hv hkW
        rw [if_pos hkW, if_pos hkW, if_pos hkW, h.val5 u v hu hv k hkW]
        by_cases ht : 0 < j / 2 ^ (if k < H then k else H) % 2
        · rw [if_pos ht, if_pos ht, (tb_iff j k H hjH).mp ht]
          refine ⟨⟨hok, hok⟩, ?_⟩
          cases (startN yb n x.length W u v).testBit k <;> rfl
        · rw [if_neg ht, if_neg ht]
          have := mt (tb_iff j k H hjH).mpr ht
          simp only [Bool.not_eq_true] at this
          rw [this]
          refine ⟨hok, ?_⟩
          cases (startN yb n x.length W u v).testBit k <;> rfl
      · rw [if_neg hkW, if_neg hkW, if_neg hkW]
        exact ⟨trivial, rfl⟩)
  simp only [List.cons_append, List.nil_append, if_true] at hr
  rw [hr]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hkW : k < W
    · have := hall k (lt_of_lt_of_le hkW (le_trans h.fWL le_rfl))
      rw [if_pos hkW, beq_iff_eq] at this
      exact this
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hsW (Nat.pow_le_pow_right (by norm_num) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hjW (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · intro he k _
    subst he
    split_ifs <;> simp
end
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
def ortB (yb : ℕ → ℕ → ℕ → ℕ → Bool) (n N W j k : ℕ) : Bool :=
  if k < N * N * (2 * W + 7) then
    if j < k % (2 * W + 7) then false
    else decide (startN yb n N W (k / (2 * W + 7) / N) (k / (2 * W + 7) % N) = j - k % (2 * W + 7)) &&
      (realB n (k / (2 * W + 7) / N) (k / (2 * W + 7) % N) &&
        ebSem (sgB yb W (k / (2 * W + 7) / N) (k / (2 * W + 7) % N))
          (mv yb W (k / (2 * W + 7) / N) (k / (2 * W + 7) % N)) (k % (2 * W + 7)))
  else false
theorem residue_facts (c W : ℕ) (z : ℤ) (hW : 1 ≤ W) (hc : (c : ℤ) ≡ z [ZMOD 2 ^ W])
    (hz : 2 * |z| < 2 ^ W) :
    (if 2 ^ W ≤ 2 * (c % 2 ^ W) then 2 ^ W - c % 2 ^ W else c % 2 ^ W) = z.natAbs ∧
    (c % 2 ^ W).testBit (W - 1) = decide (z < 0) := by
  have hpw : (2 : ℕ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold Int.ModEq at hc
  have hr : ((c % 2 ^ W : ℕ) : ℤ) = z % 2 ^ W := by push_cast; exact hc
  have hlt : c % 2 ^ W < 2 ^ W := Nat.mod_lt _ (by positivity)
  generalize c % 2 ^ W = r at hr hlt ⊢
  have hpwZ : (2 : ℤ) ^ W = 2 * ((2 ^ (W - 1) : ℕ) : ℤ) := by exact_mod_cast hpw
  rw [hpw] at hlt ⊢
  rw [hpwZ] at hr hz
  have htb : r.testBit (W - 1) = decide (2 ^ (W - 1) ≤ r) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hb : 2 ^ (W - 1) ≤ r
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]; simp [hb]
    · rw [Nat.div_eq_of_lt (by omega)]; simp [hb]
  rw [htb]
  generalize 2 ^ (W - 1) = Q at hlt hr hz ⊢
  rcases le_or_gt 0 z with h0 | h0
  · rw [abs_of_nonneg h0] at hz
    rw [Int.emod_eq_of_lt h0 (by omega)] at hr
    have : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg h0
    refine ⟨?_, ?_⟩
    · rw [if_neg (by omega)]; omega
    · simp only [decide_eq_decide]; omega
  · rw [abs_of_neg h0] at hz
    have e : z % (2 * (Q : ℤ)) = z + 2 * Q := by
      have h2 : (z + 2 * (Q : ℤ)) % (2 * Q) = z % (2 * Q) := Int.add_emod_right z (2 * Q)
      rw [← h2, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e] at hr
    have : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos h0.le
    refine ⟨?_, ?_⟩
    · rw [if_pos (by omega)]; omega
    · simp only [decide_eq_decide]; omega
section
variable {P : Prog} {x : List Bool} {self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H n : ℕ}
  {yb : ℕ → ℕ → ℕ → ℕ → Bool}
theorem Hyp.val7 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (j : ℕ)
    (hj : j < LoutN x.length W) :
    val P x self (padN 8 [7, j, H, 0]) = decide (∃ k < 2 ^ H, ortB yb n x.length W j k = true) := by
  have env := h.env7 j hj
  have hr := redTree_val_proof P x self _ 8 2 [7, j] HE false (ortS WE LE) H h.fH env
    (ortB yb n x.length W j)
    (fun k hk => by
      have g1 : (padN 8 ([7, j] ++ [0, k])).getD 1 0 = j := rfl
      have g3 : (padN 8 ([7, j] ++ [0, k])).getD (2 + 1) 0 = k := rfl
      have g1' : (padN 8 (7 :: [j, 0, k])).getD 1 0 = j := rfl
      have g3' : (padN 8 (7 :: [j, 0, k])).getD (2 + 1) 0 = k := rfl
      simp only [ortS, OE, bv, BOk, E.eval, g1, g3, h.fW, h.rONE_V, h.rMS_V, ortB]
      by_cases hk1 : k < x.length * x.length * (2 * W + 7)
      · have hN0 : 0 < x.length := by
          rcases Nat.eq_zero_or_pos x.length with h0 | h0
          · rw [h0] at hk1; simp at hk1
          · exact h0
        have he : k / (2 * W + 7) < x.length * x.length := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hk1
        have hu' : k / (2 * W + 7) / x.length < x.length := by
          rw [Nat.div_lt_iff_lt_mul hN0]; exact he
        have hv' : k / (2 * W + 7) % x.length < x.length := Nat.mod_lt _ hN0
        have ho : k % (2 * W + 7) < 2 * W + 7 := Nat.mod_lt _ (by omega)
        simp only [hk1, ↓reduceIte]
        by_cases hjo : j < k % (2 * W + 7)
        · simp only [hjo, ↓reduceIte]; exact ⟨trivial, trivial⟩
        · simp only [hjo, ↓reduceIte]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · exact h.rONE_Ok 7 [j, 0, k] _ _ _ (by norm_num)
              (by simp only [E.eval, OE, h.fW, g3']; exact hu')
              (by simp only [E.eval, OE, h.fW, g3']; exact hv')
              (by simp only [E.eval, OE, h.fW, g3', g1']; omega)
          · exact h.rMS_Ok 7 [j, 0, k] _ _ _ _ (by norm_num)
              (by simp only [E.eval, OE, h.fW, g3']; exact hu')
              (by simp only [E.eval, OE, h.fW, g3']; exact hv')
              (by simp [E.eval])
              (by simp only [E.eval, OE, h.fW, g3']; exact ho)
          · rw [h.val6 _ _ _ hu' hv' (by omega), h.v34 _ _ hu' hv' _ ho]
      · simp only [hk1, ↓reduceIte]; exact ⟨trivial, trivial⟩)
  simpa only [List.cons_append, List.nil_append, Bool.false_eq_true, if_false] using hr
theorem Hyp.outEnv (h : Hyp P x self WE LE HE nOne Y W L H n yb)
    (hP1 : P.decls[self + 1]? = some (outDecl self WE HE)) :
    LeafEnv P x.length (self + 1) (pathCtx 0 (Block.leaf [LoutE WE] (outBody self HE)) []) 1 0 []
      [LoutE WE] (outBody self HE) :=
  leafEnv_of P x.length (self + 1) _ hP1 [] [] [] _ _ rfl rfl rfl (fun dq hdq => by
    simpa [InRange] using hdq)
theorem Hyp.self_lt (h : Hyp P x self WE LE HE nOne Y W L H n yb) : self < P.decls.length :=
  (List.getElem?_eq_some_iff.mp h.fP).1
theorem Hyp.valOut (h : Hyp P x self WE LE HE nOne Y W L H n yb)
    (hP1 : P.decls[self + 1]? = some (outDecl self WE HE)) (j : ℕ) (hj : j < LoutN x.length W) :
    val P x (self + 1) [j] = ((decide (j < x.length) && decide (j + 1 ≤ n)) ||
      decide (∃ k < 2 ^ H, ortB yb n x.length W j k = true)) := by
  have env := h.outEnv hP1
  have hdq : List.Forall₂ (· < ·) [j] ([LoutE WE].map (E.eval x.length [])) := by
    simp only [LoutE, OE, E.eval, h.fW, List.map, List.forall₂_cons, List.Forall₂.nil, and_true]
    unfold LoutN at hj; exact hj
  have m7 : (padE outR [.c 7, .v 0, HE, .c 0]).map (E.eval x.length (padN 1 ([] ++ [j]))) =
      padN 8 [7, j, H, 0] := by
    simp [padE, padN, outR, E.eval, h.fH]
  have m2 : (padE outR [.c 2, HE, .add (.v 0) (.c 1)]).map (E.eval x.length (padN 1 ([] ++ [j]))) =
      padN 8 [2, H, j + 1] := by
    simp [padE, padN, outR, E.eval, h.fH]
  have ok7 : ROk P x.length (self + 1) (pathCtx 0 (Block.leaf [LoutE WE] (outBody self HE)) []) 1
      (padN 1 ([] ++ [j])) (.ext self (padE outR [.c 7, .v 0, HE, .c 0])) := by
    refine ⟨by omega, h.self_lt, ?_⟩
    rw [m7]
    exact (h.env7 j hj).inr [H, 0] (by simp [redDims, E.eval, h.fH])
  have hg0 : (padN 1 ([] ++ [j])).getD 0 0 = j := rfl
  show val P x (self + 1) (padN 1 ([] ++ [j])) = _
  rw [env.hval x rfl [j] hdq ?ok]
  · simp only [outBody, bv, cpy, refV, E.eval, hg0, m7, m2, h.val7 j hj]
    by_cases hjN : j < x.length
    · rw [if_pos hjN, h.val2 (j + 1) (by omega)]; simp [hjN]
    · rw [if_neg hjN]; simp [hjN]
  · simp only [outBody, BOk, cpy, E.eval, hg0]
    by_cases hjN : j < x.length
    · rw [if_pos hjN]
      refine ⟨⟨by omega, h.self_lt, ?_⟩, ok7⟩
      rw [m2]
      exact h.inr2 H (j + 1) (by omega) (by omega)
    · rw [if_neg hjN]; exact ⟨ok7, ok7⟩
end
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
open QAlgorithms.LocalHamiltonian
theorem sum_restrict (f : ℕ → ℕ) (m M : ℕ) (hm : m ≤ M) (hf : ∀ i, m ≤ i → i < M → f i = 0) :
    ∑ i ∈ Finset.range M, f i = ∑ i ∈ Finset.range m, f i := by
  rw [← Finset.sum_range_add_sum_Ico f hm,
    Finset.sum_eq_zero (s := Finset.Ico m M) (fun i hi => by
      simp only [Finset.mem_Ico] at hi; exact hf i hi.1 hi.2), add_zero]
theorem divmod_pair (a b N : ℕ) (hb : b < N) : (a * N + b) / N = a ∧ (a * N + b) % N = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
theorem lex_iff (a b c d N : ℕ) (hb : b < N) (hd : d < N) :
    a * N + b < c * N + d ↔ a < c ∨ (a = c ∧ b < d) := by
  rcases lt_trichotomy a c with hac | rfl | hac
  · have : (a + 1) * N ≤ c * N := Nat.mul_le_mul_right _ hac
    rw [add_mul, one_mul] at this
    constructor
    · intro _; exact Or.inl hac
    · intro _; omega
  · simp
  · have : (c + 1) * N ≤ a * N := Nat.mul_le_mul_right _ hac
    rw [add_mul, one_mul] at this
    constructor
    · intro hh; omega
    · rintro (hh | ⟨hh, _⟩) <;> omega
theorem pair_lt (a b n : ℕ) (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right _ ha
  rw [add_mul, one_mul] at this; omega
def gz (z : ℕ → ℕ → ℤ) (n e : ℕ) : List Bool := encRat (((z (e / n) (e % n)) : ℤ) : ℚ)
section
variable {P : Prog} {x : List Bool} {self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H n : ℕ}
  {yb : ℕ → ℕ → ℕ → ℕ → Bool}
theorem Hyp.real_mv (h : Hyp P x self WE LE HE nOne Y W L H n yb) (z : ℕ → ℕ → ℤ)
    (hz : ∀ u v, u < n → v < n → (csv (yb u v) W : ℤ) ≡ z u v [ZMOD 2 ^ W] ∧ 2 * |z u v| < 2 ^ W)
    (u v : ℕ) (hu : u < n) (hv : v < n) :
    mv yb W u v = (z u v).natAbs ∧ sgB yb W u v = decide (z u v < 0) := by
  have := residue_facts (csv (yb u v) W) W (z u v) (by have := h.fW3; omega) (hz u v hu hv).1
    (hz u v hu hv).2
  exact this
theorem Hyp.gz_len (h : Hyp P x self WE LE HE nOne Y W L H n yb) (z : ℕ → ℕ → ℤ)
    (hz : ∀ u v, u < n → v < n → (csv (yb u v) W : ℤ) ≡ z u v [ZMOD 2 ^ W] ∧ 2 * |z u v| < 2 ^ W)
    (e : ℕ) (he : e < n * n) : (gz z n e).length = 2 * ell yb W (e / n) (e % n) + 7 := by
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0] at he
    · exact h0
  have hu : e / n < n := (Nat.div_lt_iff_lt_mul hn0).mpr he
  have hv : e % n < n := Nat.mod_lt _ hn0
  rw [gz, encRat_length, ell, (h.real_mv z hz _ _ hu hv).1]
theorem Hyp.gz_getD (h : Hyp P x self WE LE HE nOne Y W L H n yb) (z : ℕ → ℕ → ℤ)
    (hz : ∀ u v, u < n → v < n → (csv (yb u v) W : ℤ) ≡ z u v [ZMOD 2 ^ W] ∧ 2 * |z u v| < 2 ^ W)
    (e : ℕ) (he : e < n * n) (o : ℕ) :
    (gz z n e).getD o false = ebSem (sgB yb W (e / n) (e % n)) (mv yb W (e / n) (e % n)) o := by
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0] at he
    · exact h0
  have hu : e / n < n := (Nat.div_lt_iff_lt_mul hn0).mpr he
  have hv : e % n < n := Nat.mod_lt _ hn0
  rw [gz, encRat_getD, (h.real_mv z hz _ _ hu hv).1, (h.real_mv z hz _ _ hu hv).2]
theorem Hyp.startN_real (h : Hyp P x self WE LE HE nOne Y W L H n yb) (z : ℕ → ℕ → ℤ)
    (hz : ∀ u v, u < n → v < n → (csv (yb u v) W : ℤ) ≡ z u v [ZMOD 2 ^ W] ∧ 2 * |z u v| < 2 ^ W)
    (u v : ℕ) (hu : u < n) (hv : v < n) :
    startN yb n x.length W u v = n + 1 + ∑ e' ∈ Finset.range (u * n + v), (gz z n e').length := by
  have hN := h.fn
  unfold startN
  congr 1
  rw [sum_restrict _ n x.length hN (fun u' h1 _ => Finset.sum_eq_zero (fun v' _ => if_neg (by
    intro hh; simp [realB] at hh; omega)))]
  rw [Finset.sum_congr rfl (fun u' _ => sum_restrict
    (fun v' => if realB n u' v' = true ∧ u' * x.length + v' < u * x.length + v then
      2 * ell yb W u' v' + 7 else 0) n x.length hN (fun v' h1 _ => if_neg (by
        intro hh; simp [realB] at hh; omega)))]
  have hm : u * n + v ≤ n * n := (pair_lt u v n hu hv).le
  rw [show ∑ e' ∈ Finset.range (u * n + v), (gz z n e').length =
      ∑ e' ∈ Finset.range (n * n), (if e' < u * n + v then (gz z n e').length else 0) from ?_]
  · rw [sum_range_mul_eqN _ n n]
    apply Finset.sum_congr rfl; intro u' hu'
    apply Finset.sum_congr rfl; intro v' hv'
    simp only [Finset.mem_range] at hu' hv'
    obtain ⟨d1, d2⟩ := divmod_pair u' v' n hv'
    have hl := h.gz_len z hz (u' * n + v') (pair_lt u' v' n hu' hv')
    rw [d1, d2] at hl
    have hreal : realB n u' v' = true := by simp [realB, hu', hv']
    have hlex : u' * x.length + v' < u * x.length + v ↔ u' * n + v' < u * n + v := by
      rw [lex_iff _ _ _ _ _ (by omega) (by omega), lex_iff _ _ _ _ _ hv' hv]
    by_cases hc : u' * n + v' < u * n + v
    · rw [if_pos ⟨hreal, hlex.mpr hc⟩, if_pos hc, hl]
    · rw [if_neg (fun hh => hc (hlex.mp hh.2)), if_neg hc]
  · rw [sum_restrict (fun e' => if e' < u * n + v then (gz z n e').length else 0) (u * n + v) (n * n)
      hm (fun i h1 _ => if_neg (by omega))]
    exact Finset.sum_congr rfl (fun i hi => by simp only [Finset.mem_range] at hi; rw [if_pos hi])
theorem Hyp.ort_iff (h : Hyp P x self WE LE HE nOne Y W L H n yb) (z : ℕ → ℕ → ℤ)
    (hz : ∀ u v, u < n → v < n → (csv (yb u v) W : ℤ) ≡ z u v [ZMOD 2 ^ W] ∧ 2 * |z u v| < 2 ^ W)
    (j : ℕ) :
    (∃ k < 2 ^ H, ortB yb n x.length W j k = true) ↔
      ∃ e < n * n, ∃ o, n + 1 + ∑ e' ∈ Finset.range e, (gz z n e').length + o = j ∧
        (gz z n e).getD o false = true := by
  constructor
  · rintro ⟨k, _, hb⟩
    unfold ortB at hb
    by_cases hk1 : k < x.length * x.length * (2 * W + 7)
    · rw [if_pos hk1] at hb
      by_cases hjo : j < k % (2 * W + 7)
      · rw [if_pos hjo] at hb; exact absurd hb (by simp)
      · rw [if_neg hjo] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨hst, hre, heb⟩ := hb
        have hre' : k / (2 * W + 7) / x.length < n ∧ k / (2 * W + 7) % x.length < n := by
          simpa [realB] using hre
        refine ⟨k / (2 * W + 7) / x.length * n + k / (2 * W + 7) % x.length,
          pair_lt _ _ _ hre'.1 hre'.2, k % (2 * W + 7), ?_, ?_⟩
        · rw [h.startN_real z hz _ _ hre'.1 hre'.2] at hst; omega
        · obtain ⟨d1, d2⟩ := divmod_pair (k / (2 * W + 7) / x.length) (k / (2 * W + 7) % x.length)
            n hre'.2
          rw [h.gz_getD z hz _ (pair_lt _ _ _ hre'.1 hre'.2), d1, d2]; exact heb
    · rw [if_neg hk1] at hb; exact absurd hb (by simp)
  · rintro ⟨e, he, o, hsum, hget⟩
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0] at he
      · exact h0
    have hu' : e / n < n := (Nat.div_lt_iff_lt_mul hn0).mpr he
    have hv' : e % n < n := Nat.mod_lt _ hn0
    have hN := h.fn
    have heq : e / n * n + e % n = e := Nat.div_add_mod' e n
    have hlen := h.gz_len z hz e he
    have ho : o < 2 * W + 7 := by
      have := getD_true_lt hget; have := ell_le yb W (e / n) (e % n); omega
    have hpair : e / n * x.length + e % n < x.length * x.length :=
      pair_lt _ _ _ (by omega) (by omega)
    have hk1 : (e / n * x.length + e % n) * (2 * W + 7) + o < x.length * x.length * (2 * W + 7) := by
      have : (e / n * x.length + e % n + 1) * (2 * W + 7) ≤ x.length * x.length * (2 * W + 7) :=
        Nat.mul_le_mul_right _ hpair
      rw [add_mul, one_mul] at this; omega
    refine ⟨(e / n * x.length + e % n) * (2 * W + 7) + o, ?_, ?_⟩
    · have := h.fHN; omega
    have hdo := divmod_pair (e / n * x.length + e % n) o (2 * W + 7) ho
    have hdp := divmod_pair (e / n) (e % n) x.length (by omega)
    unfold ortB
    rw [if_pos hk1, hdo.1, hdo.2, hdp.1, hdp.2, if_neg (by omega)]
    have hst := h.startN_real z hz (e / n) (e % n) hu' hv'
    rw [heq] at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, by simp [realB, hu', hv'], ?_⟩
    rw [← h.gz_getD z hz e he]; exact hget
end
theorem out_val_proof (P : Prog) (x : List Bool) (self : ℕ) (WE LE HE : E)
    (nOne : E → BRef) (Y : E → E → E → E → BRef) (W L H n : ℕ)
    (hW : ∀ σ, WE.eval x.length σ = W) (hL : ∀ σ, LE.eval x.length σ = L)
    (hH : ∀ σ, HE.eval x.length σ = H)
    (hW3 : 3 ≤ W) (hWL : W ≤ 2 ^ L)
    (hHN : x.length * x.length * (2 * W + 7) + x.length + 1 < 2 ^ H)
    (hLW : LoutN x.length W < 2 ^ W)
    (hP : P.decls[self]? = some ((outRoot WE LE HE nOne Y).compile self))
    (hP1 : P.decls[self + 1]? = some (outDecl self WE HE))
    (hn : n ≤ x.length)
    (hnOne : ∀ ctx R σ (e : E), e.eval x.length σ ≤ x.length →
      ROk P x.length self ctx R σ (nOne e) ∧
      refV P x self ctx R σ (nOne e) = decide (e.eval x.length σ = n))
    (yb : ℕ → ℕ → ℕ → ℕ → Bool) (z : ℕ → ℕ → ℤ)
    (hY : ∀ ctx R σ (eu ev ep eb : E), eu.eval x.length σ < x.length →
      ev.eval x.length σ < x.length → ep.eval x.length σ < 2 → eb.eval x.length σ < W →
      ROk P x.length self ctx R σ (Y eu ev ep eb) ∧
      refV P x self ctx R σ (Y eu ev ep eb) =
        yb (eu.eval x.length σ) (ev.eval x.length σ) (ep.eval x.length σ) (eb.eval x.length σ))
    (hz : ∀ u v, u < n → v < n →
      (csv (yb u v) W : ℤ) ≡ z u v [ZMOD 2 ^ W] ∧ 2 * |z u v| < 2 ^ W) :
    (encodeMatrix (fun u v : Fin n => ((z u v : ℤ) : ℚ))).length ≤ LoutN x.length W ∧
    ∀ j < LoutN x.length W,
      val P x (self + 1) [j] = (encodeMatrix (fun u v : Fin n => ((z u v : ℤ) : ℚ))).getD j false := by
  have h : Hyp P x self WE LE HE nOne Y W L H n yb :=
    ⟨hW, hL, hH, hW3, hWL, hHN, hLW, hP, hn, hnOne, hY⟩
  have hA : encodeMatrix (fun u v : Fin n => ((z u v : ℤ) : ℚ)) =
      List.replicate n true ++ [false] ++ (List.range (n * n)).flatMap (gz z n) := by
    unfold encodeMatrix; rw [encodeEntries_eq n (fun a b => ((z a b : ℤ) : ℚ))]; rfl
  rw [hA]
  have hlenS : ((List.range (n * n)).flatMap (gz z n)).length ≤ n * n * (2 * W + 7) := by
    rw [flat_len]
    have : ∑ e ∈ Finset.range (n * n), (gz z n e).length ≤ ∑ e ∈ Finset.range (n * n), (2 * W + 7) :=
      Finset.sum_le_sum (fun e he => by
        simp only [Finset.mem_range] at he
        rw [h.gz_len z hz e he]; have := ell_le yb W (e / n) (e % n); omega)
    simpa using this
  have hnn : n * n ≤ x.length * x.length := Nat.mul_le_mul hn hn
  have hnn' : n * n * (2 * W + 7) ≤ x.length * x.length * (2 * W + 7) := Nat.mul_le_mul_right _ hnn
  have hpre : (List.replicate n true ++ [false]).length = n + 1 := by simp
  refine ⟨?_, fun j hj => ?_⟩
  · rw [List.length_append, hpre]; unfold LoutN; omega
  · rw [h.valOut hP1 j hj, Bool.eq_iff_iff]
    rcases lt_or_ge j (n + 1) with hjn | hjn
    · rw [List.getD_append _ _ _ _ (by rw [hpre]; omega)]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h.ort_iff z hz j]
      rcases lt_or_ge j n with hjn' | hjn'
      · rw [List.getD_append _ _ _ _ (by simp; omega)]
        constructor
        · intro _; simp [List.getD_eq_getElem?_getD, hjn']
        · intro _; left; omega
      · obtain rfl : j = n := by omega
        rw [List.getD_append_right _ _ _ _ (by simp)]
        simp only [List.length_replicate, Nat.sub_self]
        constructor
        · rintro (⟨_, h2⟩ | ⟨e, he, o, h1, h2⟩) <;> omega
        · intro hh; simp at hh
    · rw [List.getD_append_right _ _ _ _ (by rw [hpre]; omega), hpre, flat_getD]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h.ort_iff z hz j]
      constructor
      · rintro (⟨_, h2⟩ | ⟨e, he, o, h1, h2⟩)
        · omega
        · exact ⟨e, he, o, by omega, h2⟩
      · rintro ⟨e, he, o, h1, h2⟩
        exact Or.inr ⟨e, he, o, by omega, h2⟩
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Out
open Blk CS
theorem out_val (P : Prog) (x : List Bool) (self : ℕ) (WE LE HE : E)
    (nOne : E → BRef) (Y : E → E → E → E → BRef) (W L H n : ℕ)
    (hW : ∀ σ, WE.eval x.length σ = W) (hL : ∀ σ, LE.eval x.length σ = L)
    (hH : ∀ σ, HE.eval x.length σ = H)
    (hW3 : 3 ≤ W) (hWL : W ≤ 2 ^ L)
    (hHN : x.length * x.length * (2 * W + 7) + x.length + 1 < 2 ^ H)
    (hLW : LoutN x.length W < 2 ^ W)
    (hP : P.decls[self]? = some ((outRoot WE LE HE nOne Y).compile self))
    (hP1 : P.decls[self + 1]? = some (outDecl self WE HE))
    (hn : n ≤ x.length)
    (hnOne : ∀ ctx R σ (e : E), e.eval x.length σ ≤ x.length →
      ROk P x.length self ctx R σ (nOne e) ∧
      refV P x self ctx R σ (nOne e) = decide (e.eval x.length σ = n))
    (yb : ℕ → ℕ → ℕ → ℕ → Bool) (z : ℕ → ℕ → ℤ)
    (hY : ∀ ctx R σ (eu ev ep eb : E), eu.eval x.length σ < x.length →
      ev.eval x.length σ < x.length → ep.eval x.length σ < 2 → eb.eval x.length σ < W →
      ROk P x.length self ctx R σ (Y eu ev ep eb) ∧
      refV P x self ctx R σ (Y eu ev ep eb) =
        yb (eu.eval x.length σ) (ev.eval x.length σ) (ep.eval x.length σ) (eb.eval x.length σ))
    (hz : ∀ u v, u < n → v < n →
      (csv (yb u v) W : ℤ) ≡ z u v [ZMOD 2 ^ W] ∧ 2 * |z u v| < 2 ^ W) :
    (encodeMatrix (fun u v : Fin n => ((z u v : ℤ) : ℚ))).length ≤ LoutN x.length W ∧
    ∀ j < LoutN x.length W,
      val P x (self + 1) [j] = (encodeMatrix (fun u v : Fin n => ((z u v : ℤ) : ℚ))).getD j false  :=
  @CommutativeRankNC.Approximation.UC.Out.out_val_proof P x self WE LE HE nOne Y W L H n hW hL hH hW3 hWL hHN hLW hP hP1 hn hnOne yb z hY hz
end CommutativeRankNC.Approximation.UC.Out
end


