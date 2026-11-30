-- Prove2me | Definitions.hex_db.hex_93.Def_CommutativeRankNC_Approximation_L3_DenA
-- name    : CommutativeRankNC_Approximation_L3_DenA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:21:31.718275+00:00
-- url     : https://prove2.me/theorems/db930c80-f0a7-4222-b061-6e8994fd6831
-- title:
--   Integer generators: exclusion products of denominators
-- statement:
--   Circuit component computing the integer generators $B^{\mathbb Z}_i=(\prod\mathrm{den})\,B_i$: for every entry, the product of all other denominators is computed by product trees in carry-save arithmetic. This part contains the component's definitions and the arithmetic identity $\prod_{e}\mathrm{den}_e/\mathrm{den}_{e_0}=\prod_{e\ne e_0}\mathrm{den}_e$.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_3a.hex_a5.Def_CommutativeRankNC_Approximation_L3_CSb
import Definitions.hex_a3.hex_39.Def_CommutativeRankNC_Approximation_L3_CSd
import Definitions.hex_98.hex_35.Def_CommutativeRankNC_Approximation_AlgZLib
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Den
open Blk CS
def selE (k e S : E) : E := .lt k e k (.lt e k (.lt k S k S) S)
def outE (hh p b : E) : List E := [hh, .c 1, .c 0, .add (.c 8) p, b]
section
variable (SE hE WE LE NbE : E) (rl sg : E → BRef) (mg dn : E → E → BRef)
def auxLeaf : Block :=
  .leaf [SE, .c 3]
    (.ite (.v 2) (.c 1) (.not (rl (.v 1)))
      (.ite (.v 2) (.c 2) (.not (sg (.v 1))) (cpy (sg (.v 1)))))
def den0Leaf : Block :=
  .leaf [.add SE (.c 1), .c 2, WE]
    (.ite (.v 1) SE
      (.ite (.v 2) (.c 1)
        (.ite (.v 3) (.c 1) (.or (.loc 0 [0] [.v 1, .c 0]) (dn (.v 1) (.c 0)))
          (.ite (.v 3) NbE (.and (rl (.v 1)) (dn (.v 1) (.v 3))) (.const false)))
        (.const false))
      (.ite (.v 2) (.c 1) (.ite (.v 3) (.c 1) (.const true) (.const false)) (.const false)))
def mag0Leaf : Block :=
  .leaf [SE, .c 2, WE]
    (.ite (.v 2) (.c 1)
      (.ite (.v 3) NbE (.and (rl (.v 1)) (mg (.v 1) (.v 3))) (.const false))
      (.const false))
def hD : E := dotH (.c 0) LE
def vLeaf : Block :=
  .leaf [.pow2 hE, .c 2, WE]
    (.ite (.v 2) (.c 1)
      (cpy (.loc 0 [1] [selE (.v 4) (.v 1) SE, .v 5, .v 6]))
      (.ite (.v 4) (.pow2 (.sub hE (.c 1)))
        (cpy (.loc 2 [1] ([.sub (.v 2) (.c 1), .v 4] ++ outE (hD LE) (.v 5) (.v 6))))
        (.const false)))
def pdLeaf : Block :=
  csSum 5 (hD LE) WE (dotS LE (fun _ => .c 1)
    (fun _ p b => .loc 3 [0] [.mul (.c 2) (.v 4), p, b])
    (fun _ q b => .loc 3 [0] [.add (.mul (.c 2) (.v 4)) (.c 1), q, b]))
def tTree : Block :=
  .loop SE (.loop hE (.seq [vLeaf SE hE WE LE, .loop (.pow2 (.sub hE (.c 1))) (pdLeaf WE LE)]))
def qLeaf : Block :=
  csSum 2 (hD LE) WE (dotS LE (fun _ => .c 1)
    (fun _ p b => .loc 0 [2] [.v 1, p, b])
    (fun _ q b => .loc 0 [3, 1] ([.v 1, .sub hE (.c 1), .c 0] ++ outE (hD LE) q b)))
def nqLeaf : Block :=
  csSum 2 (.c 1) WE (negS (fun p b => .loc 0 [4] (.v 1 :: outE (hD LE) p b)))
def qqLeaf : Block :=
  .leaf [.c 2, .c 2, WE]
    (.ite (.v 2) (.c 1)
      (cpy (.loc 0 [4] (.v 1 :: outE (hD LE) (.v 3) (.v 4))))
      (cpy (.loc 0 [5] (.v 1 :: outE (.c 1) (.v 3) (.v 4)))))
def biLeaf : Block :=
  csSum 2 (.c 1) WE (selS (fun _ => .c 1) (fun k => .loc 0 [0] [.v 1, .add k (.c 1)])
    (fun k p b => .loc 0 [6] [.v 1, k, p, b]))
def denRoot : Block :=
  .seq [auxLeaf SE rl sg, den0Leaf SE WE NbE rl dn, mag0Leaf SE WE NbE rl mg,
    tTree SE hE WE LE, .loop SE (qLeaf hE WE LE), .loop SE (nqLeaf WE LE), .loop SE (qqLeaf WE LE),
    .loop SE (biLeaf WE)]
end
def denOut (e p b : ℕ) : List ℕ := padN 10 [7, e, 1, 1, 0, 8 + p, b]
def denOutE (e p b : E) : List E := [.c 7, e, .c 1, .c 1, .c 0, .add (.c 8) p, b, .c 0, .c 0, .c 0]
theorem denOutE_eval (N : ℕ) (σ : List ℕ) (e p b : E) :
    (denOutE e p b).map (E.eval N σ) = denOut (e.eval N σ) (p.eval N σ) (b.eval N σ) := by
  simp [denOutE, denOut, padN, E.eval]
def denTarget (S : ℕ) (rlv sgv : ℕ → Bool) (mgv dnv : ℕ → ℕ) (e : ℕ) : ℤ :=
  if rlv e then (if sgv e then -1 else 1) * (mgv e : ℤ) *
    ∏ j ∈ (Finset.range S).erase e, ((if rlv j then dnv j else 1 : ℕ) : ℤ) else 0
def slotReal (m n N e : ℕ) : Bool := decide (e / (N * N) < m ∧ e / N % N < n ∧ e % N < n)
def slotEnt {n m : ℕ} (B : Fin m → QMatrix n) (N e : ℕ) : ℚ :=
  if h : e / (N * N) < m ∧ e / N % N < n ∧ e % N < n then
    B ⟨e / (N * N), h.1⟩ ⟨e / N % N, h.2.1⟩ ⟨e % N, h.2.2⟩ else 0
def cubeE : E := .mul .N (.mul .N .N)
def denHE : E := .add (.iter cubeE (.lt (.pow2 (.v 0)) cubeE (.add (.v 0) (.c 1)) (.v 0)) (.c 0)) (.c 1)
end Den
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Den
open Blk CS
theorem dn_loc_ok (P : Prog) (x : List Bool) (self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ)
    (t : ℕ) (p : List ℕ) (d : List E) (path dyn : List ℕ)
    (htg : locTarget ctx R x.length σ t p d = some (fidx root path dyn))
    (hin : InRange x.length root path dyn) (hlex : lexLt (fidx root path dyn) σ) :
    ROk P x.length self ctx R σ (.loc t p d) ∧
      refV P x self ctx R σ (.loc t p d) = val P x self (fidx root path dyn) := by
  refine ⟨⟨_, htg, ?_, hlex⟩, ?_⟩
  · rw [declAt_of_hP P self root hP]; exact fidx_forall₂_proof root self x.length path dyn hin
  · simp [refV, htg]
theorem dn_loc_okD (P : Prog) (N : ℕ) (self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ)
    (t : ℕ) (p : List ℕ) (d : List E) (path dyn : List ℕ)
    (htg : locTarget ctx R N σ t p d = some (fidx root path dyn))
    (hin : InRange N root path dyn) (hlex : lexLt (fidx root path dyn) σ) :
    ROk P N self ctx R σ (.loc t p d) ∧
      refD P N self ctx R σ (.loc t p d) = dep P N self (fidx root path dyn) := by
  refine ⟨⟨_, htg, ?_, hlex⟩, ?_⟩
  · rw [declAt_of_hP P self root hP]; exact fidx_forall₂_proof root self N path dyn hin
  · simp [refD, htg]
section
variable (SE hE WE LE NbE : E) (rl sg : E → BRef) (mg dn : E → E → BRef)
theorem rank_den : rank (denRoot SE hE WE LE NbE rl sg mg dn) = 10 := by
  simp [rank, rankL, denRoot, auxLeaf, den0Leaf, mag0Leaf, tTree, vLeaf, pdLeaf, qLeaf, nqLeaf,
    qqLeaf, biLeaf, csSum, csSumDims]
end
theorem root_loc (SE hE WE LE NbE : E) (rl sg : E → BRef) (mg dn : E → E → BRef) (N : ℕ)
    (c : ℕ) (q : List ℕ) (σ : List ℕ) (p : List ℕ) (d : List E) :
    locTarget (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) (c :: q)) 10 N σ 0 p d =
      some (padN 10 ((walk (denRoot SE hE WE LE NbE rl sg mg dn) p d).map (E.eval N σ))) := by
  simp [locTarget, ctxFind, pathCtx, denRoot]
def dpr (rlv : ℕ → Bool) (dnv : ℕ → ℕ) (j : ℕ) : ℕ := if rlv j then dnv j else 1
def d0v (S : ℕ) (rlv : ℕ → Bool) (dnv : ℕ → ℕ) (j : ℕ) : ℕ := if j < S then dpr rlv dnv j else 1
def mpr (rlv : ℕ → Bool) (mgv : ℕ → ℕ) (j : ℕ) : ℕ := if rlv j then mgv j else 0
theorem tb_one (b : ℕ) : (1 : ℕ).testBit b = decide (b = 0) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · decide
  · rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (by omega))]; simp; omega
theorem tb_big (n Nb b : ℕ) (hn : n < 2 ^ Nb) (hb : Nb ≤ b) : n.testBit b = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hb))
@[simp] theorem padN_gi (R : ℕ) (l : List ℕ) (i : ℕ) : (padN R l)[i]?.getD 0 = l[i]?.getD 0 := by
  unfold padN
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getElem?_append_left hi]
  · rw [List.getElem?_append_right hi, List.getElem?_eq_none (l := l) hi, List.getElem?_replicate]
    split_ifs <;> rfl
def selN (e k S : ℕ) : ℕ := if k < e then k else if e < k then (if k < S then k else S) else S
theorem selE_eval (N : ℕ) (σ : List ℕ) (k e S : E) :
    (selE k e S).eval N σ = selN (e.eval N σ) (k.eval N σ) (S.eval N σ) := by
  simp only [selE, E.eval, selN]
theorem selN_le (e k S : ℕ) (he : e < S) : selN e k S ≤ S := by
  unfold selN; split_ifs <;> omega
theorem bvN_congr (f g : ℕ → Bool) (W : ℕ) (h : ∀ b < W, f b = g b) : bvN f W = bvN g W := by
  unfold bvN; exact Finset.sum_congr rfl (fun b hb => by rw [h b (Finset.mem_range.1 hb)])
theorem csv_congr (f g : ℕ → ℕ → Bool) (W : ℕ) (h : ∀ p < 2, ∀ b < W, f p b = g p b) :
    csv f W = csv g W := by
  unfold csv
  rw [bvN_congr (f 0) (g 0) W (h 0 (by norm_num)), bvN_congr (f 1) (g 1) W (h 1 (by norm_num))]
theorem bvN_testBit (n : ℕ) : ∀ W, bvN (fun b => n.testBit b) W = n % 2 ^ W
  | 0 => by simp [bvN, Nat.mod_one]
  | W + 1 => by
    rw [bvN, Finset.sum_range_succ, ← bvN, bvN_testBit n W, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : n / 2 ^ W % 2 = 1
    · simp [h]
    · have h0 : n / 2 ^ W % 2 = 0 := by omega
      simp [h0]
theorem csv_bits (n W : ℕ) : csv (fun p b => (p == 0 && n.testBit b)) W = n % 2 ^ W := by
  unfold csv
  have h1 : bvN (fun b => ((1 : ℕ) == 0 && n.testBit b)) W = 0 := by simp [bvN]
  rw [h1]; simp [bvN_testBit]
theorem modW (n W : ℕ) : ((n % 2 ^ W : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD 2 ^ W] := by
  push_cast; exact Int.mod_modEq _ _
theorem fV_prod (S h e : ℕ) (rlv : ℕ → Bool) (dnv : ℕ → ℕ) (he : e < S) (hSh : S ≤ 2 ^ h) :
    ∏ j ∈ Finset.range (2 ^ h), ((d0v S rlv dnv (selN e j S) : ℕ) : ℤ) =
      ∏ j ∈ (Finset.range S).erase e, ((dpr rlv dnv j : ℕ) : ℤ) := by
  have hterm : ∀ j, ((d0v S rlv dnv (selN e j S) : ℕ) : ℤ) =
      if j ∈ (Finset.range S).erase e then ((dpr rlv dnv j : ℕ) : ℤ) else 1 := by
    intro j
    simp only [Finset.mem_erase, Finset.mem_range, selN, d0v]
    split_ifs <;> first | rfl | omega | simp
  rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_ite_mem]
  congr 1
  ext j; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_erase]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2⟩; exact ⟨lt_of_lt_of_le h2 hSh, h1, h2⟩
structure DHyp (P : Prog) (x : List Bool) (self : ℕ) (SE hE WE LE NbE : E)
    (rl sg : E → BRef) (mg dn : E → E → BRef) (S h W L Nb : ℕ)
    (rlv sgv : ℕ → Bool) (mgv dnv : ℕ → ℕ) : Prop where
  hP : P.decls[self]? = some ((denRoot SE hE WE LE NbE rl sg mg dn).compile self)
  hS : ∀ σ, SE.eval x.length σ = S
  hh : ∀ σ, hE.eval x.length σ = h
  hW : ∀ σ, WE.eval x.length σ = W
  hL : ∀ σ, LE.eval x.length σ = L
  hNb : ∀ σ, NbE.eval x.length σ = Nb
  h1 : 1 ≤ h
  hSh : S ≤ 2 ^ h
  hWL : W ≤ 2 ^ L
  hNbW : Nb ≤ W
  hNb1 : 1 ≤ Nb
  hmgv : ∀ e < S, mgv e < 2 ^ Nb
  hdnv : ∀ e < S, dnv e < 2 ^ Nb
  hrl : ∀ ctx R σ (ee : E), ee.eval x.length σ < S →
      ROk P x.length self ctx R σ (rl ee) ∧ refV P x self ctx R σ (rl ee) = rlv (ee.eval x.length σ)
  hsg : ∀ ctx R σ (ee : E), ee.eval x.length σ < S →
      ROk P x.length self ctx R σ (sg ee) ∧ refV P x self ctx R σ (sg ee) = sgv (ee.eval x.length σ)
  hmg : ∀ ctx R σ (ee bb : E), ee.eval x.length σ < S → bb.eval x.length σ < Nb →
      ROk P x.length self ctx R σ (mg ee bb) ∧
      refV P x self ctx R σ (mg ee bb) = (mgv (ee.eval x.length σ)).testBit (bb.eval x.length σ)
  hdn : ∀ ctx R σ (ee bb : E), ee.eval x.length σ < S → bb.eval x.length σ < Nb →
      ROk P x.length self ctx R σ (dn ee bb) ∧
      refV P x self ctx R σ (dn ee bb) = (dnv (ee.eval x.length σ)).testBit (bb.eval x.length σ)
section V
variable {P : Prog} {x : List Bool} {self : ℕ} {SE hE WE LE NbE : E}
    {rl sg : E → BRef} {mg dn : E → E → BRef} {S h W L Nb : ℕ}
    {rlv sgv : ℕ → Bool} {mgv dnv : ℕ → ℕ}
    (H : DHyp P x self SE hE WE LE NbE rl sg mg dn S h W L Nb rlv sgv mgv dnv)
include H
theorem aux_val (e j : ℕ) (he : e < S) (hj : j < 3) :
    val P x self (padN 10 [0, e, j]) =
      (if j = 0 then !rlv e else if j = 1 then !sgv e else sgv e) := by
  have hin : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, j] := by
    simp [InRange, InRangeL, denRoot, auxLeaf, E.eval, DHyp.hS H]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, j] = padN 10 [0, e, j] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, auxLeaf]
  have key := blk_val_proof P x self _ (DHyp.hP H) [0] [e, j] hin _ _ rfl
  rw [hf, rank_den] at key
  have g1 : (padN 10 [0, e, j])[1]?.getD 0 = e := by simp [padN]
  have g2 : (padN 10 [0, e, j])[2]?.getD 0 = j := by simp [padN]
  generalize padN 10 [0, e, j] = σ at key g1 g2 ⊢
  have hrl0 := DHyp.hrl H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [0]) 10 σ
    (.v 1) (by simp only [E.eval, List.getD_eq_getElem?_getD, g1]; exact he)
  have hsg0 := DHyp.hsg H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [0]) 10 σ
    (.v 1) (by simp only [E.eval, List.getD_eq_getElem?_getD, g1]; exact he)
  simp only [E.eval, List.getD_eq_getElem?_getD, g1] at hrl0 hsg0
  interval_cases j <;>
    (rw [key (by simp [BOk, cpy, E.eval, g2, hrl0.1, hsg0.1])]; simp [bv, cpy, E.eval, g2, hrl0.2, hsg0.2])
theorem den0_val (e p b : ℕ) (he : e ≤ S) (hp : p < 2) (hb : b < W) :
    val P x self (padN 10 [1, e, p, b]) = (p == 0 && (d0v S rlv dnv e).testBit b) := by
  have hS := DHyp.hS H
  have hW := DHyp.hW H
  have hNb := DHyp.hNb H
  have hin : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [1] [e, p, b] := by
    simp [InRange, InRangeL, denRoot, den0Leaf, E.eval, hS, hW]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [1] [e, p, b] = padN 10 [1, e, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, den0Leaf]
  have key := blk_val_proof P x self _ (DHyp.hP H) [1] [e, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  have haux : e < S → ROk P x.length self (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10
      (padN 10 [1, e, p, b]) (.loc 0 [0] [.v 1, .c 0]) ∧
      refV P x self (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10
      (padN 10 [1, e, p, b]) (.loc 0 [0] [.v 1, .c 0]) = !rlv e := by
    intro heS
    have hin0 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, 0] := by
      simp [InRange, InRangeL, denRoot, auxLeaf, E.eval, hS]; omega
    have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, 0] = padN 10 [0, e, 0] := by
      simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, auxLeaf]
    have := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10
      (padN 10 [1, e, p, b]) 0 [0] [.v 1, .c 0] [0] [e, 0]
      (by rw [root_loc, hf0]; simp [walk, walkL, denRoot, auxLeaf, E.eval, padN]) hin0
      (by rw [hf0]; simp [padN, lexLt])
    rw [hf0, aux_val H e 0 heS (by norm_num)] at this
    simpa using this
  have g1 : (padN 10 [1, e, p, b])[1]?.getD 0 = e := by simp [padN]
  have g2 : (padN 10 [1, e, p, b])[2]?.getD 0 = p := by simp [padN]
  have g3 : (padN 10 [1, e, p, b])[3]?.getD 0 = b := by simp [padN]
  set σ := padN 10 [1, e, p, b] with hσ
  have hdnr := fun (bb : E) (hb1 : e < S) (hb2 : bb.eval x.length σ < Nb) =>
    DHyp.hdn H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10 σ (.v 1) bb
      (by simp only [E.eval, List.getD_eq_getElem?_getD, g1]; exact hb1) hb2
  have hrlr := fun (hb1 : e < S) =>
    DHyp.hrl H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10 σ (.v 1)
      (by simp only [E.eval, List.getD_eq_getElem?_getD, g1]; exact hb1)
  simp only [E.eval, List.getD_eq_getElem?_getD, g1] at hdnr hrlr
  have hNb1 := DHyp.hNb1 H
  have hdv := DHyp.hdnv H
  by_cases heS : e < S
  · have hd : d0v S rlv dnv e = dpr rlv dnv e := if_pos heS
    rw [hd]
    have hok : BOk P x.length self (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10 σ
        (BBody.ite (.v 1) SE
          (.ite (.v 2) (.c 1)
            (.ite (.v 3) (.c 1) (.or (.loc 0 [0] [.v 1, .c 0]) (dn (.v 1) (.c 0)))
              (.ite (.v 3) NbE (.and (rl (.v 1)) (dn (.v 1) (.v 3))) (.const false)))
            (.const false))
          (.ite (.v 2) (.c 1) (.ite (.v 3) (.c 1) (.const true) (.const false)) (.const false))) := by
      simp only [BOk, E.eval, List.getD_eq_getElem?_getD, g1, g2, g3, hS, hNb]
      rw [if_pos heS]
      split_ifs with h2 h3 h4
      · exact ⟨(haux heS).1, (hdnr (.c 0) heS (by simp [E.eval]; omega)).1⟩
      · exact ⟨(hrlr heS).1, (hdnr (.v 3) heS (by simp [E.eval, g3]; omega)).1⟩
      all_goals trivial
    rw [key hok]
    simp only [bv, E.eval, List.getD_eq_getElem?_getD, g1, g2, g3, hS, hNb]
    rw [if_pos heS]
    split_ifs with h2 h3 h4
    · rw [(haux heS).2, (hdnr (.c 0) heS (by simp [E.eval]; omega)).2]
      have hp0 : p = 0 := by omega
      have hb0 : b = 0 := by omega
      subst hp0 hb0
      simp [dpr, E.eval]; cases rlv e <;> simp [tb_one]
    · have h' := (hdnr (.v 3) heS (by simp [E.eval, g3]; omega)).2
      simp only [E.eval, List.getD_eq_getElem?_getD, g3] at h'
      rw [(hrlr heS).2, h']
      have hp0 : p = 0 := by omega
      subst hp0
      simp [dpr]; cases rlv e <;> simp [tb_one]; omega
    · have hp0 : p = 0 := by omega
      subst hp0
      simp [dpr]; cases rlv e <;> simp [tb_one]
      · omega
      · exact tb_big (dnv e) Nb b (hdv e heS) (by omega)
    · have : p ≠ 0 := by omega
      simp [this]
  · have heq : e = S := by omega
    have hd : d0v S rlv dnv e = 1 := if_neg heS
    rw [hd]
    have hok : BOk P x.length self (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [1]) 10 σ
        (BBody.ite (.v 1) SE
          (.ite (.v 2) (.c 1)
            (.ite (.v 3) (.c 1) (.or (.loc 0 [0] [.v 1, .c 0]) (dn (.v 1) (.c 0)))
              (.ite (.v 3) NbE (.and (rl (.v 1)) (dn (.v 1) (.v 3))) (.const false)))
            (.const false))
          (.ite (.v 2) (.c 1) (.ite (.v 3) (.c 1) (.const true) (.const false)) (.const false))) := by
      simp only [BOk, E.eval, List.getD_eq_getElem?_getD, g1, g2, g3, hS, hNb]
      rw [if_neg heS]
      split_ifs <;> trivial
    rw [key hok]
    simp only [bv, E.eval, List.getD_eq_getElem?_getD, g1, g2, g3, hS, hNb]
    rw [if_neg heS]
    split_ifs with h2 h3 <;> simp [tb_one] <;> omega
theorem mag0_val (e p b : ℕ) (he : e < S) (hp : p < 2) (hb : b < W) :
    val P x self (padN 10 [2, e, p, b]) = (p == 0 && (mpr rlv mgv e).testBit b) := by
  have hS := DHyp.hS H
  have hW := DHyp.hW H
  have hNb := DHyp.hNb H
  have hin : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [2] [e, p, b] := by
    simp [InRange, InRangeL, denRoot, mag0Leaf, E.eval, hS, hW]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [2] [e, p, b] = padN 10 [2, e, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, mag0Leaf]
  have key := blk_val_proof P x self _ (DHyp.hP H) [2] [e, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  have g1 : (padN 10 [2, e, p, b])[1]?.getD 0 = e := by simp [padN]
  have g2 : (padN 10 [2, e, p, b])[2]?.getD 0 = p := by simp [padN]
  have g3 : (padN 10 [2, e, p, b])[3]?.getD 0 = b := by simp [padN]
  set σ := padN 10 [2, e, p, b] with hσ
  have hmgr := fun (bb : E) (hb2 : bb.eval x.length σ < Nb) =>
    DHyp.hmg H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [2]) 10 σ (.v 1) bb
      (by simp only [E.eval, List.getD_eq_getElem?_getD, g1]; exact he) hb2
  have hrlr := DHyp.hrl H (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [2]) 10 σ (.v 1)
      (by simp only [E.eval, List.getD_eq_getElem?_getD, g1]; exact he)
  simp only [E.eval, List.getD_eq_getElem?_getD, g1] at hmgr hrlr
  have hmv := DHyp.hmgv H
  have hok : BOk P x.length self (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [2]) 10 σ
      (.ite (.v 2) (.c 1)
        (.ite (.v 3) NbE (.and (rl (.v 1)) (mg (.v 1) (.v 3))) (.const false))
        (.const false)) := by
    simp only [BOk, E.eval, List.getD_eq_getElem?_getD, g2, g3, hNb]
    split_ifs with h2 h3
    · exact ⟨hrlr.1, (hmgr (.v 3) (by simp [E.eval, g3]; omega)).1⟩
    all_goals trivial
  rw [key hok]
  simp only [bv, E.eval, List.getD_eq_getElem?_getD, g2, g3, hNb]
  split_ifs with h2 h3
  · have h' := (hmgr (.v 3) (by simp [E.eval, g3]; omega)).2
    simp only [E.eval, List.getD_eq_getElem?_getD, g3] at h'
    rw [hrlr.2, h']
    have hp0 : p = 0 := by omega
    subst hp0
    simp [mpr]; cases rlv e <;> simp
  · have hp0 : p = 0 := by omega
    subst hp0
    simp [mpr]; cases rlv e <;> simp
    exact tb_big (mgv e) Nb b (hmv e he) (by omega)
  · have : p ≠ 0 := by omega
    simp [this]
theorem v0_val (e k p b : ℕ) (he : e < S) (hk : k < 2 ^ h) (hp : p < 2) (hb : b < W) :
    val P x self (padN 10 [3, e, 0, 0, k, p, b]) = val P x self (padN 10 [1, selN e k S, p, b]) := by
  have hS := DHyp.hS H
  have hW := DHyp.hW H
  have hh := DHyp.hh H
  have h1 := DHyp.h1 H
  have hin : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, 0, k, p, b] := by
    simp [InRange, InRangeL, denRoot, tTree, vLeaf, E.eval, hS, hW, hh]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, 0, k, p, b] =
      padN 10 [3, e, 0, 0, k, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, vLeaf]
  have key := blk_val_proof P x self _ (DHyp.hP H) [3, 0] [e, 0, k, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  have hsl := selN_le e k S he
  have hin1 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [1] [selN e k S, p, b] := by
    simp [InRange, InRangeL, denRoot, den0Leaf, E.eval, hS, hW]; omega
  have hf1 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [1] [selN e k S, p, b] =
      padN 10 [1, selN e k S, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, den0Leaf]
  have href := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0])
      10 (padN 10 [3, e, 0, 0, k, p, b]) 0 [1] [selE (.v 4) (.v 1) SE, .v 5, .v 6] [1]
      [selN e k S, p, b]
      (by rw [root_loc, hf1]; simp [walk, walkL, denRoot, den0Leaf, selE_eval, E.eval, padN, hS])
      hin1 (by rw [hf1]; simp [padN, lexLt])
  rw [hf1] at href
  rw [key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, href.1])]
  simp [bv, cpy, E.eval, List.getD_eq_getElem?_getD, href.2]
theorem vs_val (e l k p b : ℕ) (he : e < S) (hl1 : 1 ≤ l) (hl : l < h) (hk : k < 2 ^ (h - 1))
    (hp : p < 2) (hb : b < W) :
    val P x self (padN 10 [3, e, l, 0, k, p, b]) =
      val P x self (padN 10 [3, e, l - 1, 1, k, 1 + L, 1, 0, 8 + p, b]) := by
  have hS := DHyp.hS H
  have hW := DHyp.hW H
  have hh := DHyp.hh H
  have hL := DHyp.hL H
  have h1 := DHyp.h1 H
  have h2 : 2 ^ (h - 1) < 2 ^ h := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hin : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, l, k, p, b] := by
    simp [InRange, InRangeL, denRoot, tTree, vLeaf, E.eval, hS, hW, hh]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, l, k, p, b] =
      padN 10 [3, e, l, 0, k, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, vLeaf]
  have key := blk_val_proof P x self _ (DHyp.hP H) [3, 0] [e, l, k, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  have hW2 : 1 + L < 1 + L + 1 := by omega
  have hin1 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1]
      [e, l - 1, k, 1 + L, 1, 0, 8 + p, b] := by
    simp [InRange, InRangeL, denRoot, tTree, pdLeaf, csSum, csSumDims, hD, dotH, E.eval, hS, hW,
      hh, hL]
    and_intros <;> first | omega | exact Nat.pos_pow_of_pos _ (by norm_num) | positivity
  have hf1 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1] [e, l - 1, k, 1 + L, 1, 0, 8 + p, b] =
      padN 10 [3, e, l - 1, 1, k, 1 + L, 1, 0, 8 + p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, pdLeaf, csSum]
  have href := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0])
      10 (padN 10 [3, e, l, 0, k, p, b]) 2 [1] (.sub (.v 2) (.c 1) :: .v 4 :: outE (hD LE) (.v 5) (.v 6))
      [3, 1] [e, l - 1, k, 1 + L, 1, 0, 8 + p, b]
      (by
        rw [hf1]
        simp [locTarget, ctxFind, pathCtx, pathCtxL, denRoot, tTree, pdLeaf, csSum, walk, walkL, outE,
          hD, dotH, E.eval, padN, hL, List.range_succ])
      hin1 (by rw [hf1]; simp [padN, lexLt]; omega)
  rw [hf1] at href
  have hl0 : ¬ l < 1 := by omega
  rw [key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, hl0, hh, hk, href.1])]
  simp [bv, cpy, E.eval, List.getD_eq_getElem?_getD, hl0, hh, hk, href.2]
theorem pd_val (e l k : ℕ) (he : e < S) (hl : l < h) (hk : k < 2 ^ (h - 1)) :
    (csv (fun p b => val P x self (padN 10 [3, e, l, 1, k, 1 + L, 1, 0, 8 + p, b])) W : ℤ) ≡
      (csv (fun p b => val P x self (padN 10 [3, e, l, 0, 2 * k, p, b])) W : ℤ) *
      (csv (fun p b => val P x self (padN 10 [3, e, l, 0, 2 * k + 1, p, b])) W : ℤ) [ZMOD 2 ^ W] := by
  have hS := DHyp.hS H
  have hW := DHyp.hW H
  have hh := DHyp.hh H
  have hL := DHyp.hL H
  have h1 := DHyp.h1 H
  have hWL := DHyp.hWL H
  have h2 : 2 * k + 1 < 2 ^ h := by
    have : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hc : coords (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1] [e, l, k] = some [3, e, l, 1, k] := by
    simp [coords, coordsL, denRoot, tTree, pdLeaf, csSum]
  have ht : ldepth (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1] = 5 := by
    simp [ldepth, ldepthL, denRoot, tTree, pdLeaf, csSum]
  have hin : ∀ dq, List.Forall₂ (· < ·) dq ((csSumDims (hD LE) WE).map (E.eval x.length [])) →
      InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1] ([e, l, k] ++ dq) := by
    intro dq hdq
    simp only [InRange, InRangeL, denRoot, tTree, pdLeaf, csSum, List.cons_append, List.nil_append]
    refine ⟨by rw [hS]; exact he, by rw [hh]; exact hl, by simp [E.eval, hh]; exact hk, hdq⟩
  have env := leafEnv_of P x.length self _ (DHyp.hP H) [3, 1] [e, l, k] [3, e, l, 1, k] _ _ rfl hc
    (by rw [ht]; rfl) hin
  rw [rank_den, ht] at env
  have key := csDot_val P x self _ 10 5 [3, e, l, 1, k] (.c 0) LE WE _ _ _ 0 L W
    (fun _ => rfl) hL hW hWL env
    (fun _ p j => val P x self (padN 10 [3, e, l, 0, 2 * k, p, j]))
    (fun _ q j => val P x self (padN 10 [3, e, l, 0, 2 * k + 1, q, j])) (fun _ => true)
    (by intro s kk p b _ _ _ _; simp [E.eval])
    (by
      intro s kk p b hs hkk hp hb hj _
      have hjW : kk % 2 ^ L < W := by omega
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0] [e, l, 2 * k, p, kk % 2 ^ L] =
          padN 10 [3, e, l, 0, 2 * k, p, kk % 2 ^ L] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, vLeaf]
      have hin0 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0]
          [e, l, 2 * k, p, kk % 2 ^ L] := by
        simp [InRange, InRangeL, denRoot, tTree, vLeaf, E.eval, hS, hW, hh]; omega
      have := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1])
        10 (lv0 10 [3, e, l, 1, k] s kk p b) 3 [0] [.mul (.c 2) (.v 4), .c p, dotJ LE (.v 7)]
        [3, 0] [e, l, 2 * k, p, kk % 2 ^ L]
        (by
          rw [hf0]
          simp [locTarget, ctxFind, pathCtx, pathCtxL, denRoot, tTree, vLeaf, walk, walkL, lv0,
            dotJ, E.eval, padN, hL, List.range_succ])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact this)
    (by
      intro s kk p b hs hkk hp hb hj _
      have hq : kk / 2 ^ L % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hjW : b - kk % 2 ^ L < W := by omega
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0]
          [e, l, 2 * k + 1, kk / 2 ^ L % 2, b - kk % 2 ^ L] =
          padN 10 [3, e, l, 0, 2 * k + 1, kk / 2 ^ L % 2, b - kk % 2 ^ L] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, vLeaf]
      have hin0 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [3, 0]
          [e, l, 2 * k + 1, kk / 2 ^ L % 2, b - kk % 2 ^ L] := by
        simp [InRange, InRangeL, denRoot, tTree, vLeaf, E.eval, hS, hW, hh]; omega
      have := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1])
        10 (lv0 10 [3, e, l, 1, k] s kk p b) 3 [0]
        [.add (.mul (.c 2) (.v 4)) (.c 1), dotQ LE (.v 7), .sub (.v 9) (dotJ LE (.v 7))]
        [3, 0] [e, l, 2 * k + 1, kk / 2 ^ L % 2, b - kk % 2 ^ L]
        (by
          rw [hf0]
          simp [locTarget, ctxFind, pathCtx, pathCtxL, denRoot, tTree, vLeaf, walk, walkL, lv0,
            dotJ, dotQ, E.eval, padN, hL, List.range_succ])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact this)
  have hfun : (fun p b => val P x self (padN 10 ([3, e, l, 1, k] ++ csSumOut (0 + 1 + L) p b))) =
      (fun p b => val P x self (padN 10 [3, e, l, 1, k, 1 + L, 1, 0, 8 + p, b])) := by
    funext p b; simp [csSumOut]
  rw [hfun] at key
  simpa using key
theorem den0_csv (j : ℕ) (hj : j ≤ S) :
    (csv (fun p b => val P x self (padN 10 [1, j, p, b])) W : ℤ) ≡ (d0v S rlv dnv j : ℤ)
      [ZMOD 2 ^ W] := by
  rw [csv_congr _ (fun p b => (p == 0 && (d0v S rlv dnv j).testBit b)) W
    (fun p hp b hb => den0_val H j p b hj hp hb), csv_bits]
  exact modW _ _
theorem mag0_csv (e : ℕ) (he : e < S) :
    (csv (fun p b => val P x self (padN 10 [2, e, p, b])) W : ℤ) ≡ (mpr rlv mgv e : ℤ)
      [ZMOD 2 ^ W] := by
  rw [csv_congr _ (fun p b => (p == 0 && (mpr rlv mgv e).testBit b)) W
    (fun p hp b hb => mag0_val H e p b he hp hb), csv_bits]
  exact modW _ _
theorem vprod (e : ℕ) (he : e < S) : ∀ l, l < h → ∀ k < 2 ^ (h - l),
    (csv (fun p b => val P x self (padN 10 [3, e, l, 0, k, p, b])) W : ℤ) ≡
      ∏ j ∈ Finset.range (2 ^ l), ((d0v S rlv dnv (selN e (k * 2 ^ l + j) S) : ℕ) : ℤ)
      [ZMOD 2 ^ W] := by
  intro l
  induction l with
  | zero =>
    intro _ k hk
    rw [csv_congr _ (fun p b => val P x self (padN 10 [1, selN e k S, p, b])) W
      (fun p hp b hb => v0_val H e k p b he (by simpa using hk) hp hb)]
    simpa using den0_csv H (selN e k S) (selN_le e k S he)
  | succ l ih =>
    intro hl k hk
    have hk1 : k < 2 ^ (h - 1) :=
      lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2k : 2 * k + 1 < 2 ^ (h - l) := by
      have : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by rw [← pow_succ']; congr 1; omega
      omega
    rw [csv_congr _ (fun p b => val P x self (padN 10 [3, e, l, 1, k, 1 + L, 1, 0, 8 + p, b])) W
      (fun p hp b hb => by
        have := vs_val H e (l + 1) k p b he (by omega) hl hk1 hp hb
        simpa using this)]
    refine (pd_val H e l k he (by omega) hk1).trans ?_
    refine ((ih (by omega) (2 * k) (by omega)).mul (ih (by omega) (2 * k + 1) h2k)).trans ?_
    rw [pow_succ, mul_two, Finset.prod_range_add]
    have e1 : ∀ j, 2 * k * 2 ^ l + j = k * (2 ^ l + 2 ^ l) + j := fun j => by ring
    have e2 : ∀ j, (2 * k + 1) * 2 ^ l + j = k * (2 ^ l + 2 ^ l) + (2 ^ l + j) := fun j => by ring
    simp only [e1, e2]; exact Int.ModEq.refl _
theorem excl_val (e : ℕ) (he : e < S) :
    (csv (fun p b => val P x self (padN 10 [3, e, h - 1, 1, 0, 1 + L, 1, 0, 8 + p, b])) W : ℤ) ≡
      ∏ j ∈ (Finset.range S).erase e, ((dpr rlv dnv j : ℕ) : ℤ) [ZMOD 2 ^ W] := by
  have h1 := DHyp.h1 H
  refine (pd_val H e (h - 1) 0 he (by omega) (pow_pos (by norm_num) _)).trans ?_
  have hh1 : h - (h - 1) = 1 := by omega
  refine ((vprod H e he (h - 1) (by omega) 0 (by rw [hh1]; norm_num)).mul
    (vprod H e he (h - 1) (by omega) 1 (by rw [hh1]; norm_num))).trans ?_
  rw [← fV_prod S h e rlv dnv he (DHyp.hSh H)]
  have : 2 ^ h = 2 ^ (h - 1) + 2 ^ (h - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
  rw [this, Finset.prod_range_add]
  simp
theorem q_val (e : ℕ) (he : e < S) :
    (csv (fun p b => val P x self (padN 10 [4, e, 1 + L, 1, 0, 8 + p, b])) W : ℤ) ≡
      (csv (fun p b => val P x self (padN 10 [2, e, p, b])) W : ℤ) *
      (csv (fun p b => val P x self (padN 10 [3, e, h - 1, 1, 0, 1 + L, 1, 0, 8 + p, b])) W : ℤ)
      [ZMOD 2 ^ W] := by
  have hS := DHyp.hS H
  have hW := DHyp.hW H
  have hh := DHyp.hh H
  have hL := DHyp.hL H
  have h1 := DHyp.h1 H
  have hWL := DHyp.hWL H
  have hc : coords (denRoot SE hE WE LE NbE rl sg mg dn) [4] [e] = some [4, e] := by
    simp [coords, coordsL, denRoot, qLeaf, csSum]
  have ht : ldepth (denRoot SE hE WE LE NbE rl sg mg dn) [4] = 2 := by
    simp [ldepth, ldepthL, denRoot, qLeaf, csSum]
  have hin : ∀ dq, List.Forall₂ (· < ·) dq ((csSumDims (hD LE) WE).map (E.eval x.length [])) →
      InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [4] ([e] ++ dq) := by
    intro dq hdq
    simp only [InRange, InRangeL, denRoot, qLeaf, csSum, List.cons_append, List.nil_append]
    exact ⟨by rw [hS]; exact he, hdq⟩
  have env := leafEnv_of P x.length self _ (DHyp.hP H) [4] [e] [4, e] _ _ rfl hc
    (by rw [ht]; rfl) hin
  rw [rank_den, ht] at env
  have key := csDot_val P x self _ 10 2 [4, e] (.c 0) LE WE _ _ _ 0 L W
    (fun _ => rfl) hL hW hWL env
    (fun _ p j => val P x self (padN 10 [2, e, p, j]))
    (fun _ q j => val P x self (padN 10 [3, e, h - 1, 1, 0, 1 + L, 1, 0, 8 + q, j])) (fun _ => true)
    (by intro s kk p b _ _ _ _; simp [E.eval])
    (by
      intro s kk p b hs hkk hp hb hj _
      have hjW : kk % 2 ^ L < W := by omega
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [2] [e, p, kk % 2 ^ L] =
          padN 10 [2, e, p, kk % 2 ^ L] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, mag0Leaf]
      have hin0 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [2] [e, p, kk % 2 ^ L] := by
        simp [InRange, InRangeL, denRoot, mag0Leaf, E.eval, hS, hW]; omega
      have := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [4])
        10 (lv0 10 [4, e] s kk p b) 0 [2] [.v 1, .c p, dotJ LE (.v 4)]
        [2] [e, p, kk % 2 ^ L]
        (by
          rw [root_loc, hf0]
          simp [denRoot, mag0Leaf, walk, walkL, lv0, dotJ, E.eval, padN, hL])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact this)
    (by
      intro s kk p b hs hkk hp hb hj _
      have hq : kk / 2 ^ L % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hjW : b - kk % 2 ^ L < W := by omega
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1]
          [e, h - 1, 0, 1 + L, 1, 0, 8 + kk / 2 ^ L % 2, b - kk % 2 ^ L] =
          padN 10 [3, e, h - 1, 1, 0, 1 + L, 1, 0, 8 + kk / 2 ^ L % 2, b - kk % 2 ^ L] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, tTree, pdLeaf, csSum]
      have hin0 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [3, 1]
          [e, h - 1, 0, 1 + L, 1, 0, 8 + kk / 2 ^ L % 2, b - kk % 2 ^ L] := by
        simp [InRange, InRangeL, denRoot, tTree, pdLeaf, csSum, csSumDims, hD, dotH, E.eval, hS, hW,
          hh, hL]
        and_intros <;> first | omega | positivity
      have := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [4])
        10 (lv0 10 [4, e] s kk p b) 0 [3, 1]
        (.v 1 :: .sub hE (.c 1) :: .c 0 :: outE (hD LE) (dotQ LE (.v 4)) (.sub (.v 6) (dotJ LE (.v 4))))
        [3, 1] [e, h - 1, 0, 1 + L, 1, 0, 8 + kk / 2 ^ L % 2, b - kk % 2 ^ L]
        (by
          rw [root_loc, hf0]
          simp [denRoot, tTree, pdLeaf, csSum, walk, walkL, lv0, outE, hD, dotH, dotJ, dotQ, E.eval,
            padN, hL, hh])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact this)
  have hfun : (fun p b => val P x self (padN 10 ([4, e] ++ csSumOut (0 + 1 + L) p b))) =
      (fun p b => val P x self (padN 10 [4, e, 1 + L, 1, 0, 8 + p, b])) := by
    funext p b; simp [csSumOut]
  rw [hfun] at key
  simpa using key
theorem nq_val (e : ℕ) (he : e < S) :
    (csv (fun p b => val P x self (padN 10 [5, e, 1, 1, 0, 8 + p, b])) W : ℤ) ≡
      -(csv (fun p b => val P x self (padN 10 [4, e, 1 + L, 1, 0, 8 + p, b])) W : ℤ)
      [ZMOD 2 ^ W] := by
  have hS := DHyp.hS H
  have hW := DHyp.hW H
  have hL := DHyp.hL H
  have hc : coords (denRoot SE hE WE LE NbE rl sg mg dn) [5] [e] = some [5, e] := by
    simp [coords, coordsL, denRoot, nqLeaf, csSum]
  have ht : ldepth (denRoot SE hE WE LE NbE rl sg mg dn) [5] = 2 := by
    simp [ldepth, ldepthL, denRoot, nqLeaf, csSum]
  have hin : ∀ dq, List.Forall₂ (· < ·) dq ((csSumDims (.c 1) WE).map (E.eval x.length [])) →
      InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [5] ([e] ++ dq) := by
    intro dq hdq
    simp only [InRange, InRangeL, denRoot, nqLeaf, csSum, List.cons_append, List.nil_append]
    exact ⟨by rw [hS]; exact he, hdq⟩
  have env := leafEnv_of P x.length self _ (DHyp.hP H) [5] [e] [5, e] _ _ rfl hc
    (by rw [ht]; rfl) hin
  rw [rank_den, ht] at env
  have key := csNeg_val P x self _ 10 2 [5, e] WE _ W hW env
    (fun p b => val P x self (padN 10 [4, e, 1 + L, 1, 0, 8 + p, b]))
    (by
      intro s p b hs hp hb
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [4] [e, 1 + L, 1, 0, 8 + p, b] =
          padN 10 [4, e, 1 + L, 1, 0, 8 + p, b] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, qLeaf, csSum]
      have hin0 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [4]
          [e, 1 + L, 1, 0, 8 + p, b] := by
        simp [InRange, InRangeL, denRoot, qLeaf, csSum, csSumDims, hD, dotH, E.eval, hS, hW, hL]
        and_intros <;> first | omega | positivity
      have := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [5])
        10 (lv0 10 [5, e] s 0 p b) 0 [4] (.v 1 :: outE (hD LE) (.c p) (.v (2 + 4)))
        [4] [e, 1 + L, 1, 0, 8 + p, b]
        (by
          rw [root_loc, hf0]
          simp [denRoot, qLeaf, csSum, walk, walkL, lv0, outE, hD, dotH, E.eval, padN, hL])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact this)
  have hfun : (fun p b => val P x self (padN 10 ([5, e] ++ csSumOut 1 p b))) =
      (fun p b => val P x self (padN 10 [5, e, 1, 1, 0, 8 + p, b])) := by
    funext p b; simp [csSumOut]
  rw [hfun] at key
  exact key
theorem qq_val (e k p b : ℕ) (he : e < S) (hk : k < 2) (hp : p < 2) (hb : b < W) :
    val P x self (padN 10 [6, e, k, p, b]) =
      if k = 0 then val P x self (padN 10 [4, e, 1 + L, 1, 0, 8 + p, b])
      else val P x self (padN 10 [5, e, 1, 1, 0, 8 + p, b]) := by
  have hS := DHyp.hS H
  have hW := DHyp.hW H
  have hL := DHyp.hL H
  have hin : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [6] [e, k, p, b] := by
    simp [InRange, InRangeL, denRoot, qqLeaf, E.eval, hS, hW]; omega
  have hf : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [6] [e, k, p, b] = padN 10 [6, e, k, p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, qqLeaf]
  have key := blk_val_proof P x self _ (DHyp.hP H) [6] [e, k, p, b] hin _ _ rfl
  rw [hf, rank_den] at key
  have hf4 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [4] [e, 1 + L, 1, 0, 8 + p, b] =
      padN 10 [4, e, 1 + L, 1, 0, 8 + p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, qLeaf, csSum]
  have hin4 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [4] [e, 1 + L, 1, 0, 8 + p, b] := by
    simp [InRange, InRangeL, denRoot, qLeaf, csSum, csSumDims, hD, dotH, E.eval, hS, hW, hL]
    and_intros <;> first | omega | positivity
  have hf5 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [5] [e, 1, 1, 0, 8 + p, b] =
      padN 10 [5, e, 1, 1, 0, 8 + p, b] := by
    simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, nqLeaf, csSum]
  have hin5 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [5] [e, 1, 1, 0, 8 + p, b] := by
    simp [InRange, InRangeL, denRoot, nqLeaf, csSum, csSumDims, E.eval, hS, hW]
    omega
  have r4 := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [6])
    10 (padN 10 [6, e, k, p, b]) 0 [4] (.v 1 :: outE (hD LE) (.v 3) (.v 4)) [4] [e, 1 + L, 1, 0, 8 + p, b]
    (by rw [root_loc, hf4]; simp [denRoot, qLeaf, csSum, walk, walkL, outE, hD, dotH, E.eval, padN, hL])
    hin4 (by rw [hf4]; simp [padN, lexLt])
  have r5 := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [6])
    10 (padN 10 [6, e, k, p, b]) 0 [5] (.v 1 :: outE (.c 1) (.v 3) (.v 4)) [5] [e, 1, 1, 0, 8 + p, b]
    (by rw [root_loc, hf5]; simp [denRoot, nqLeaf, csSum, walk, walkL, outE, E.eval, padN])
    hin5 (by rw [hf5]; simp [padN, lexLt])
  rw [hf4] at r4; rw [hf5] at r5
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, r4.1])]
    simp [bv, cpy, E.eval, List.getD_eq_getElem?_getD, r4.2]
  · rw [key (by simp [BOk, cpy, E.eval, List.getD_eq_getElem?_getD, r5.1])]
    simp [bv, cpy, E.eval, List.getD_eq_getElem?_getD, r5.2]
theorem bi_val (e : ℕ) (he : e < S) :
    (csv (fun p b => val P x self (denOut e p b)) W : ℤ) ≡
      (if sgv e then 0 else (csv (fun p b => val P x self (padN 10 [4, e, 1 + L, 1, 0, 8 + p, b])) W : ℤ))
      + (if sgv e then (csv (fun p b => val P x self (padN 10 [5, e, 1, 1, 0, 8 + p, b])) W : ℤ) else 0)
      [ZMOD 2 ^ W] := by
  have hS := DHyp.hS H
  have hW := DHyp.hW H
  have hc : coords (denRoot SE hE WE LE NbE rl sg mg dn) [7] [e] = some [7, e] := by
    simp [coords, coordsL, denRoot, biLeaf, csSum]
  have ht : ldepth (denRoot SE hE WE LE NbE rl sg mg dn) [7] = 2 := by
    simp [ldepth, ldepthL, denRoot, biLeaf, csSum]
  have hin : ∀ dq, List.Forall₂ (· < ·) dq ((csSumDims (.c 1) WE).map (E.eval x.length [])) →
      InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [7] ([e] ++ dq) := by
    intro dq hdq
    simp only [InRange, InRangeL, denRoot, biLeaf, csSum, List.cons_append, List.nil_append]
    exact ⟨by rw [hS]; exact he, hdq⟩
  have env := leafEnv_of P x.length self _ (DHyp.hP H) [7] [e] [7, e] _ _ rfl hc
    (by rw [ht]; rfl) hin
  rw [rank_den, ht] at env
  have key := csSel_val P x self _ 10 2 [7, e] (.c 1) WE _ _ _ 1 W (fun _ => rfl) hW env
    (fun k => if k = 0 then !sgv e else sgv e)
    (fun k p b => val P x self (padN 10 [6, e, k, p, b])) (fun _ => true)
    (by intro s k p b _ _ _ _; simp [E.eval])
    (by
      intro s k p b hs hk hp hb _
      have hk2 : k < 2 := by simpa using hk
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, k + 1] = padN 10 [0, e, k + 1] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, auxLeaf]
      have hin0 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [0] [e, k + 1] := by
        simp [InRange, InRangeL, denRoot, auxLeaf, E.eval, hS]; omega
      have := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [7])
        10 (lv0 10 [7, e] s k p b) 0 [0] [.v 1, .add (.v (2 + 2)) (.c 1)] [0] [e, k + 1]
        (by rw [root_loc, hf0]; simp [denRoot, auxLeaf, walk, walkL, lv0, E.eval, padN])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0, aux_val H e (k + 1) he (by omega)] at this
      refine ⟨this.1, ?_⟩
      rw [this.2]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp)
    (by
      intro s k p b hs hk hp hb _
      have hk2 : k < 2 := by simpa using hk
      have hf0 : fidx (denRoot SE hE WE LE NbE rl sg mg dn) [6] [e, k, p, b] = padN 10 [6, e, k, p, b] := by
        simp only [fidx]; rw [rank_den]; simp [coords, coordsL, denRoot, qqLeaf]
      have hin0 : InRange x.length (denRoot SE hE WE LE NbE rl sg mg dn) [6] [e, k, p, b] := by
        simp [InRange, InRangeL, denRoot, qqLeaf, E.eval, hS, hW]; omega
      have := dn_loc_ok P x self _ (DHyp.hP H) (pathCtx 0 (denRoot SE hE WE LE NbE rl sg mg dn) [7])
        10 (lv0 10 [7, e] s k p b) 0 [6] [.v 1, .v (2 + 2), .c p, .v (2 + 4)] [6] [e, k, p, b]
        (by rw [root_loc, hf0]; simp [denRoot, qqLeaf, walk, walkL, lv0, E.eval, padN])
        hin0 (by rw [hf0]; simp [lv0, padN, lexLt])
      rw [hf0] at this
      exact this)
  have hfun : (fun p b => val P x self (padN 10 ([7, e] ++ csSumOut 1 p b))) =
      (fun p b => val P x self (denOut e p b)) := by
    funext p b; simp [csSumOut, denOut]
  rw [hfun] at key
  refine key.trans ?_
  have hq0 := csv_congr (fun p b => val P x self (padN 10 [6, e, 0, p, b]))
    (fun p b => val P x self (padN 10 [4, e, 1 + L, 1, 0, 8 + p, b])) W
    (fun p hp b hb => by rw [qq_val H e 0 p b he (by norm_num) hp hb]; simp)
  have hq1 := csv_congr (fun p b => val P x self (padN 10 [6, e, 1, p, b]))
    (fun p b => val P x self (padN 10 [5, e, 1, 1, 0, 8 + p, b])) W
    (fun p hp b hb => by rw [qq_val H e 1 p b he (by norm_num) hp hb]; simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_one, zero_add, Bool.true_and]
  rw [hq0, hq1]
  cases sgv e <;> simp
theorem den_val_main (e : ℕ) (he : e < S) :
    (csv (fun p b => val P x self (denOut e p b)) W : ℤ) ≡ denTarget S rlv sgv mgv dnv e
      [ZMOD 2 ^ W] := by
  have hQ := (q_val H e he).trans ((mag0_csv H e he).mul (excl_val H e he))
  have hNQ := (nq_val H e he).trans hQ.neg
  refine (bi_val H e he).trans ?_
  unfold denTarget mpr at *
  cases hs : sgv e <;> cases hr : rlv e <;> simp only [hr, if_true, if_false] at hQ hNQ ⊢
  · simpa [dpr, Nat.cast_ite] using hQ
  · simpa [dpr, Nat.cast_ite] using hQ
  · simpa [dpr, Nat.cast_ite] using hNQ
  · simpa [dpr, Nat.cast_ite, neg_mul] using hNQ
end V
theorem dbt_div (N i u v : ℕ) (hu : u < N) (hv : v < N) :
    (i * (N * N) + u * N + v) / (N * N) = i := by
  have h1 : u * N + v < N * N := by nlinarith
  have hN : 0 < N * N := by nlinarith
  rw [add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt h1, zero_add]
theorem dbt_mid (N i u v : ℕ) (hu : u < N) (hv : v < N) :
    (i * (N * N) + u * N + v) / N % N = u := by
  have hN : 0 < N := by omega
  have : i * (N * N) + u * N + v = v + (i * N + u) * N := by ring
  rw [this, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hv, zero_add]
  rw [show i * N + u = u + N * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
theorem dbt_mod (N i u v : ℕ) (hv : v < N) :
    (i * (N * N) + u * N + v) % N = v := by
  have : i * (N * N) + u * N + v = v + (i * N + u) * N := by ring
  rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
theorem dbt_recon (N e : ℕ) : e / (N * N) * (N * N) + e / N % N * N + e % N = e := by
  have h1 := Nat.div_add_mod e (N * N)
  have h2 : e % (N * N) = e % N + N * (e / N % N) := Nat.mod_mul
  nlinarith [h1, h2]
theorem dbt_lt (N i u v : ℕ) (hi : i < N) (hu : u < N) (hv : v < N) :
    i * (N * N) + u * N + v < N * N * N := by nlinarith
theorem dbt_prod {n m : ℕ} (B : Fin m → QMatrix n) (N : ℕ) (hm : m ≤ N) (hn : n ≤ N) :
    ∏ j ∈ Finset.range (N * N * N), (if slotReal m n N j then (slotEnt B N j).den else 1)
      = Z.denProd B := by
  rw [← Finset.prod_filter]
  have hD : Z.denProd B = ∏ t : Fin m × Fin n × Fin n, (B t.1 t.2.1 t.2.2).den := by
    simp [Z.denProd, Fintype.prod_prod_type]
  rw [hD]
  symm
  refine Finset.prod_bij' (fun t _ => t.1.1 * (N * N) + t.2.1.1 * N + t.2.2.1)
    (fun e he => (⟨e / (N * N), by simp [slotReal] at he; exact he.2.1⟩,
      ⟨e / N % N, by simp [slotReal] at he; exact he.2.2.1⟩,
      ⟨e % N, by simp [slotReal] at he; exact he.2.2.2⟩)) ?_ ?_ ?_ ?_ ?_
  · intro t _
    have hu : t.2.1.1 < N := by omega
    have hv : t.2.2.1 < N := by omega
    simp only [Finset.mem_filter, Finset.mem_range, slotReal, decide_eq_true_eq]
    rw [dbt_div N _ _ _ hu hv, dbt_mid N _ _ _ hu hv, dbt_mod N _ _ _ hv]
    exact ⟨dbt_lt N _ _ _ (by omega) hu hv, t.1.2, t.2.1.2, t.2.2.2⟩
  · intro e _; simp
  · intro t _
    have hu : t.2.1.1 < N := by omega
    have hv : t.2.2.1 < N := by omega
    ext <;> simp [dbt_div N _ _ _ hu hv, dbt_mid N _ _ _ hu hv, dbt_mod N _ _ _ hv]
  · intro e _; simp [dbt_recon]
  · intro t _
    have hu : t.2.1.1 < N := by omega
    have hv : t.2.2.1 < N := by omega
    simp only [slotEnt, dbt_div N _ _ _ hu hv, dbt_mid N _ _ _ hu hv, dbt_mod N _ _ _ hv]
    rw [dif_pos ⟨t.1.2, t.2.1.2, t.2.2.2⟩]
theorem den_bint_proof {n m : ℕ} (B : Fin m → QMatrix n) (N : ℕ) (hm : m ≤ N) (hn : n ≤ N)
    (i : Fin m) (u v : Fin n) :
    denTarget (N * N * N) (slotReal m n N) (fun e => decide ((slotEnt B N e).num < 0))
      (fun e => (slotEnt B N e).num.natAbs) (fun e => (slotEnt B N e).den)
      (i.1 * (N * N) + u.1 * N + v.1) = Z.Bint B i u v := by
  have hu : u.1 < N := by omega
  have hv : v.1 < N := by omega
  have hr : slotReal m n N (i.1 * (N * N) + u.1 * N + v.1) = true := by
    simp only [slotReal, dbt_div N _ _ _ hu hv, dbt_mid N _ _ _ hu hv, dbt_mod N _ _ _ hv]
    simp
  have hent : slotEnt B N (i.1 * (N * N) + u.1 * N + v.1) = B i u v := by
    simp only [slotEnt, dbt_div N _ _ _ hu hv, dbt_mid N _ _ _ hu hv, dbt_mod N _ _ _ hv]
    rw [dif_pos ⟨i.2, u.2, v.2⟩]
  set e := i.1 * (N * N) + u.1 * N + v.1 with he
  have heS : e < N * N * N := dbt_lt N _ _ _ (by omega) hu hv
  have hprod := dbt_prod B N hm hn
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 heS)] at hprod
  rw [hr, if_pos rfl, hent] at hprod
  have hden : 0 < (B i u v).den := (B i u v).den_pos
  have hq : Z.denProd B / (B i u v).den =
      ∏ j ∈ (Finset.range (N * N * N)).erase e,
        (if slotReal m n N j then (slotEnt B N j).den else 1) := by
    rw [← hprod, Nat.mul_div_cancel_left _ hden]
  unfold denTarget Z.Bint
  simp only [hr, hent, if_true]
  rw [hq]
  push_cast
  have hs : ∀ z : ℤ, (if decide (z < 0) = true then -1 else 1) * |z| = z := by
    intro z
    by_cases h : z < 0
    · rw [abs_of_neg h]; simp [h]
    · rw [abs_of_nonneg (not_lt.1 h)]; simp [h]
  rw [hs]
end Den
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Den
open Blk CS
theorem den_bint {n m : ℕ} (B : Fin m → QMatrix n) (N : ℕ) (hm : m ≤ N) (hn : n ≤ N)
    (i : Fin m) (u v : Fin n) :
    denTarget (N * N * N) (slotReal m n N) (fun e => decide ((slotEnt B N e).num < 0))
      (fun e => (slotEnt B N e).num.natAbs) (fun e => (slotEnt B N e).den)
      (i.1 * (N * N) + u.1 * N + v.1) = Z.Bint B i u v  :=
  @CommutativeRankNC.Approximation.UC.Den.den_bint_proof n m B N hm hn i u v
end CommutativeRankNC.Approximation.UC.Den
end


