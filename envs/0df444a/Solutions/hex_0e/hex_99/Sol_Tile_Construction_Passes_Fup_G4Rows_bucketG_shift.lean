-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.G4Rows.bucketG_shift
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:30:19.69151+00:00
-- url     : https://prove2.me/submissions/d1b1cf26-5e5e-4078-ace8-2c969481b7b8

import Definitions.hex_1a.hex_f4.Def_Tile_Construction_Passes_Fup_G4Rows
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_map_opt {α β : Type} (f : α → β) (L : List (Option α)) (i : ℕ) :
    (L.map (Option.map f)).getD i none = (L.getD i none).map f := by
  rw [getD_eq', getD_eq', List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some a => rfl

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

/-- Entry `n i + r` of a `flatMap` of lists of length `n` is entry `r` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ (L : List α) (i r : ℕ), r < n → (L.flatMap f)[n * i + r]? = L[i]?.bind fun a => (f a)[r]?
  | [], _, _, _ => by simp
  | a :: L, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by
          rw [hf, Nat.mul_zero, Nat.zero_add]; exact hr)]
      simp
  | a :: L, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.left_distrib]; omega), hf,
        show n * (i + 1) + r - n = n * i + r by rw [Nat.left_distrib]; omega,
        getElem?_flatMap_const n f hf L i r hr]
      simp

theorem finRange9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

theorem finRange9_get : ∀ (j : ℕ) (hj : j < 9), (List.finRange 9)[j]? = some ⟨j, hj⟩
  | 0, _ => by rw [finRange9]; rfl
  | 1, _ => by rw [finRange9]; rfl
  | 2, _ => by rw [finRange9]; rfl
  | 3, _ => by rw [finRange9]; rfl
  | 4, _ => by rw [finRange9]; rfl
  | 5, _ => by rw [finRange9]; rfl
  | 6, _ => by rw [finRange9]; rfl
  | 7, _ => by rw [finRange9]; rfl
  | 8, _ => by rw [finRange9]; rfl
  | _ + 9, h => absurd h (by omega)

/-- Row `876 j + r` of the FUP rows is template `r` in pass `j`. -/
theorem fupRows_get (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    fupRows[876 * j + r]? = (templates0[r]?).map fun t => t.map (Option.map (passLab ⟨j, hj⟩)) := by
  rw [fupRows_eq, getElem?_flatMap_const 876 passBlock passBlock_length (List.finRange 9) j r hr,
    finRange9_get j hj, Option.bind_some]
  unfold passBlock
  rw [List.getElem?_map]

theorem stockRowsT_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    stockRowsT.getD (876 * j + r) [] = (templates0.getD r []).map
        (Option.map (passLab ⟨j, hj⟩)) := by
  have hlt : 876 * j + r < fupRows.length := by rw [fupRows_length]; omega
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  rw [getD_eq' stockRowsT, getD_eq' templates0, stockRowsT_def, List.getElem?_append_left hlt,
    fupRows_get j hj r hr, List.getElem?_eq_getElem hr'] <;> rfl

theorem stockRowsT_fan (k : ℕ) :
    stockRowsT.getD (7884 + k) [] = [fanRowT .even, fanRowT .odd].getD k [] := by
  have hle : fupRows.length ≤ 7884 + k := by rw [fupRows_length]; omega
  rw [getD_eq' stockRowsT, getD_eq' [fanRowT .even, fanRowT .odd], stockRowsT_def,
    List.getElem?_append_right hle, fupRows_length, Nat.add_sub_cancel_left]

/-- **The labels of a pass row**: pass `j` of the template's labels. -/
theorem labG_pass (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    labG (876 * j + r) i = (tlab r i).map (passLab ⟨j, hj⟩) := by
  unfold labG faceAt tlab
  rw [stockRowsT_pass j hj r hr, getD_map_opt]

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

theorem nextLab_lt (j : ℕ) (hj : j < 8) (p : Parity) :
    nextLab ⟨j, by omega⟩ p = .pass ⟨j + 1, by omega⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (show j + 1 < 9 by omega) h

theorem nextLab_zero (p : Parity) : nextLab 0 p = .pass ⟨1, by decide⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (by decide) h

theorem nextLab_last (p : Parity) : nextLab ⟨8, by decide⟩ p = .fan p.flip := by
  unfold nextLab
  split
  · rename_i h
    exact absurd h (by decide)
  · rfl

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem K_nonlaunch (x : FLab) (hl : isLaunch x = false) : enc (passLab 0 x) = enc0 x := by
  rw [passLab_of 0 x hl]
  show 876 * (0 : Fin 9).val + enc0 x = enc0 x
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  omega

theorem K_launch (p : Parity) (k : RouteKey) :
    enc (passLab 0 (.inr (p, k, .launch))) = 876 + enc0 (luLab p.flip) := by
  show enc (nextLab 0 p) = 876 + enc0 (luLab p.flip)
  rw [nextLab_zero]
  show 876 * 1 + enc0 (luLab p.flip) = 876 + enc0 (luLab p.flip)
  omega

/-- **The pass-`0` code of a face**: blank, a non-launch label (`enc0 x + 1 ≤ 876`), or a launch,
which carries pass `1`'s LU code (`877 + enc0 (luLab p.flip)`). -/
theorem c0_cases (r i : ℕ) (hr : r < 876) :
    (tlab r i = none ∧ c0 r i = 0) ∨
    (∃ x, tlab r i = some x ∧ isLaunch x = false ∧ c0 r i = enc0 x + 1 ∧ enc0 x < 876) ∨
    (∃ (p : Parity) (k : RouteKey), tlab r i = some (.inr (p, k, .launch)) ∧
      c0 r i = 877 + enc0 (luLab p.flip)) := by
  cases ht : tlab r i with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold c0
    rw [ht] <;> rfl
  | some x =>
    right
    cases hl : isLaunch x with
    | false =>
      left
      have hs := enc0_spec x (tlab_occ r i hr x ht) hl
      refine ⟨x, rfl, hl, ?_, hs.1⟩
      unfold c0
      rw [ht]
      show enc (passLab 0 x) + 1 = enc0 x + 1
      rw [K_nonlaunch x hl]
    | true =>
      right
      rcases x with g | ⟨p, k, l⟩
      · cases hl
      · cases l
        all_goals try (cases hl; done)
        refine ⟨p, k, rfl, ?_⟩
        unfold c0
        rw [ht]
        show enc (passLab 0 (.inr (p, k, .launch))) + 1 = 877 + enc0 (luLab p.flip)
        rw [K_launch p k]
        omega

theorem c0_le (r i : ℕ) (hr : r < 876) : c0 r i ≤ 1752 := by
  rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, -, h⟩
  · omega
  · omega
  · have := enc0_lu_lt p.flip
    omega

/-- **A pass row carries the pass-`0` code shifted by `876` per pass** (except a launch face in the
last pass). -/
theorem codeG_shift (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) (h : j < 8 ∨ c0 r i ≤ 876) :
    codeG (876 * j + r) i = if c0 r i = 0 then 0 else c0 r i + 876 * j := by
  have hL : codeG (876 * j + r) i = portCode ((tlab r i).map (passLab ⟨j, hj⟩)) := by
    unfold codeG
    rw [labG_pass j hj r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨ht, h0⟩ | ⟨x, ht, hl, h0, -⟩ | ⟨p, k, ht, h0⟩
  · rw [ht, if_pos h0] <;> rfl
  · have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (passLab ⟨j, hj⟩ x) + 1 = enc0 x + 1 + 876 * j
    rw [passLab_of ⟨j, hj⟩ x hl]
    show 876 * j + enc0 x + 1 = enc0 x + 1 + 876 * j
    omega
  · have hj8 : j < 8 := by omega
    have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (nextLab ⟨j, hj⟩ p) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    rw [nextLab_lt j hj8 p]
    show 876 * (j + 1) + enc0 (luLab p.flip) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    omega

/-- A launch face in the last pass carries FAN's launch code. -/
theorem codeG_last_launch (r i : ℕ) (hr : r < 876) (hl : 877 ≤ c0 r i) :
    7885 ≤ codeG (876 * 8 + r) i ∧ codeG (876 * 8 + r) i ≤ 7886 := by
  have hL : codeG (876 * 8 + r) i = portCode ((tlab r i).map (passLab ⟨8, by decide⟩)) := by
    unfold codeG
    rw [labG_pass 8 (by omega) r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨-, h0⟩ | ⟨x, -, -, h0, hlt⟩ | ⟨p, k, ht, -⟩
  · omega
  · omega
  · rw [ht]
    show 7885 ≤ enc (nextLab ⟨8, by decide⟩ p) + 1 ∧ enc (nextLab ⟨8, by decide⟩ p) + 1 ≤ 7886
    rw [nextLab_last p]
    cases p <;> decide

/-- FAN's launch rows carry blank faces and FAN codes only. -/
theorem fanRow_code (p : Parity) : ∀ i : ℕ,
    portCode ((fanRowT p).getD i none) = 0 ∨
      (7885 ≤ portCode ((fanRowT p).getD i none) ∧ portCode ((fanRowT p).getD i none) ≤ 7888)
  | 0 => by cases p <;> decide
  | 1 => by cases p <;> decide
  | 2 => by cases p <;> decide
  | 3 => by cases p <;> decide
  | 4 => by cases p <;> decide
  | 5 => by cases p <;> decide
  | i + 6 => by
      rw [List.getD_eq_default _ _ (show (fanRowT p).length ≤ i + 6 by show 6 ≤ i + 6; omega)]
      left
      rfl

theorem codeG_fan (k i : ℕ) (hk : k < 2) :
    codeG (7884 + k) i = 0 ∨ (7885 ≤ codeG (7884 + k) i ∧ codeG (7884 + k) i ≤ 7888) := by
  unfold codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact fanRow_code .even i
  · exact fanRow_code .odd i

/-- **A stock row's code, from its pass and template.** -/
theorem codeG_decomp (s e : ℕ) (hs : s < 7884) :
    (c0 (s % 876) e = 0 ∧ codeG s e = 0) ∨
    (c0 (s % 876) e ≠ 0 ∧ (s / 876 < 8 ∨ c0 (s % 876) e ≤ 876) ∧
      codeG s e = c0 (s % 876) e + 876 * (s / 876)) ∨
    (s / 876 = 8 ∧ 877 ≤ c0 (s % 876) e ∧ 7885 ≤ codeG s e ∧ codeG s e ≤ 7886) := by
  have hr : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : s / 876 < 9 := by omega
  have hdm : 876 * (s / 876) + s % 876 = s := Nat.div_add_mod s 876
  by_cases hc : s / 876 < 8 ∨ c0 (s % 876) e ≤ 876
  · have h := codeG_shift (s / 876) hj (s % 876) e hr hc
    rw [hdm] at h
    by_cases h0 : c0 (s % 876) e = 0
    · left
      exact ⟨h0, by rw [h, if_pos h0]⟩
    · right
      left
      exact ⟨h0, hc, by rw [h, if_neg h0]⟩
  · right
    right
    have h8 : s / 876 = 8 := by omega
    have hl : 877 ≤ c0 (s % 876) e := by omega
    have h := codeG_last_launch (s % 876) e hr hl
    rw [show 876 * 8 + s % 876 = s by omega] at h
    exact ⟨h8, hl, h.1, h.2⟩

theorem mem_bucketG (e u s : ℕ) : s ∈ bucketG e u ↔ s < 7886 ∧ codeG s e = u := by
  simp [bucketG]

theorem bucketG_sorted (e u : ℕ) : (bucketG e u).Pairwise (· < ·) := by
  unfold bucketG
  exact (List.pairwise_lt_range (n := _)).filter _

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

theorem pairwise_map_add (n : ℕ) {a : List ℕ} (h : a.Pairwise (· < ·)) :
    (a.map (· + n)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact h.imp fun hlt => Nat.add_lt_add_right hlt n

/-- A bucket of a relabelled code is the shifted bucket. -/
theorem bucket_shift {N n v w : ℕ} {code : ℕ → ℕ} {B : ℕ → List ℕ}
    (hB : ∀ u s, s ∈ B u ↔ s < N ∧ code s = u) (hinc : ∀ u, (B u).Pairwise (· < ·))
    (hfwd : ∀ s, s < N → code s = v → s + n < N ∧ code (s + n) = w)
    (hback : ∀ s, s < N → code s = w → n ≤ s ∧ code (s - n) = v) :
    B w = (B v).map (· + n) := by
  apply eq_of_mem_iff (hinc w) (pairwise_map_add n (hinc v))
  intro s
  rw [hB, List.mem_map]
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨hn, hv⟩ := hback s hs hc
    exact ⟨s - n, (hB v _).2 ⟨by omega, hv⟩, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨htN, htv⟩ := (hB v t).1 ht
    exact hfwd t htN htv

/-- **The bucket of a pass-`0` code `c` shifted `j` passes is the bucket of `c` shifted by `876
j`**, unless a pass-`0` launch face `e` carries `c + 876` (then pass `j - 1`'s launch also carries
`c + 876 j`). -/
theorem bucketG_shift_proof (j r i e : ℕ) (hj : j < 9) (hr : r < 876) (hu : c0 r i ≠ 0)
    (hju : j < 8 ∨ c0 r i ≤ 876) (hexc : ∀ r', r' < 876 → c0 r' e ≠ c0 r i + 876) :
    bucketG e (c0 r i + 876 * j) = (bucketG e (c0 r i)).map (· + 876 * j) := by
  have hu1 : c0 r i ≤ 1752 := c0_le r i hr
  apply bucket_shift (N := 7886) (code := fun s => codeG s e) (B := bucketG e)
    (fun u s => mem_bucketG e u s) (fun u => bucketG_sorted e u)
  · intro s hs hsu
    have hs' : s < 7884 := by
      refine Classical.byContradiction fun hge => ?_
      have hk := codeG_fan (s - 7884) e (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at hk
      omega
    rcases codeG_decomp s e hs' with ⟨-, hc⟩ | ⟨h0, -, hc⟩ | ⟨-, -, hc, -⟩
    · omega
    · have hle := c0_le (s % 876) e (Nat.mod_lt _ (by decide))
      have hdm := Nat.div_add_mod s 876
      refine ⟨by omega, ?_⟩
      rw [show s + 876 * j = 876 * (s / 876 + j) + s % 876 by omega,
        codeG_shift (s / 876 + j) (by omega) (s % 876) e (Nat.mod_lt _ (by decide)) (by omega),
        if_neg h0]
      omega
    · omega
  · intro s hs hsw
    have hs' : s < 7884 := by
      refine Classical.byContradiction fun hge => ?_
      have hk := codeG_fan (s - 7884) e (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at hk
      omega
    rcases codeG_decomp s e hs' with ⟨-, hc⟩ | ⟨h0, -, hc⟩ | ⟨-, -, hc, -⟩
    · omega
    · have hle := c0_le (s % 876) e (Nat.mod_lt _ (by decide))
      have hdm := Nat.div_add_mod s 876
      have hne : s / 876 + 1 ≠ j := by
        intro hj0
        exact hexc (s % 876) (Nat.mod_lt _ (by decide)) (by omega)
      refine ⟨by omega, ?_⟩
      rw [show s - 876 * j = 876 * (s / 876 - j) + s % 876 by omega,
        codeG_shift (s / 876 - j) (by omega) (s % 876) e (Nat.mod_lt _ (by decide)) (by omega),
        if_neg h0]
      omega
    · omega

end Tile.Construction.Passes.Fup.G4Rows



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.G4Rows in
open Tile.Construction.Passes.Lift.Lift1J (Parity) in
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS) in
open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT) in
open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch parityBit) in
open Tile.Construction.Passes.Fup.G4LabCensus (OccF) in
open Tile.Construction.Passes.Fup.G4Length (templates0_length) in
open Tile.Construction.Passes.Fup.PieceGenerated (TileRow) in
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey) in
theorem solution :
    ∀ (j r i e : ℕ) (hj : j < 9) (hr : r < 876) (hu : c0 r i ≠ 0)
    (hju : j < 8 ∨ c0 r i ≤ 876) (hexc : ∀ r', r' < 876 → c0 r' e ≠ c0 r i + 876),
    bucketG e (c0 r i + 876 * j) = (bucketG e (c0 r i)).map (· + 876 * j) :=
  @Tile.Construction.Passes.Fup.G4Rows.bucketG_shift_proof
end
