-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF2e.align_scanCheck
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:06:42.103492+00:00
-- url     : https://prove2.me/submissions/89b2dead-33d1-4afe-baf2-cbfad739ca88

import Definitions.hex_21.hex_bd.Def_Tile_Construction_Select_BF1oGenerated_grp
import Definitions.hex_6d.hex_64.Def_Tile_Construction_Select_DiffStates
import Definitions.hex_5e.hex_a0.Def_Tile_Construction_Select_Transfer
import Definitions.hex_1d.hex_e7.Def_Tile_Construction_Select_Table
import Definitions.hex_62.hex_ff.Def_Tile_Construction_Select_BF2eCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.Scan
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

/-- A boolean `all` over a list follows from `all` over consecutive chunks of
length `k` (used to split large kernel certificates). -/
theorem all_of_chunks {α : Type} (p : α → Bool) (k : ℕ) :
    ∀ (n : ℕ) (l : List α), l.length ≤ n * k →
      (∀ i < n, ((l.drop (i * k)).take k).all p = true) → l.all p = true := by
  intro n
  induction n with
  | zero =>
      intro l hl _
      have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst this; rfl
  | succ n ih =>
      intro l hl h
      rw [← List.take_append_drop k l, List.all_append, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (by omega), ih _ ?_ fun i hi => ?_⟩
      · simp only [List.length_drop]
        have : (n + 1) * k = n * k + k := Nat.succ_mul n k
        omega
      · have := h (i + 1) (by omega)
        rwa [List.drop_drop, show k + i * k = (i + 1) * k by rw [Nat.succ_mul]; omega]

namespace Data

variable (D : Data)

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Fast
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Checker.IndexTree

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT optsT keyT_eq optsT_eq build build_spec)

section Tree

variable (t : T Rec)

end Tree

namespace Data

variable (D : Data) (h : TreeOK D)

include h

end Data

section Codes

variable {σ : Type}

theorem codeSearch_mem (K : KeyCode σ) (k : ℕ) :
    ∀ (t : T (σ × ℕ)) (c : ℕ), codeSearch K k t = some c →
      ∃ y ∈ t.toList, K.code y.1 = k ∧ y.2 = c
  | .leaf, _, h => by simp [codeSearch] at h
  | .node _ l v r, c, h => by
      unfold codeSearch at h
      by_cases h1 : k < K.code v.1
      · rw [if_pos h1] at h
        obtain ⟨y, hy, hk, hc⟩ := codeSearch_mem K k l c h
        exact ⟨y, by simp [T.toList, hy], hk, hc⟩
      · rw [if_neg h1] at h
        by_cases h2 : k = K.code v.1
        · rw [if_pos h2] at h
          exact ⟨v, by simp [T.toList], h2.symm, Option.some.inj h⟩
        · rw [if_neg h2] at h
          obtain ⟨y, hy, hk, hc⟩ := codeSearch_mem K k r c h
          exact ⟨y, by simp [T.toList, hy], hk, hc⟩

theorem codesSortedB_lt : ∀ (a : ℕ) (l : List ℕ), codesSortedB (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, x, hx => by simp at hx
  | a, b :: l, h, x, hx => by
      simp only [codesSortedB, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact Nat.lt_trans h.1 (codesSortedB_lt b l h.2 x hx)

theorem codesSortedB_nodup : ∀ l : List ℕ, codesSortedB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | a :: b :: l, h => by
      refine List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (codesSortedB_lt a _ h a hm), ?_⟩
      simp only [codesSortedB, Bool.and_eq_true] at h
      exact codesSortedB_nodup (b :: l) h.2

theorem lookupCode_of_mem [DecidableEq σ] :
    ∀ (ct : List (σ × ℕ)) (q : σ) (c : ℕ), (ct.map Prod.fst).Nodup → (q, c) ∈ ct →
      lookupCode ct q = some c
  | [], _, _, _, h => by simp at h
  | x :: l, q, c, hnd, h => by
      rw [List.map_cons, List.nodup_cons] at hnd
      unfold lookupCode
      by_cases hx : x.1 = q
      · rw [List.find?_cons, show decide (x.1 = q) = true by simp [hx]]
        rcases List.mem_cons.mp h with h | h
        · rw [← h]
          rfl
        · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) (hx ▸ hnd.1)
      · rw [List.find?_cons, show decide (x.1 = q) = false by simp [hx]]
        rcases List.mem_cons.mp h with h | h
        · exact absurd (by rw [← h]) hx
        · exact lookupCode_of_mem l q c hnd.2 h

/-- **Binary search finds what `lookupCode` finds** on a code table fit for it. -/
theorem lookupCode_of_codeLookup [DecidableEq σ] (K : KeyCode σ) {ct : List (σ × ℕ)}
    (hc : codesOK K ct = true) {q : σ} {c : ℕ} (h : codeLookup K (codeTree ct) q = some c) :
    lookupCode ct q = some c := by
  simp only [codesOK, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at hc
  obtain ⟨⟨hok, hs⟩, hb⟩ := hc
  have hl : (codeTree ct).toList = ct := by
    have := (build_spec 10 ct).1
    rwa [hb, List.append_nil] at this
  unfold codeLookup at h
  by_cases hq : K.ok q = true
  · rw [if_pos hq] at h
    obtain ⟨y, hy, hk, hyc⟩ := codeSearch_mem K _ _ c h
    rw [hl] at hy
    have hyq : y.1 = q := K.inj _ _ (hok y hy) hq hk
    have hnd : (ct.map Prod.fst).Nodup := by
      have h2 := codesSortedB_nodup _ hs
      rw [show (ct.map fun x => K.code x.1) = (ct.map Prod.fst).map K.code by
        simp [List.map_map]] at h2
      exact List.Pairwise.of_map K.code (fun a b hab he => hab (he ▸ rfl)) h2
    refine lookupCode_of_mem ct q c hnd ?_
    rw [← hyq, ← hyc]
    exact hy
  · rw [if_neg hq] at h
    exact absurd h (by simp)

end Codes

section Fast

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

/-- **One row of the fast check gives the row of the symbol check.** -/
theorem Data.rowCheckB_of_fast (D : Data) (hT : TreeOK D) (K : KeyCode σ) {ct : List (σ × ℕ)}
    (hc : codesOK K ct = true) (x : σ × ℕ)
    (h : rowCheckF step adm alpha (recTree D) K (codeTree ct) x = true) :
    D.rowCheckB step adm alpha ct x = true := by
  unfold rowCheckF at h
  unfold Data.rowCheckB
  rw [List.all_eq_true] at h ⊢
  intro s hs
  have h1 := h s hs
  revert h1
  cases ha : adm x.1 s
  · intro _
    rfl
  · simp only [Bool.not_true, Bool.false_or]
    cases hl : codeLookup K (codeTree ct) (step x.1 s).2 with
    | none => intro h1; exact absurd h1 (by simp)
    | some c' =>
        intro h1
        rw [lookupCode_of_codeLookup K hc hl, ← Data.tableScan_eq_tree D hT]
        exact h1

/-- **The fast symbol check gives the symbol check** (`scanCheckB`). -/
theorem Data.scanCheckB_of_fast (D : Data) (hT : TreeOK D) (K : KeyCode σ) {ct : List (σ × ℕ)}
    (hc : codesOK K ct = true)
    (h : ct.all (rowCheckF step adm alpha (recTree D) K (codeTree ct)) = true) :
    D.scanCheckB step adm alpha ct = true := by
  unfold Data.scanCheckB
  rw [List.all_eq_true] at h ⊢
  exact fun x hx => D.rowCheckB_of_fast step adm alpha hT K hc x (h x hx)

end Fast

section Cells

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (tripleKey)

namespace Data

variable (D : Data)

end Data

end Cells

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Align
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

namespace BF

theorem align_codes : codesOK alignKeyCode (alignCodeS) = true := by decide +kernel

theorem align_scan0 : (((alignCodeS).drop (0 * 64)).take 64).all
    (rowCheckF (gstep alignStep) (admG alignAdm) alignAlphabet
        (Tile.Construction.Select.TraceTable.recTree data)
      alignKeyCode (codeTree (alignCodeS))) = true := by
  decide +kernel

theorem align_scan1 : (((alignCodeS).drop (1 * 64)).take 64).all
    (rowCheckF (gstep alignStep) (admG alignAdm) alignAlphabet
        (Tile.Construction.Select.TraceTable.recTree data)
      alignKeyCode (codeTree (alignCodeS))) = true := by
  decide +kernel

theorem align_scan2 : (((alignCodeS).drop (2 * 64)).take 64).all
    (rowCheckF (gstep alignStep) (admG alignAdm) alignAlphabet
        (Tile.Construction.Select.TraceTable.recTree data)
      alignKeyCode (codeTree (alignCodeS))) = true := by
  decide +kernel

theorem align_codeLen : (alignCodeS).length ≤ 3 * 64 := by decide +kernel

/-- **The ALIGN symbol check** (3 fast kernel chunks of 64 codes). -/
theorem align_scanCheck_proof :
    data.scanCheckB (gstep alignStep) (admG alignAdm) alignAlphabet (alignCodeS) = true :=
  Data.scanCheckB_of_fast (gstep alignStep) (admG alignAdm) alignAlphabet data treeOK alignKeyCode
      align_codes
    (all_of_chunks _ 64 3 _ align_codeLen fun i hi => by
      match i, hi with
      | 0, _ => exact align_scan0
      | 1, _ => exact align_scan1
      | 2, _ => exact align_scan2
      | _ + 3, h => exact absurd h (by omega))

end BF

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.DiffStates
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

namespace BFDiffStates

/-- Every side-`2` difference state is a side-`1` difference state. -/
theorem sideTwo_sub : ∀ s ∈ sideTwo, s ∈ oddSides := by decide

end BFDiffStates

namespace Data

/-- A code table outside `R'` is outside every `R` contained in `R'`. -/
theorem all_out_mono {α : Type} {R R' : List ℕ} (hR : ∀ s ∈ R, s ∈ R')
    {ct : List (α × ℕ)} (hc : ct.all (fun x => !R'.contains x.2) = true) :
    ct.all (fun x => !R.contains x.2) = true := by
  rw [List.all_eq_true]
  intro x hx
  have h' := out_of_all hc hx
  cases hx2 : R.contains x.2
  · rfl
  · have hm' : R'.contains x.2 = true :=
      List.contains_iff_mem.mpr (hR _ (List.contains_iff_mem.mp hx2))
    rw [hm'] at h'
    exact absurd h' (by decide)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.ReachOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Reach

variable {σ : Type} (code : σ → ℕ)

theorem newByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ newByCode code f xs ys → x ∈ xs
  | 0, _, _, _, h => by simp [newByCode] at h
  | _ + 1, [], _, _, h => by simp [newByCode] at h
  | _ + 1, _ :: _, [], _, h => by simpa only [newByCode] using h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [newByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem _ (newByCode_sub f as (b :: bs) h)
      · exact List.mem_cons_of_mem _ (newByCode_sub f as bs h)
      · exact newByCode_sub f (a :: as) bs h

theorem mergeByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ mergeByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [mergeByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [mergeByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [mergeByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [mergeByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ unionByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [unionByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [unionByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [unionByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [unionByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as bs h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionPass_sub : ∀ (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ (unionPass code runs).flatten → x ∈ runs.flatten
  | [], _, h => by simp [unionPass] at h
  | [_], _, h => by simpa only [unionPass] using h
  | xs :: ys :: rest, x, h => by
      simp only [unionPass, List.flatten_cons, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases unionByCode_sub code _ xs ys h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (unionPass_sub rest h))

theorem unionRuns_sub : ∀ (n : ℕ) (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ unionRuns code n runs → x ∈ runs.flatten
  | 0, _, _, h => by simpa only [unionRuns] using h
  | _ + 1, [], _, h => by simp [unionRuns] at h
  | _ + 1, [_], _, h => by simpa only [unionRuns, List.flatten_cons, List.flatten_nil,
      List.append_nil] using h
  | n + 1, xs :: ys :: rest, _, h => by
      simp only [unionRuns] at h
      exact unionPass_sub code _ (unionRuns_sub n _ h)

theorem sortByCode_sub (l : List (σ × ℕ)) {x : σ × ℕ} (h : x ∈ sortByCode code l) :
    x ∈ l := by
  have h' := unionRuns_sub code _ _ h
  simp only [List.mem_flatten, List.mem_map] at h'
  obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := h'
  rw [List.mem_singleton] at hx
  rw [hx]
  exact hy

/-- **Every pair the search returns satisfies an invariant** that holds on its first layer and
passes to successors. -/
theorem reachCodes_all (P : σ × ℕ → Prop) (succ : σ × ℕ → List (σ × ℕ))
    (hP : ∀ x, P x → ∀ y ∈ succ x, P y) :
    ∀ (f : ℕ) (seen frontier : List (σ × ℕ)), (∀ x ∈ seen, P x) →
      (∀ x ∈ frontier, P x) → ∀ x ∈ reachCodes code succ f seen frontier, P x
  | 0, seen, _, hs, _, x, hx => by
      simp only [reachCodes] at hx
      exact hs x hx
  | f + 1, seen, frontier, hs, hf, x, hx => by
      have hnew : ∀ y ∈ newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen,
          P y := by
        intro y hy
        have hy' := sortByCode_sub code _ (newByCode_sub code _ _ _ hy)
        obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy'
        exact hP z (hf z hz) y hyz
      have hseen : ∀ y ∈ mergeByCode code listFuel seen
          (newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen), P y := by
        intro y hy
        rcases mergeByCode_sub code _ _ _ hy with hy | hy
        · exact hs y hy
        · exact hnew y hy
      simp only [reachCodes] at hx
      split_ifs at hx
      · exact hs x hx
      · exact reachCodes_all P succ hP f _ _ hseen hnew x hx
      · exact hseen x hx

end Reach

section Out

variable {R : List ℕ} {D E : Data}

/-- A table run from a state outside a closed `R` ends outside `R`. -/
theorem tableScan_out (h : Data.TablesAgree R D E) : ∀ (w : List (Bool × Bool)) (s : ℕ),
    R.contains s = false → R.contains (D.tableScan s w).1 = false
  | [], _, hs => hs
  | σ :: w, _, hs => tableScan_out h w _ (h.pick_target hs σ.1 σ.2)

theorem treeScan_out (h : Data.TablesAgree R D E) (hT : TreeOK D) (w : List (Bool × Bool))
    (s : ℕ) (hs : R.contains s = false) : R.contains (tableScanT (recTree D) s w).1 = false := by
  rw [Data.tableScanT_eq D hT]
  exact tableScan_out h w s hs

/-- **The code table of a wrapped scan stays outside `R`** when its header state does. -/
theorem scanReach_out {σ : Type} (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
    (alpha : List Sym) (h : Data.TablesAgree R D E) (hT : TreeOK D) (K : KeyCode σ) {start : ℕ}
    (q0 : σ) (hs : R.contains start = false) :
    ∀ x ∈ scanReach step adm alpha D K start q0, R.contains x.2 = false := by
  have h0 : ∀ x ∈ [(q0, (D.pick start true false).2)], R.contains x.2 = false := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact h.pick_target hs true false
  refine reachCodes_all K.code (fun x => R.contains x.2 = false) _ ?_ reachFuel _ _ h0 h0
  intro x hx y hy
  simp only [scanSucc, List.mem_filterMap] at hy
  obtain ⟨_, -, hy⟩ := hy
  split at hy
  · injection hy with hy
    subst hy
    exact treeScan_out h hT _ _ hx
  · cases hy

end Out

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1e.keyTable = BF.keyTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF1eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

private def diffStates : List ℕ := BFDiffStates.oddSides

/-- **The BF1e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1e.keyALIGN, BF1e.keyFUP, BF1e.keyPACE, BF1e.keyBterm] from rfl)

/-- The ALIGN codes lie outside `diffStates`: the search starts at `alignStart`, outside
`diffStates`, and no table step enters `diffStates` from outside (`scanReach_out`). -/
theorem align_out : (alignCodeOf alignCode).all (fun x => !diffStates.contains x.2) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have h := scanReach_out _ _ _ tables_agree BF.treeOK _ _ tables_agree.zero y hy
  simpa using h

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

private def diffStates : List ℕ := BFDiffStates.sideTwo

theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF2e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF2e.keyALIGN, BF2e.keyFUP, BF2e.keyPACE, BF2e.keyBterm] from rfl)

/-- No ALIGN code lies in `diffStates` (the side-`1` check, `diffStates ⊆ BF1e.diffStates`). -/
theorem align_out : (alignCodeOf alignCode).all (fun x => !diffStates.contains x.2) = true :=
  Data.all_out_mono (R' := BFDiffStates.oddSides) BFDiffStates.sideTwo_sub BF1e.align_out

/-- **The ALIGN symbol check** (the `BF` check, transferred). -/
theorem align_scanCheck_proof :
    data.scanCheckB (gstep alignStep) (admG alignAdm) alignAlphabet (alignCodeOf alignCode) = true :=
  tables_agree.scanCheckB align_out Tile.Construction.Select.Select.BF.align_scanCheck_proof

end Tile.Construction.Select.Select.BF2e



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF2e in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    data.scanCheckB (gstep alignStep) (admG alignAdm) alignAlphabet (alignCodeOf alignCode) = true :=
  @Tile.Construction.Select.Select.BF2e.align_scanCheck_proof
end
