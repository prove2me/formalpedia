-- Prove2me | solution 1 for Tile.Construction.Tower.Outputs.return_take_prior
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:50:13.767545+00:00
-- url     : https://prove2.me/submissions/1bca12c6-6f79-43a8-8788-425d27ee7ce1

import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables
import Definitions.hex_26.hex_cb.Def_Tile_Construction_Tower_ChoiceCut
import Definitions.hex_d8.hex_76.Def_Tile_Construction_Tower_OwnerStable_grp
import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.Side
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- Overwriting entries preserves the number of option rows. -/
theorem setRows_length (t : List (List (Bool × Nat)))
    (rows : List (Nat × List (Bool × Nat))) :
    (setRows t rows).length = t.length := by
  induction rows generalizing t with
  | nil => rfl
  | cons row rows ih =>
      change (setRows (t.set row.1 row.2) rows).length = t.length
      rw [ih, List.length_set]

/-- The side-digit changes preserve the number of rows for every base table. -/
theorem optTable_length (base : List (List (Bool × Nat))) (d : Nat) :
    (optTable base d).length = base.length := by
  simp only [optTable, setRows_length]

end Tile.Construction.Select.Select.BFSide



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

end Data

namespace Data

variable (D : Data)

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

/-- `build d l` leaves exactly the elements past the first `2^d - 1`. -/
theorem build_snd_length {α : Type} : ∀ (d : ℕ) (l : List α),
    (build d l).2.length = l.length - (2 ^ d - 1)
  | 0, l => by simp [build]
  | d + 1, l => by
      have ih1 := build_snd_length d l
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have h1 : 0 < 2 ^ d := Nat.pow_pos (by decide)
      unfold build
      split
      · rename_i lt heq
        rw [heq] at ih1
        simp only [List.length_nil] at ih1 ⊢
        omega
      · rename_i lt v l2 heq
        rw [heq] at ih1
        have ih2 := build_snd_length d l2
        split
        rename_i rt l3 heq2
        rw [heq2] at ih2
        simp only [List.length_cons] at ih1 ih2 ⊢
        omega

/-- **The tree fit moves to a table with the same key table and as many rows.** -/
theorem TreeOK.of_tables {D E : Data} (h : TreeOK D) (hk : E.keyTable = D.keyTable)
    (ho : E.optTable.length = D.optTable.length) : TreeOK E := by
  unfold TreeOK at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length h1
    rw [build_snd_length, zipRecs_length] at hl
    apply List.eq_nil_of_length_eq_zero
    rw [build_snd_length, zipRecs_length, hk]
    exact hl
  · rw [ho, hk]
    exact h2

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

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

theorem map_some_inv {α β : Type} {f : α → β} :
    ∀ {o : Option α} {y : β}, o.map f = some y → ∃ r, f r = y
  | some r, _, h => ⟨r, Option.some.inj h⟩
  | none, _, h => by simp at h

/-- A table run from a state outside a closed `R` ends outside `R`. -/
theorem tableScan_out (h : Data.TablesAgree R D E) : ∀ (w : List (Bool × Bool)) (s : ℕ),
    R.contains s = false → R.contains (D.tableScan s w).1 = false
  | [], _, hs => hs
  | σ :: w, _, hs => tableScan_out h w _ (h.pick_target hs σ.1 σ.2)

theorem treeScan_out (h : Data.TablesAgree R D E) (hT : TreeOK D) (w : List (Bool × Bool))
    (s : ℕ) (hs : R.contains s = false) : R.contains (tableScanT (recTree D) s w).1 = false := by
  rw [Data.tableScanT_eq D hT]
  exact tableScan_out h w s hs

/-- **The SELECT code table stays outside `R`** when its header state does. -/
theorem selReach_out (alpha : List Sym) (h : Data.TablesAgree R D E) (hT : TreeOK D)
    (K : KeyCode (Ph × (Bool × Bool × Bool × Bool))) {start : ℕ}
    (hs : R.contains start = false) :
    ∀ x ∈ selReach alpha D K start, R.contains x.2 = false := by
  have h0 : ∀ x ∈ [((ph0, (false, false, false, false)), (D.pick start true false).2)],
      R.contains x.2 = false := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact h.pick_target hs true false
  refine reachCodes_all K.code (fun x => R.contains x.2 = false) _ ?_ reachFuel _ _ h0 h0
  intro x hx y hy
  simp only [selSucc, List.mem_flatMap, List.mem_filterMap] at hy
  obtain ⟨s, -, a, -, hy⟩ := hy
  split at hy
  · cases hy
  · obtain ⟨r, rfl⟩ := map_some_inv hy
    exact treeScan_out h hT _ _ hx

end Out

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 1).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF1e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 2).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF2e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 3).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF3e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF1e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1e.keyALIGN, BF1e.keyFUP, BF1e.keyPACE, BF1e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

variable {D}

end Data

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈
    selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈
      selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF3eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF3e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF3e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF3e.keyALIGN, BF3e.keyFUP, BF3e.keyPACE, BF3e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The SELECT codes lie outside `diffStates`: the search starts at `selStart`, outside
`diffStates`, and no table step enters `diffStates` from outside (`selReach_out`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have h := selReach_out _ tables_agree BF.treeOK _ (by decide) y hy
  simpa using h

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Native.SelectClassifier
section

set_option autoImplicit false

namespace Tile.Construction.Native.SelectClassifier

open Tile.ATAM

open Tile.Construction.Select.Select

/-- The even source shape retains the original choice kind at index eight. -/
theorem even_commit_getElem (d : Fin 4) (bp : Bool) :
    ((Tile.Construction.Family.Select.evenData d).slots false bp)[8]? =
      some ((pos 0 (-1) 0, commitKind d false bp, Mode.choice) : Slot) := by
  fin_cases d <;> cases bp <;> rfl

end Tile.Construction.Native.SelectClassifier



end

-- source: Tile.Construction.Select.BF3eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check: same codes, same states). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  BF1e.sel_out

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF2eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check, `diffStates ⊆ BF1e.diffStates`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  Data.all_out_mono (R' := BFDiffStates.oddSides) BFDiffStates.sideTwo_sub BF1e.sel_out

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.TraceTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord (Sym)

open Tile.Checker.IndexTree

/-- The tree fits of the even tables are the certificate modules' `treeOK` (side `0` a kernel
walk, sides `1`-`3` by `TreeOK.of_tables`, `Tile.Construction.Select.Transfer`). -/
theorem treeOK_BF : TreeOK BF.data := BF.treeOK

theorem treeOK_BF1e : TreeOK BF1e.data := BF1e.treeOK

theorem treeOK_BF2e : TreeOK BF2e.data := BF2e.treeOK

theorem treeOK_BF3e : TreeOK BF3e.data := BF3e.treeOK

end Tile.Construction.Select.TraceTable



end

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Select.PrefixNames
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Family.SelectSpelling

/-- This structural array identity never inspects the positive order. -/
theorem nameFromPositive_eq (positive : Array Nat) (s : Nat) :
    nameFromPositive positive s =
      (#[StateName.al,StateName.out,StateName.pa,StateName.sel,StateName.q 0] ++
        positive.map (fun k => StateName.q (k+1)))[s]? := by
  simp only [nameFromPositive,Array.getElem?_append,Array.getElem?_map] <;> rfl

/-- Every index, including an invalid one, agrees with the original name
array. Only the append/map definition is exposed at specialization. -/
theorem fastName_eq (s : Nat) : fastName s = stationStateNames[s]? := by
  simpa only [fastName,stationStateNames] using nameFromPositive_eq stationPositiveQOrder s

theorem fastNamedTakeB_eq (s : Nat) (b bp : Bool) (t : Nat) :
    fastNamedTakeB s b bp t = Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t := by
  -- The two generated Option matchers are compared only after their
  -- scrutinees have become constructors. Comparing them at concrete
  -- mapped-array getters would force unnecessary kernel reduction.
  cases hs : fastName s <;> cases ht : fastName t
  all_goals
    have hs' := (fastName_eq s).symm.trans hs
    have ht' := (fastName_eq t).symm.trans ht
    simp only [fastNamedTakeB,takeFromNames,Tile.Construction.Select.PrefixEffect.namedTakeB,hs,ht,
        hs',ht']

end Tile.Construction.Select.PrefixNames



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem EffectPath.output {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    OutputPath D s input out t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out events t r hr hs hb hk h ih => exact .cons s b bs out t r hr hs hb hk ih

theorem effectPath_of_outputPath {D : Data} (edge : Nat → Bool → Bool → Nat → Bool)
    {s t : Nat} {input out : List Bool} (h : OutputPath D s input out t) :
    ∃ events, EffectPath D edge s input out events t := by
  induction h with
  | nil s => exact ⟨[],.nil s⟩
  | cons s b bs out t r hr hs hb hk h ih =>
    obtain ⟨events,he⟩ := ih
    exact ⟨edge s b r.bp r.t :: events,.cons s b bs out events t r hr hs hb hk he⟩

theorem EffectPath.append {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s u t : Nat} {i₁ i₂ o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : EffectPath D edge s i₁ o₁ e₁ u) (h₂ : EffectPath D edge u i₂ o₂ e₂ t) :
    EffectPath D edge s (i₁ ++ i₂) (o₁ ++ o₂) (e₁ ++ e₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out events u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) (events ++ e₂) t r hr hs hb hk (ih h₂)

theorem EffectPath.lengths {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    out.length = input.length ∧ events.length = input.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

theorem activeT_spec (D : Data) (hTree : Tile.Construction.Select.TraceTable.TreeOK D) (s : Nat) :
    activeT D (Tile.Construction.Select.TraceTable.recTree D) s = true ↔
      s < D.n ∧ 4 ≤ D.keyOf s := by
  simp only [activeT,Bool.and_eq_true,decide_eq_true_eq,
    Tile.Construction.Select.TraceTable.keyT_eq D hTree]

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Select.PrefixLocal
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Select.PrefixEffect

theorem local_sound {opts : Nat → Bool → List (Bool × Nat)} {active : Nat → Bool}
    {ps : Plans} {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {n : Node}
    (h : localB opts active ps edge last b n = true) :
    active n.1 = true ∧
      (∀ o ∈ opts n.1 b, nonempty (next ps edge last n b o) = true) ∧
      (∀ a, enabled n a = true → ∃ o ∈ opts n.1 b, bitMatches ps edge last n.1 b o a = true) := by
  have hh : (active n.1 = true ∧
      (opts n.1 b).all (fun o => nonempty (next ps edge last n b o)) = true) ∧
      [false,true].all (fun a => !enabled n a ||
        (opts n.1 b).any (fun o => bitMatches ps edge last n.1 b o a)) = true := by
    simpa only [localB,Bool.and_eq_true] using h
  refine ⟨hh.1.1,fun o ho => List.all_eq_true.mp hh.1.2 o ho,?_⟩
  intro a ha
  have h := List.all_eq_true.mp hh.2 a (by cases a <;> simp)
  simp only [ha,Bool.not_true,Bool.false_or] at h
  exact List.any_eq_true.mp h

theorem next_mem {opts : Nat → Bool → List (Bool × Nat)} {ps : Plans}
    {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {nodes : List Node}
    {n : Node} (hn : n ∈ nodes) {o : Bool × Nat} (ho : o ∈ opts n.1 b) :
    next ps edge last n b o ∈ nextLevel opts ps edge last b nodes := by
  rw [nextLevel,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨o,ho,rfl⟩⟩

end Tile.Construction.Select.PrefixLocal



end

-- source: Tile.Construction.Select.PrefixEffectBF
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF.data
    Tile.Construction.Select.Select.BF.selCodeS Tile.Construction.Select.Select.BF.selStart =
        true := by
  have he : namedTakeB = Tile.Construction.Select.PrefixNames.fastNamedTakeB := by
    funext s b bp t
    exact (Tile.Construction.Select.PrefixNames.fastNamedTakeB_eq s b bp t).symm
  unfold prefixLocalCheck
  rw [he]
  decide +kernel

end Tile.Construction.Select.PrefixEffectBF



end

-- source: Tile.Construction.Select.PrefixLocalTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.TraceTable (recTree optsT TreeOK optsT_eq keyT_eq)

/-- **A run from states outside `R` reads the table only outside `R`.** -/
theorem runCheck_congr {R : List ℕ} {opts opts' : ℕ → Bool → List (Bool × ℕ)}
    {active active' : ℕ → Bool}
    (hopts : ∀ s, R.contains s = false → ∀ b, opts s b = opts' s b)
    (hact : ∀ s, R.contains s = false → active s = active' s)
    (htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ opts s b, R.contains o.2 = false)
    (edge : ℕ → Bool → Bool → ℕ → Bool) :
    ∀ (input : List Bool) (ps : Plans) (nodes : List Node),
      (∀ n ∈ nodes, R.contains n.1 = false) →
      runCheck opts active edge ps input nodes = runCheck opts' active' edge ps input nodes
  | [], ps, nodes, _ => by simp only [runCheck]
  | b :: bs, ps, nodes, hn => by
      have hloc : nodes.all (localB opts active ps edge bs.isEmpty b) =
          nodes.all (localB opts' active' ps edge bs.isEmpty b) :=
        Data.all_congr_mem fun n hn' => by
          unfold localB
          rw [hact n.1 (hn n hn'), hopts n.1 (hn n hn') b]
      have hnext : nextLevel opts ps edge bs.isEmpty b nodes =
          nextLevel opts' ps edge bs.isEmpty b nodes := by
        unfold nextLevel
        congr 1
        apply List.flatMap_congr
        intro n hn'
        simp only [hopts n.1 (hn n hn') b]
      have hgood : ∀ n' ∈ nextLevel opts ps edge bs.isEmpty b nodes, R.contains n'.1 = false := by
        intro n' hn'
        rw [nextLevel, List.mem_eraseDups, List.mem_flatMap] at hn'
        obtain ⟨n, hn1, hn2⟩ := hn'
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn2
        exact htgt n.1 (hn n hn1) b o ho
      simp only [runCheck]
      rw [hloc, ← hnext, runCheck_congr hopts hact htgt edge bs (tails ps) _ hgood]

/-- **The local check moves to a table that agrees outside `R`**, when the SELECT codes
and start lie outside `R`. -/
theorem prefixLocalCheck_transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E)
    (hn : D.n = E.n) (hD : TreeOK D) (hE : TreeOK E) {ct : SelCode} {start : ℕ}
    (hc : ct.all (fun x => !R.contains x.2) = true) (hs : R.contains start = false) :
    prefixLocalCheck D ct start = prefixLocalCheck E ct start := by
  have hopts : ∀ s, R.contains s = false → ∀ b,
      optsT (recTree D) s b = optsT (recTree E) s b := by
    intro s hs' b
    rw [optsT_eq D hD, optsT_eq E hE]
    exact h.opts s hs' b
  have hact : ∀ s, R.contains s = false →
      activeT D (recTree D) s = activeT E (recTree E) s := by
    intro s _
    unfold activeT
    rw [keyT_eq D hD, keyT_eq E hE, hn, h.keyOf_eq]
  have htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ optsT (recTree D) s b,
      R.contains o.2 = false := by
    intro s hs' b o ho
    rw [optsT_eq D hD] at ho
    exact h.targets s hs' b o ho
  have hcp : ∀ s, R.contains s = false → ∀ (ps : Plans) (input : List Bool),
      checkPlans (optsT (recTree D)) (activeT D (recTree D)) namedTakeB ps s input =
        checkPlans (optsT (recTree E)) (activeT E (recTree E)) namedTakeB ps s input := by
    intro s hs' ps input
    exact runCheck_congr hopts hact htgt namedTakeB input ps [initial ps s] fun n hn' => by
      rw [List.mem_singleton] at hn'
      subst hn'
      exact hs'
  have hx : ∀ x ∈ ct, R.contains x.2 = false := fun x hx' => Data.out_of_all hc hx'
  unfold prefixLocalCheck
  dsimp only
  rw [hcp start hs]
  -- `congrArg₂` instead of `congr 1`: the conjuncts are closed by rewriting, not by a
  -- definitional-unfolding `rfl` attempt on the two different tables.
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl ?_) ?_
  · exact Data.all_congr_mem fun x hx' => Data.all_congr_mem fun s _ => by
      rw [hcp x.2 (hx x hx')]
  · exact Data.all_congr_mem fun x hx' => by rw [hcp x.2 (hx x hx')]

end Tile.Construction.Select.PrefixLocal



end

-- source: Tile.Construction.Select.PrefixEffectBF2e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF2e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF2e.data
    Tile.Construction.Select.Select.BF2e.selCodeS Tile.Construction.Select.Select.BF2e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF2e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF2e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF2e
    (start := Tile.Construction.Select.Select.BF2e.selStart)
        Tile.Construction.Select.Select.BF2e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

end Tile.Construction.Select.PrefixEffectBF2e



end

-- source: Tile.Construction.Select.PrefixEffectBF1e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF1e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF1e.data
    Tile.Construction.Select.Select.BF1e.selCodeS Tile.Construction.Select.Select.BF1e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF1e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF1e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF1e
    (start := Tile.Construction.Select.Select.BF1e.selStart)
        Tile.Construction.Select.Select.BF1e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

end Tile.Construction.Select.PrefixEffectBF1e



end

-- source: Tile.Construction.Select.PrefixEffectBF3e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF3e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF3e.data
    Tile.Construction.Select.Select.BF3e.selCodeS Tile.Construction.Select.Select.BF3e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF3e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF3e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF3e
    (start := Tile.Construction.Select.Select.BF3e.selStart)
        Tile.Construction.Select.Select.BF3e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

end Tile.Construction.Select.PrefixEffectBF3e



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a ∧
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ Tile.Construction.Take.Prime.SemTake a z := by
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

/-- Split an actual history by input while preserving both output vectors
and the same actual intermediate table state. -/
theorem effectPath_split {D : Data} {edge : Nat → Bool → Bool → Nat → Bool} :
    ∀ (i₁ i₂ : List Bool) (s t : Nat) (out events : List Bool),
      EffectPath D edge s (i₁ ++ i₂) out events t →
      ∃ u o₁ o₂ e₁ e₂, out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
        EffectPath D edge s i₁ o₁ e₁ u ∧ EffectPath D edge u i₂ o₂ e₂ t := by
  intro i₁
  induction i₁ with
  | nil =>
    intro i₂ s t out events h
    exact ⟨s,[],out,[],events,rfl,rfl,.nil s,h⟩
  | cons b bs ih =>
    intro i₂ s t out events h
    cases h with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ := ih i₂ r.t t out events hrest
      exact ⟨u,r.bp :: o₁,o₂,edge s b r.bp r.t :: e₁,e₂,
        congrArg (List.cons r.bp) ho,congrArg (List.cons (edge s b r.bp r.t)) he,
        .cons s b bs o₁ e₁ u r hr hs hb hk h₁,h₂⟩

/-- The representative-state check lifts back to the actual semantic state,
retaining its ordinal and its successor signature. -/
theorem step_of_canon (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) (canon (sig q)) s =
        some (s',q')) :
    ∃ r, Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r) ∧
        sig r = sig q' := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z,r⟩,hr,he⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,hsig⟩ := he
  exact ⟨r,hr,hsig⟩

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

open Tile.Construction.Take.PrimeRecognition (step_of_canon effectPath_split evenCode prefixEffectFact_even)

theorem run_active (D : Data) (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool)
    (hOpts : ∀ s b, D.opts s b = opts s b) :
    ∀ input ps nodes, runCheck opts active edge ps input nodes = true →
      ∀ n ∈ nodes, ∀ k, k < input.length → ∀ out events t,
        EffectPath D edge n.1 (input.take k) out events t → active t = true := by
  intro input
  induction input with
  | nil => intro ps nodes _ n _ k hk; simp at hk
  | cons b bs ih =>
    intro ps nodes h n hn k hk out events t hp
    have hh : nodes.all (guardB ps) = true ∧
        (nodes.all (localB opts active ps edge bs.isEmpty b) = true ∧
        runCheck opts active edge (tails ps) bs (nextLevel opts ps edge bs.isEmpty b nodes) =
            true) := by
      simpa only [runCheck,Bool.and_eq_true] using h
    have hl := local_sound (List.all_eq_true.mp hh.2.1 n hn)
    cases k with
    | zero =>
      cases hp
      exact hl.1
    | succ k =>
      simp only [List.take_succ_cons] at hp
      cases hp with
      | cons s rb rest out events t r hr hs hb hkey hp =>
        have ho : (r.bp,r.t) ∈ opts n.1 b := by
          rw [← hOpts]
          simpa only [hs,hb] using ((D.mem_rows r).mp hr).2
        exact ih (tails ps) _ hh.2.2 _ (next_mem hn ho) k
          (by simp only [List.length_cons] at hk; omega) _ _ _ hp

/-- **A proper `E` prefix from a final-phase code ends in a keyed state.** -/
theorem terminal_active (D : Data) (ct : SelCode) (start : Nat)
    (hTree : Tile.Construction.Select.TraceTable.TreeOK D)
    (hCheck : prefixLocalCheck D ct start = true) :
    ∀ x ∈ ct, x.1.1 = phFin → ∀ k, k <
        (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).length → ∀ out events t,
      EffectPath D namedTakeB x.2 ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take k) out
          events t →
      4 ≤ D.keyOf t := by
  let opts := Tile.Construction.Select.TraceTable.optsT
      (Tile.Construction.Select.TraceTable.recTree D)
  let active := activeT D (Tile.Construction.Select.TraceTable.recTree D)
  have hOpts : ∀ s b, D.opts s b = opts s b :=
    fun s b => (Tile.Construction.Select.TraceTable.optsT_eq D hTree s b).symm
  have hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s := activeT_spec D hTree
  -- the terminal conjunct of the local check
  have hh := (Bool.and_eq_true_iff.mp hCheck).2
  intro x hx hp k hk out events t hpath
  have h := List.all_eq_true.mp hh x hx
  have hn : ¬ x.1.1 ≠ phFin := fun hne => hne hp
  simp only [hn,decide_false,Bool.false_or] at h
  have := run_active D opts active namedTakeB hOpts _ _ [initial (singletonPlans terminalPlan) x.2]
    h (initial (singletonPlans terminalPlan) x.2) (List.mem_singleton_self _) k hk out events t
        hpath
  exact ((hActive t).mp this).2

/-- The four installed even tables pass the local check. -/
theorem prefixLocalCheck_even (i : Fin 4) :
    prefixLocalCheck (Tile.Construction.Family.Select.evenData i) (evenCode i) 3 = true := by
  fin_cases i
  · exact Tile.Construction.Select.PrefixEffectBF.check
  · exact Tile.Construction.Select.PrefixEffectBF1e.check
  · exact Tile.Construction.Select.PrefixEffectBF2e.check
  · exact Tile.Construction.Select.PrefixEffectBF3e.check

theorem treeOK_even (i : Fin 4) :
    Tile.Construction.Select.TraceTable.TreeOK (Tile.Construction.Family.Select.evenData i) := by
  fin_cases i
  · exact Tile.Construction.Select.TraceTable.treeOK_BF
  · exact Tile.Construction.Select.TraceTable.treeOK_BF1e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF2e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF3e

/-- A step that sets `taken` is a semantic TAKE: its fifth event bit is true. -/
theorem take_event {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {s s' : Tile.Construction.Passes.Out.CarriedWord.Sym}
    {a : Tile.Construction.Encoding.SelectionAutomaton.Act}
        {r : Tile.Construction.Passes.Out.CarriedWord.SState}
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r))
        (hr : r.taken.isSome = true)
    (hq : q.taken.isSome = false) :
    true ∈ expectedEvents (sig q) s a (encF s).length := by
  rcases q with ⟨b0,live,first,ord,taken⟩
  cases taken with
  | some k => simp at hq
  | none =>
    cases s with
    | flag m e t =>
      cases live with
      | false =>
        simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Bool.false_eq_true,
            ↓reduceIte,Option.some.injEq,
          Prod.mk.injEq] at h
        rw [← h.2] at hr
        simp at hr
      | true =>
        cases m <;> cases a <;>
          simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,
              Tile.Construction.Passes.Out.CarriedWord.selMark,↓reduceIte,Option.map_some,
            Option.map_none,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h
        all_goals obtain ⟨-,rfl⟩ := h
        all_goals first
          | (simp at hr; done)
          | (refine List.mem_map.mpr ⟨4,List.mem_range.mpr ?_,?_⟩
             · cases e <;> cases t <;> decide
             · simp [semanticTake,sig,isTake])
    | B star dag =>
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,
          Prod.mk.injEq] at h
      rw [← h.2] at hr
      simp at hr
    | SEG l =>
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,
          Prod.mk.injEq] at h
      rw [← h.2] at hr
      simp at hr
    | _ =>
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,
          Prod.mk.injEq] at h
      rw [← h.2] at hr
      simp at hr

/-- **An option path along whole body symbols** reaches the code of an actual
legal semantic successor; if that successor has taken, an event was true. -/
theorem body_split (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) (p : Ph)
        (q : Tile.Construction.Passes.Out.CarriedWord.SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body → lookupCode ct (p,sig q) = some c →
      ∀ (rest out events : List Bool) (t : Nat),
        EffectPath D namedTakeB c (body.flatMap encF ++ rest) out events t →
        ∃ (q' : Tile.Construction.Passes.Out.CarriedWord.SState) (u : Nat)
            (o₁ o₂ e₁ e₂ : List Bool),
          out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
          lookupCode ct (body.foldl phStep p,sig q') = some u ∧
          EffectPath D namedTakeB u rest o₂ e₂ t ∧
          (q'.taken.isSome = true → q.taken.isSome = true ∨ true ∈ e₁) := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hc rest out events t hpath
    exact ⟨q,c,[],out,[],events,rfl,rfl,hc,by simpa using hpath,fun h => Or.inl h⟩
  | cons s body ih =>
    intro p q c halpha hph hc rest out events t hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    rw [List.flatMap_cons,List.append_assoc] at hpath
    obtain ⟨u1,oa,ob,ea,eb,ho,he,h₁,h₂⟩ :=
      effectPath_split (encF s) (body.flatMap encF ++ rest) c t out events hpath
    have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) oa ea u1 := by
      simpa only [List.take_length] using h₁
    obtain ⟨a,s',q'',hstep,-,hea,hcode⟩ := hFact.reverse ((p,sig q),c)
      (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u1 oa ea h₁'
    obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q'' hstep
    have hnext : lookupCode ct (phStep p s,sig qnext) = some u1 := by
      rw [hsig]
      exact hcode rfl
    obtain ⟨q',u,o₁,o₂,e₁,e₂,ho',he',hcode',hpath',htaken⟩ :=
      ih (phStep p s) qnext u1 (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hnext
        rest ob eb t h₂
    refine ⟨q',u,oa ++ o₁,o₂,ea ++ e₁,e₂,by rw [ho,ho',List.append_assoc],
      by rw [he,he',List.append_assoc],by simpa only [List.foldl_cons] using hcode',hpath',?_⟩
    intro hq'
    rcases htaken hq' with hn | hn
    · cases hqt : q.taken.isSome
      · right
        apply List.mem_append_left
        rw [hea]
        exact take_event hactual hn hqt
      · exact Or.inl rfl
    · exact Or.inr (List.mem_append_right _ hn)

/-- **Options are told apart by the written bit**, so an actual path and an
act-uniform scan with the same output end in the same state. -/
theorem scan_eq {D : Data} (hW : D.WF) {edge : Nat → Bool → Bool → Nat → Bool} (a : Bool) :
    ∀ {s : Nat} {input out events : List Bool} {t : Nat},
      EffectPath D edge s input out events t →
      (D.tableScan s (input.map fun b => (b,a))).2 = out →
      (D.tableScan s (input.map fun b => (b,a))).1 = t := by
  intro s input out events t h
  induction h with
  | nil s => intro _; rfl
  | cons s b bs out events t r hr hs hb hk h ih =>
    intro hout
    simp only [List.map_cons,Data.tableScan,List.cons.injEq] at hout ⊢
    have hsn : s < D.n := by rw [← hs]; exact ((D.mem_rows r).mp hr).1
    have hrow := hW.rowOf_mem s hsn b a
    have heq := Data.row_eq_of_opts _ hW.optsFun_prop r (D.rowOf s b a) hr hrow hs.symm hb.symm
      hout.1
    have ht : (D.pick s b a).2 = r.t := congrArg Row.t heq
    rw [ht]
    exact ih (by rw [← ht]; exact hout.2)

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

theorem evenData_selEnd (i : Fin 4) :
    (Tile.Construction.Family.Select.evenData i).selEndCheckB (evenCode i)
        (Tile.Construction.Labels.SelExhaustion.tab i).base.keyALIGN =
      true := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).sel_end

theorem evenData_liveKeys (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).liveKeys =
    [0,1,2,3] :=
  (Tile.Construction.Passes.Cbp.Keys.liveKeyTables i false).2.2.2.1

/-- **A live exit key on an encoded SELECT word was preceded by a semantic TAKE.**
The path reads all but the last bit; the exit row reads the last bit. -/
theorem exit_took (code : CanonicalTargetCode 2) (hcode : code.Valid) (i : Fin 4)
    (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s) (L : Nat)
        (hL : L + 1 = v.length)
    (out events : List Bool) (u : Nat)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 (v.take L) out
        events u)
    (r : Row) (hr : r ∈ (Tile.Construction.Family.Select.evenData i).rows) (hs : r.s = u)
        (hb : v[L]? = some r.b)
    (hlive : (Tile.Construction.Family.Select.evenData i).keyOf r.t < 4) :
    ∃ c : Nat, events[c]? = some true := by
  obtain ⟨_,dig,cb,probe,hfr,hw,hv⟩ := hEnc
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  set body := rowF cc (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s))
  have hv' : v = true :: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
      encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (Tile.Construction.Passes.Out.CarriedWord.selInMarks
      (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hFact := prefixEffectFact_even i
  have hE : (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).length = 6 := rfl
  -- the bits read by the path
  have hflat : (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF =
      body.flatMap encF ++ encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hlen : v.length = 1 + ((body.flatMap encF).length + 6) := by
    rw [hv',hflat,List.length_cons,List.length_append,hE]; omega
  have hLv : L = 1 + ((body.flatMap encF).length + 5) := by omega
  have htake : v.take L =
      true :: (body.flatMap encF ++ (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take
          5) := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.take_succ_cons]
    congr 1
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  have hlast : (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E)[5]? = some r.b := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.getElem?_cons_succ,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hb
    exact hb
  rw [htake] at hpath
  -- the header
  cases hpath with
  | cons _ _ _ out' events' _ r0 hr0 hs0 hb0 hk0 hrest =>
    have hhead : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 [true] [r0.bp]
        [namedTakeB 3 true r0.bp r0.t] r0.t :=
      .cons 3 true [] [] [] r0.t r0 hr0 hs0 hb0 hk0 (.nil r0.t)
    obtain ⟨-,-,hcode0⟩ := hFact.header_reverse r0.t [r0.bp] [namedTakeB 3 true r0.bp r0.t] hhead
    -- the body
    obtain ⟨q',u',o₁,o₂,e₁,e₂,-,he,hcode',hE5,htaken⟩ :=
      body_split _ _ _ hFact body ph0 Tile.Construction.Select.Select.Data.q0 r0.t halpha hph hcode0
        ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 5) out' events' u hrest
    rw [hfin] at hcode'
    have hx := mem_of_lookupCode hcode'
    -- the exit row is an actual keyed step
    have hku : 4 ≤ (Tile.Construction.Family.Select.evenData i).keyOf u :=
      terminal_active _ _ _ (treeOK_even i) (prefixLocalCheck_even i) _ hx rfl 5
        (by rw [hE]; omega) o₂ e₂ u hE5
    have hfull : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB u'
        ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 6) (o₂ ++ [r.bp])
            (e₂ ++ [namedTakeB u r.b r.bp r.t])
        r.t := by
      have h6 : (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 6 =
          (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 5 ++ [r.b] := by
        rw [List.take_add_one,hlast,Option.toList_some]
      rw [h6]
      exact hE5.append (.cons u r.b [] [] [] r.t r hr hs rfl hku (.nil r.t))
    obtain ⟨hout,-⟩ := hFact.terminal_reverse _ hx rfl 6 (by rw [hE]) r.t _ _ hfull
    have hfull' : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB u'
        (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E)
        (o₂ ++ [r.bp]) (e₂ ++ [namedTakeB u r.b r.bp r.t]) r.t := by
      have : (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 6 =
          encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by
        rw [← hE, List.take_length]
      rwa [this] at hfull
    rw [show (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take 6 =
        encF Tile.Construction.Passes.Out.CarriedWord.Sym.E by
      rw [← hE, List.take_length]] at hout
    -- the end check at this final-phase code
    have hend := List.all_eq_true.mp (evenData_selEnd i) _ hx
    have hend' := List.all_eq_true.mp hend false (by simp)
    simp only [Bool.and_eq_true,beq_iff_eq] at hend'
    obtain ⟨hscan,hkey⟩ := hend'
    have hst := scan_eq (evenData_wf i) false hfull' (by rw [hscan,hout])
    rw [hst] at hkey
    have htk : (sig q').2.2.2 = true := by
      by_contra hne
      have hne' : (sig q').2.2.2 = false := by simpa using hne
      simp only [hne',Bool.false_eq_true,
        evenData_liveKeys] at hkey
      have : (Tile.Construction.Family.Select.evenData i).keyOf r.t = 0 ∨
          (Tile.Construction.Family.Select.evenData i).keyOf r.t = 1 ∨
          (Tile.Construction.Family.Select.evenData i).keyOf r.t = 2 ∨
              (Tile.Construction.Family.Select.evenData i).keyOf r.t = 3 := by
        omega
      rcases this with h | h | h | h <;> rw [h] at hkey <;> simp at hkey
    have htrue : true ∈ e₁ := by
      rcases htaken htk with h | h
      · simp [Tile.Construction.Select.Select.Data.q0] at h
      · exact h
    obtain ⟨c,hc⟩ : ∃ c : Nat, e₁[c]? = some true := List.mem_iff_getElem?.mp htrue
    refine ⟨c + 1,?_⟩
    rw [he,List.getElem?_cons_succ,List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp hc).1]
    exact hc

end Tile.Construction.Select.ExitTake



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Select.Trace
section

set_option autoImplicit false

namespace Tile.Construction.Select.Trace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- The written-prefix facts of one SELECT station edge. -/
theorem stationEdge_trace {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    (after.slot.val = before.slot.val + 1 ∧
        before.trace.writtenPrefix = after.trace.writtenPrefix ∧
        (before.trace.row = after.trace.row ∨ before.choiceReached = false)) ∨
      (after.slot.val = 0 ∧
        after.trace.writtenPrefix = before.trace.writtenPrefix ++ [before.trace.row.bp]) :=
  match edge with
  | .serial _ _ _ _ _ _ _ row _ written next => Or.inl ⟨next, written, Or.inl row⟩
  | .pending _ _ refinement next =>
      Or.inl ⟨next, refinement.2.2.2.2.2.2.1, Or.inr refinement.2.2.2.2.2.2.2.1⟩
  | .nextColumn _ _ _ _ _ _ _ first _ _ written => Or.inr ⟨first, written⟩

/-- The read bit of a station is its word bit at its column. -/
theorem read_at {r : SelectStationRole} {w : List Bool} {c : Nat}
    (hw : r.word.bits = w) (hc : r.column.val = c) : w[c]? = some r.trace.row.b := by
  have key : ∀ (l : List Bool) (i : Fin l.length) (b : Bool), l[i.val]'i.isLt = b → l = w →
      i.val = c → w[c]? = some b := by
    intro l i b h hl hi
    subst hl; subst hi
    rw [List.getElem?_eq_getElem i.isLt, h]
  exact key r.word.bits r.column r.trace.row.b r.trace.read_eq.symm hw hc

/-- Two stations of one word at one column read the same bit. -/
theorem read_eq_of {r r' : SelectStationRole} (hw : r.word = r'.word)
    (hc : r.column.val = r'.column.val) : r.trace.row.b = r'.trace.row.b := by
  have h1 := read_at (r := r) (congrArg Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits
      hw) hc
  have h2 := read_at (r := r') rfl rfl
  rw [h2] at h1
  exact (Option.some.inj h1).symm

/-- An even read-zero station at slot `≥ 8` has reached its choice slot. -/
theorem choiceReached_of_eight (r : SelectStationRole) (hodd : r.odd = false)
    (hb : r.trace.row.b = false) (h8 : 8 ≤ r.slot.val) : r.choiceReached = true := by
  have key : ∀ (o b : Bool), o = false → b = false →
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side o).slots b r.trace.row.bp).take
        (r.slot.val+1)).any (fun slot => decide (slot.2.2 =
            Tile.Construction.Select.Select.Mode.choice)) = true := by
    intro o b ho hb'
    subst ho; subst hb'
    have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem r.side r.trace.row.bp
    have h8' : (((Tile.Construction.Family.Select.evenData r.side).slots false r.trace.row.bp).take
        (r.slot.val+1))[8]? =
        some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
          Tile.Construction.Native.SelectClassifier.commitKind r.side false r.trace.row.bp,
          Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
      rw [List.getElem?_take_of_lt (by omega)]
      exact hget
    apply List.any_eq_true.mpr
    exact ⟨_, List.mem_of_getElem? h8', by simp⟩
  unfold SelectStationRole.choiceReached
  exact key r.odd r.trace.row.b hodd hb

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **Every earlier slot of the same column is an ancestor station with the same
written prefix**, and from slot 8 of an even read-zero row on, with the same row. -/
theorem slot_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ i ≤ role.slot.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = role.column.val ∧ role'.slot.val = i ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix = role.trace.writtenPrefix ∧
        (role.odd = false → role.trace.row.b = false → 8 ≤ i →
          role'.trace.row = role.trace.row) := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc i hi
  by_cases heq : i = role.slot.val
  · exact ⟨child, role, choice, .refl, hsrc, rfl, heq.symm, rfl, rfl, rfl, rfl, rfl,
      fun _ _ _ => rfl⟩
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, hwp, hrow⟩ | ⟨hslot, -⟩
        · have hcol : role.column.val = before.column.val := by
            rcases hstep with ⟨-, h⟩ | ⟨h, -⟩
            · exact h
            · omega
          obtain ⟨anc, r', c', hanc, hreg, hcol', hslot', hw', hs', ho', hf', hwp', hrow'⟩ :=
            ih _ hlt parent rfl before oldChoice hps i (by omega)
          refine ⟨anc, r', c', hanc.tail hpc, hreg, hcol'.trans hcol.symm, hslot',
            hw'.trans hw, hs'.trans hs, ho'.trans ho, hf'.trans hf, hwp'.trans hwp, ?_⟩
          intro hodd hb h8
          have hodd' : before.odd = false := ho.trans hodd
          have hb' : before.trace.row.b = false :=
            (read_eq_of hw hcol.symm).trans hb
          have hbr : before.trace.row = role.trace.row := by
            rcases hrow with h | h
            · exact h
            · have := choiceReached_of_eight before hodd' hb' (by omega)
              rw [h] at this
              cases this
          exact (hrow' hodd' hb' h8).trans hbr
        · omega

/-- **Every earlier column `c` has an ancestor station at its last slot whose
written bit is entry `c` of the descendant's written prefix.** -/
theorem column_ancestor_trace (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∀ c < role.column.val,
      ∃ (anc : history.NonseedOccurrence) (role' : SelectStationRole)
        (choice' : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw anc child ∧ (ancestry.registration anc).source = .selectStation role' choice' ∧
        role'.column.val = c ∧
        role'.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role'.side
            role'.odd).slots
          role'.trace.row.b role'.trace.row.bp).length ∧
        role'.word = role.word ∧ role'.side = role.side ∧ role'.odd = role.odd ∧
        role'.frame = role.frame ∧
        role'.trace.writtenPrefix ++ [role'.trace.row.bp] <+: role.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc c hc
  obtain ⟨a0, r0, c0, hanc0, hreg0, hcol0, hslot0, hw0, hs0, ho0, hf0, hwp0, -⟩ :=
    slot_ancestor_trace ancestry child role choice hsrc 0 (Nat.zero_le _)
  have hle0 := anc_rank_le hanc0
  rcases ancestry.source_edge a0 with hinit | ⟨parent, href, hedge⟩
  · rw [hreg0] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent a0 := href
    have hlt := parentOf_rank_lt hpc
    rw [hreg0] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame column first =>
        omega
    | selectStation before _ oldChoice _ edge =>
        obtain ⟨hw, hs, ho, hf, hstep⟩ := stationEdge_facts edge
        rcases stationEdge_trace edge with ⟨hslot, -, -⟩ | ⟨-, hwp⟩
        · omega
        · rcases hstep with ⟨hslot', -⟩ | ⟨-, hcol, hlast⟩
          · omega
          · have hpre : before.trace.writtenPrefix ++ [before.trace.row.bp] <+:
                role.trace.writtenPrefix := by
              rw [← hwp0, hwp]
            by_cases hcb : c = before.column.val
            · exact ⟨parent, before, oldChoice, (hanc0.head hpc), hps, hcb.symm, hlast,
                hw.trans hw0, hs.trans hs0, ho.trans ho0, hf.trans hf0, hpre⟩
            · rw [← hn] at ih
              obtain ⟨anc, r', c', hanc, hreg, hcol', hlast', hw', hs', ho', hf', hpre'⟩ :=
                ih _ (by omega) parent rfl before oldChoice hps c (by omega)
              exact ⟨anc, r', c', hanc.trans (hanc0.head hpc), hreg, hcol', hlast',
                hw'.trans (hw.trans hw0), hs'.trans (hs.trans hs0), ho'.trans (ho.trans ho0),
                hf'.trans (hf.trans hf0),
                hpre'.trans ((List.prefix_append _ _).trans hpre)⟩

/-- The written prefix of a station has its column's length. -/
theorem writtenPrefix_length (r : SelectStationRole) :
    r.trace.writtenPrefix.length = r.column.val := by
  rw [r.trace.path.length, List.length_take, Nat.min_eq_left (Nat.le_of_lt r.column.isLt)]

end

end Tile.Construction.Select.Trace



end

-- source: Tile.Construction.Return.Take
section

set_option autoImplicit false

namespace Tile.Construction.Return.Take

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem outputPath_unique {D : Tile.Construction.Select.Select.Data} (hW : D.WF) :
    ∀ {s : Nat} {input out : List Bool} {t : Nat}, OutputPath D s input out t →
      ∀ {out' : List Bool} {t' : Nat}, OutputPath D s input out' t' → out = out' → t = t' := by
  intro s input out t h
  induction h with
  | nil s => intro out' t' h' _; cases h'; rfl
  | cons s b bs out t r hr hs hb hk h ih =>
    intro out' t' h' hout
    cases h' with
    | cons _ _ _ out₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst heq
      exact ih h₂ (List.cons.inj hout).2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem cbpData_even {side : Fin 4} {odd : Bool} (h : odd = false) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd =
        Tile.Construction.Family.Select.evenData side := by
  rw [h]; rfl

/-- The choice slot 8 of an even read-zero row. -/
theorem slot_eight (side : Fin 4) (odd b bp : Bool) (ho : odd = false) (hb : b = false) :
    ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)[8]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind side false bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
  subst ho; subst hb
  exact Tile.Construction.Native.SelectClassifier.even_commit_getElem side bp

end

end Tile.Construction.Return.Take



end

-- source: Tile.Construction.Transport.SenderCommit
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- A proper ancestor is strictly earlier. -/
theorem rank_lt_of_anc_ne {a b : history.NonseedOccurrence} (h : Anc raw a b) (hne : a ≠ b) :
    history.rank a < history.rank b := by
  rcases h.cases_tail with heq | ⟨c, hac, hcb⟩
  · exact absurd heq.symm hne
  · exact lt_of_le_of_lt (anc_rank_le hac) (parentOf_rank_lt hcb)

end

end Tile.Construction.Transport.SenderCommit



end

-- source: Tile.Construction.Tower.Outputs
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Outputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.SenderCommit

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- No slot before index 8 of an even read-zero row is a choice slot. -/
theorem no_choice_before_eight (side : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData side).slots false bp).take 8).any
        Tile.Construction.Tower.ChoiceCut.isChoice = false := by
  fin_cases side <;> cases bp <;> rfl

section Complete

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **A registered even read-zero station at slot 8 retains its own birth as choice.** -/
theorem take_choice_self (ancestry : AuthenticatedAncestry raw) (a : history.NonseedOccurrence)
    (r : SelectStationRole) (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hreg : (ancestry.registration a).source = .selectStation r c)
    (hodd : r.odd = false) (hb : r.trace.row.b = false) (hslot : r.slot.val = 8) :
    c = some (.birth (history.rank a)) := by
  have hbound := (ancestry.registration a).choice_bound
  have hnode := (ancestry.registration a).node_eq
  rw [hreg] at hbound hnode
  change r.ChoiceBinding history a c at hbound
  change (r.position, r.tile) = ((history.placement a).position, (history.placement a).tile)
    at hnode
  obtain ⟨hpos, htile⟩ := Prod.mk.inj hnode
  cases c with
  | none =>
    change r.choiceReached = false at hbound
    rw [Tile.Construction.Select.Trace.choiceReached_of_eight r hodd hb (by omega)] at hbound
    cases hbound
  | some ref =>
    obtain ⟨i, hi, hmode, hbind, -⟩ := hbound
    have hi8 : i.val = 8 := by
      by_contra hne
      have hlt : i.val < 8 := by omega
      have hget : (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
          r.trace.row.b
          r.trace.row.bp).take 8)[i.val]? =
          some (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
              r.trace.row.b
            r.trace.row.bp).get i) := by
        rw [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem i.isLt]
        rfl
      have hany : (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots
          r.trace.row.b
          r.trace.row.bp).take 8).any Tile.Construction.Tower.ChoiceCut.isChoice = true :=
        List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hget, by
          unfold Tile.Construction.Tower.ChoiceCut.isChoice
          rw [hmode]
          rfl⟩
      rw [Tile.Construction.Return.Take.cbpData_even hodd, hb, no_choice_before_eight] at hany
      cases hany
    have hi' : i = r.slot := Fin.ext (by omega)
    subst hi'
    change history.Binds ref r.position r.tile at hbind
    rw [hpos, htile] at hbind
    cases ref with
    | seed q =>
      obtain ⟨hq, hs⟩ := hbind
      rw [hq, Tile.Construction.Tower.Sites.history_nonseed history a] at hs
      cases hs
    | birth m =>
      change history.lookup m = some ((history.placement a).position, (history.placement a).tile)
        at hbind
      obtain ⟨z, hz, hzpos, -⟩ := Tile.Construction.Tower.BindingReindex.lookup_some history hbind
      have hza : z = a := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position history
          hzpos
      subst hza
      rw [hz]

/-- `Tile.Construction.Transport.SenderCommit.return_station_anc` with the frame kept. -/
theorem return_station_frame (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      ∃ (fin : history.NonseedOccurrence) (r : SelectStationRole)
        (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
        Anc raw fin child ∧
        (ancestry.registration fin).source = .selectStation r c ∧
        r.word = role.word ∧ r.side = role.side ∧ r.odd = role.odd ∧ r.frame = role.frame ∧
        r.column.val = role.exit.column.val ∧
        r.trace.writtenPrefix = role.exit.trace.writtenPrefix := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | selectReset before _ _ edge =>
        obtain ⟨hw, hs, ho, hf, hcol, -, -, hwp, -⟩ := edge
        exact ⟨parent, before, _, Relation.ReflTransGen.single hpc, hps, hw, hs, ho, hf, hcol,
          hwp⟩
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, hcol, -, -, -, hwp, -⟩ := edge
        obtain ⟨fin, r, c, hanc, hreg, hw', hs', ho', hf', hcol', hwp'⟩ :=
          ih _ hlt parent rfl before choice hps
        exact ⟨fin, r, c, hanc.tail hpc, hreg, hw'.trans hw, hs'.trans hs, ho'.trans ho,
          hf'.trans hf, hcol'.trans hcol, hwp'.trans hwp⟩

/-- **The TAKE of a registered SELECT return, as the prior root binding needs it**
(`Tile.Construction.Transport.SenderCommit.return_take_anc` with the choice, written prefix, side
and frame): a strictly earlier registered semantic TAKE station with its own birth as the retained
choice, the return's word, its written prefix plus written bit a prefix of the exit output, and the
return's side, parity and frame. -/
theorem return_take_prior_proof (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (role : SelectReturnRole)
    (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source = .selectReturn role choice)
    (hodd : role.odd = false) (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s) :
    ∃ (a : history.NonseedOccurrence) (sr : SelectStationRole),
      Anc raw a child ∧ history.rank a < history.rank child ∧
      (ancestry.registration a).source = .selectStation sr (some (.birth (history.rank a))) ∧
      sr.IsTake ∧ sr.word = role.word ∧
      sr.trace.writtenPrefix ++ [sr.trace.row.bp] <+: role.exit.output ∧
      sr.side = role.side ∧ sr.odd = role.odd ∧ sr.frame = role.frame := by
  set D := Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd with hDdef
  have hD : D = Tile.Construction.Family.Select.evenData role.side :=
      Tile.Construction.Return.Take.cbpData_even hodd
  have hW : D.WF := by rw [hD]; exact Tile.Construction.Select.ExitTake.evenData_wf role.side
  set v := role.word.bits
  set L := role.exit.column.val
  set ex := role.exit.trace
  -- the exit's own option path and its named TAKE column
  obtain ⟨events, hev⟩ := Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath namedTakeB
      ex.path
  have hL : L + 1 = v.length := role.exit.final
  have hbL : v[L]? = some ex.row.b := by
    rw [ex.read_eq]; exact List.getElem?_eq_getElem role.exit.column.isLt
  obtain ⟨c, hc⟩ : ∃ c : Nat, events[c]? = some true := by
    have hev' := hev
    rw [← hDdef, hD] at hev'
    have hr := ex.row_mem
    change ex.row ∈ D.rows at hr
    rw [hD] at hr
    have hlive := role.exit.live
    change D.keyOf ex.row.t = _ at hlive
    rw [hD] at hlive
    refine Tile.Construction.Select.ExitTake.exit_took code hcode role.side W v p s hEnc L hL _
        events
      ex.state hev' ex.row hr ex.source_eq hbL ?_
    rw [hlive]
    cases role.exit.key <;> decide
  have hclen : c < L := by
    have h1 := (List.getElem?_eq_some_iff.mp hc).1
    have h2 := hev.lengths.2
    rw [List.length_take, Nat.min_eq_left (by omega)] at h2
    omega
  -- split the exit path at column c
  have hsplit : v.take L = v.take c ++ (v.drop c).take (L - c) := by
    calc v.take L = v.take (c + (L - c)) := by rw [Nat.add_sub_cancel' (Nat.le_of_lt hclen)]
      _ = v.take c ++ (v.drop c).take (L - c) := List.take_add
  have hcv : c < v.length := by omega
  obtain ⟨m, hm⟩ : ∃ m, L - c = m + 1 := ⟨L - c - 1, by omega⟩
  have hrest : (v.drop c).take (L - c) = v[c] :: (v.drop (c+1)).take m := by
    rw [List.drop_eq_getElem_cons hcv, hm, List.take_succ_cons]
  rw [hsplit, hrest] at hev
  obtain ⟨u1, o₁, o₂, e₁, e₂, hout, hevs, h₁, h₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split _ _ _ _ _ _ hev
  have hl₁ := h₁.lengths
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hcv)] at hl₁
  cases h₂ with
  | cons _ _ _ out2 ev2 _ r1 hr1 hs1 hb1 hk1 _ =>
  have hnamed : namedTakeB u1 v[c] r1.bp r1.t = true := by
    rw [hevs, List.getElem?_append_right (by omega), show c - e₁.length = 0 by omega] at hc
    exact Option.some.inj hc
  -- the final station and the last-slot station of column c
  obtain ⟨fin, rf, cf, hancf, hfin, hwf, hsf, hof, hff, hcolf, hwpf⟩ :=
    return_station_frame ancestry child role choice hsrc
  obtain ⟨anc, r', c', hanc', hreg', hcol', hlast', hw', hs', ho', hf', hpre⟩ :=
    Tile.Construction.Select.Trace.column_ancestor_trace ancestry fin rf cf hfin c
        (by rw [hcolf]; exact hclen)
  have hpre0 := hpre
  have hw : r'.word = role.word := hw'.trans hwf
  have hsd : r'.side = role.side := hs'.trans hsf
  have hod : r'.odd = role.odd := ho'.trans hof
  have hfr : r'.frame = role.frame := hf'.trans hff
  -- its written prefix and bit are those of the exit path at column c
  have hwplen : r'.trace.writtenPrefix.length = c := by
    rw [Tile.Construction.Select.Trace.writtenPrefix_length, hcol']
  have hexwp : ex.writtenPrefix = o₁ ++ r1.bp :: out2 := hout
  rw [hwpf, hexwp] at hpre
  obtain ⟨tl, htl⟩ := hpre
  rw [List.append_assoc, List.singleton_append] at htl
  have hinj := List.append_inj htl (by rw [hwplen]; omega)
  have hwpo : r'.trace.writtenPrefix = o₁ := hinj.1
  have hbp : r'.trace.row.bp = r1.bp := (List.cons.inj hinj.2).1
  -- the station's own path ends where the exit path is at column c
  have hp' : OutputPath D 3 (v.take c) r'.trace.writtenPrefix r'.trace.state := by
    have h0 := r'.trace.path
    have hI : r'.word.bits.take r'.column.val = v.take c := by rw [hcol', hw]
    have hDD : Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
        rw [hsd, hod]
    rw [hI, hDD] at h0
    exact h0
  have hu1 : u1 = r'.trace.state :=
    Tile.Construction.Return.Take.outputPath_unique hW h₁.output hp' hwpo.symm
  have hr'mem : r'.trace.row ∈ D.rows := by
    have h0 := r'.trace.row_mem
    have hDD : Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd = D := by
        rw [hsd, hod]
    rw [hDD] at h0
    exact h0
  have hbit : v[c]? = some r'.trace.row.b :=
    Tile.Construction.Select.Trace.read_at (r := r') (congrArg
        Tile.Construction.Passes.Out.OutgoingSource.WordVersion.bits hw) hcol'
  have hbit' : r1.b = r'.trace.row.b := by
    rw [hb1]
    rw [List.getElem?_eq_getElem hcv] at hbit
    exact Option.some.inj hbit
  have hrow : r1 = r'.trace.row :=
    Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r'.trace.row r1 hr'mem hr1
      (by rw [hs1, hu1, r'.trace.source_eq]) hbit' hbp.symm
  have htake : namedTakeB r'.trace.row.s r'.trace.row.b r'.trace.row.bp r'.trace.row.t = true := by
    have h1 : namedTakeB r1.s r1.b r1.bp r1.t = true := by rw [hs1, hb1]; exact hnamed
    rw [← hrow]; exact h1
  obtain ⟨-, -, -, -, hb0, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names _ _ _ _
      htake
  have hodd' : r'.odd = false := hod.trans hodd
  -- its slot-8 ancestor is the TAKE station
  have h8len : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r'.side r'.odd).slots
      r'.trace.row.b
      r'.trace.row.bp).length :=
    (List.getElem?_eq_some_iff.mp (Tile.Construction.Return.Take.slot_eight _ _ _ _ hodd' hb0)).1
  obtain ⟨a8, r'', c'', hanc8, hreg8, -, hslot8, hw8, hs8, ho8, hf8, hwp8, hrow8⟩ :=
    Tile.Construction.Select.Trace.slot_ancestor_trace ancestry anc r' c' hreg' 8 (by omega)
  have hrow'' : r''.trace.row = r'.trace.row := hrow8 hodd' hb0 le_rfl
  have ho'' : r''.odd = false := ho8.trans hodd'
  have hb'' : r''.trace.row.b = false := by rw [hrow'']; exact hb0
  have hcs : c'' = some (.birth (history.rank a8)) :=
    take_choice_self ancestry a8 r'' c'' hreg8 ho'' hb'' hslot8
  rw [hcs] at hreg8
  have hancA : Anc raw a8 child := (hanc8.trans hanc').trans hancf
  have hne : a8 ≠ child := by
    intro h
    rw [h, hsrc] at hreg8
    cases hreg8
  refine ⟨a8, r'', hancA, rank_lt_of_anc_ne hancA hne, hreg8, ⟨?_, ?_⟩, by rw [hw8, hw], ?_,
    hs8.trans hsd, ho8.trans hod, hf8.trans hfr⟩
  · have h := Tile.Construction.Return.Take.slot_eight r''.side r''.odd r''.trace.row.b
      r''.trace.row.bp ho'' hb''
    rw [← hslot8] at h
    rw [List.get_eq_getElem, (List.getElem_eq_iff r''.slot.isLt).mpr h]
  · rw [hrow'']; exact htake
  · -- the TAKE's written prefix and bit, a prefix of the exit output
    rw [hwp8, hrow'']
    have h1 : r'.trace.writtenPrefix ++ [r'.trace.row.bp] <+: role.exit.trace.writtenPrefix := by
      rw [← hwpf]; exact hpre0
    exact h1.trans (List.prefix_append _ _)

end Complete

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end Tower

end

end Tile.Construction.Tower.Outputs



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Tower in
open Tile.Construction.Tower.Outputs in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Invariant.ParentPresent in
open Tile.Construction.Invariant.SourceAncestry in
open Tile.Construction.Prefix.DecoderWitness in
open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB) in
open Classical in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (role : SelectReturnRole)
    (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source = .selectReturn role choice)
    (hodd : role.odd = false) (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s),
    ∃ (a : history.NonseedOccurrence) (sr : SelectStationRole),
      Anc raw a child ∧ history.rank a < history.rank child ∧
      (ancestry.registration a).source = .selectStation sr (some (.birth (history.rank a))) ∧
      sr.IsTake ∧ sr.word = role.word ∧
      sr.trace.writtenPrefix ++ [sr.trace.row.bp] <+: role.exit.output ∧
      sr.side = role.side ∧ sr.odd = role.odd ∧ sr.frame = role.frame :=
  @Tile.Construction.Tower.Outputs.return_take_prior_proof
end
