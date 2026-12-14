-- Prove2me | Definitions.hex_f2.hex_9a.Def_DSubmissionCubePlanEventsRAM
-- name    : DSubmissionCubePlanEventsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:50:27.421819+00:00
-- url     : https://prove2.me/theorems/f29a64d5-370e-5181-acc3-757b190a794f
-- title:
--   D module Submission.Cube.PlanEventsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_51.hex_25.Def_DSubmissionCubePlanEventsMath
import Definitions.hex_34.hex_c5.Def_DSubmissionMultiscalePlanCanParams
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_b6.hex_cc.Def_DSubmissionCompilerLayout
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # The event-table planner in the `Dry` layer

`Dry`/`Grain` derivations (`Submission/Compiler/{Judgment,Layout}.lean`, used as in
`Submission/Multiscale/PlanCan{Params,List}.lean`) of the numeric normal forms of
`Cube.PlanEvents` (`PlanEventsMath.lean`).

The derivations are generic in the bench: `Dim b S M` says that the cube dimension `M i` is a
`Grain` of `b` under the measure `S`, and that `2^(M i)` is small both for the measure `S`
and for the word bound `b.size`. Then
* `nEdgesG`, `rankG`, `posG`: the edge count, the rank of a candidate (a count over the
  `2^M·M` candidates) and the candidate of rank `e` (a bounded search of the candidates);
* `upTapeD`, `downTapeD`: the ascending and descending edge tapes (`downTapeD` reads a bound
  ascending tape);
* `evTape_dry`: the event tape of **any** derivable edge tape (`lastD`, `nextD`: orientation
  loops; `flagD`: the flag word). It needs only the length of the edge tape to be small;
* `tables_dry`: the ascending and descending event tables
  `(Design.table (upEdges (M i)), Design.table (downEdges (M i)))`;
  `passTables_dry`: the tape `[up, down, up]` of the three passes.

All costs are polynomial in `S`: the rank selection is `O(N²)` comparisons per entry and the
flag loops are `O(N)` per entry, `N = 2^M·M`. -/

namespace Cube.PlanEvents
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open Multiscale.PlanCanList (count_grain findD_grain countP_range_le)
open Multiscale.PlanCanParams (grain_sub grain_lift sumG)
open Bench

noncomputable section

/-- An edge tape entry `(src, dst, sym)`. -/
abbrev E3 : Ty := p w (p w w)

universe U V
variable {ι : Type U} {κ : Type V} {b : Bench false ι} {S M : ι → ℕ}

/-! ## Generic word tests -/

theorem eqT_zero (x y : ℕ) : (if x < y then 1 else 0) + (if y < x then 1 else 0) = 0 ↔ x = y := by
  rcases lt_trichotomy x y with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

theorem eqD {x y : ι → ℕ} (hx : b.Dry S w x) (hy : b.Dry S w y) :
    b.Dry S w fun i => (if x i < y i then 1 else 0) + (if y i < x i then 1 else 0) :=
  PolyCan.wadd (PolyCan.wlt hx hy) (PolyCan.wlt hy hx)
    ((Small.const _ 2).mono fun i => by split_ifs <;> omega)

theorem iteEqD {t : Ty} {x y : ι → ℕ} {u v : ι → T t} (hx : b.Dry S w x) (hy : b.Dry S w y)
    (hu : b.Dry S t u) (hv : b.Dry S t v) : b.Dry S t fun i => if x i = y i then u i else v i :=
  (Dry.branch (eqD hx hy) hu hv).congr fun i => by
    by_cases hxy : x i = y i
    · rw [if_pos ((eqT_zero _ _).2 hxy), if_pos hxy]
    · rw [if_neg (fun h => hxy ((eqT_zero _ _).1 h)), if_neg hxy]

theorem eqG {x y : ι → ℕ} (hx : b.Dry S w x) (hy : b.Dry S w y) :
    b.Grain S fun i => if x i = y i then 1 else 0 :=
  ⟨iteEqD hx hy (Dry.wc 1) (Dry.wc 0), (Small.const _ 1).mono fun i => by split_ifs <;> omega⟩

theorem lenD {t : Ty} {x : ι → Tape (T t)} (h : b.Dry S (a t) x) (k : Small b.size fun i => (x i).len) :
    b.Dry S w fun i => (x i).len :=
  let ⟨d, h⟩ := h; ⟨d, Can.len h k⟩

theorem and_word (u : ℕ) (hu : u ≤ 1) (q : Prop) [Decidable q] :
    (decide (u = 0) && decide q) = true ↔ (1 - u) * (if q then 1 else 0) ≠ 0 := by
  by_cases hq : q <;> rcases (show u = 0 ∨ u = 1 by omega) with h | h <;> simp [h, hq]

/-! ## The event tape of an edge tape -/

section Events
variable {D : ι → Tape (ℕ × ℕ × ℕ)}

theorem oND {j s : ι → ℕ} (hD : b.Dry S (a E3) D) (hj : b.Dry S w j) (hs : b.Dry S w s) :
    b.Dry S w fun i => oN (D i) (j i) (s i) := by
  have hx := Dry.look hD hj
  exact (iteEqD (Dry.fst hx) hs (Dry.wc 2) (iteEqD (Dry.fst (Dry.snd hx)) hs (Dry.wc 1) (Dry.wc 0))).congr
    fun i => rfl

theorem lastD {s n : ι → ℕ} (hD : b.Dry S (a E3) D) (hs : b.Dry S w s) (hn : b.Grain S n)
    (hnS : Small S n) : b.Dry S w fun i => lastN (D i) (s i) (n i) := by
  let x : ι → ℕ → T w := fun i j => lastN (D i) (s i) j
  have ins := Instant.climbs (t := w) b n x
  have hD' := Dry.transfer hD ins
  have hs' := Dry.transfer hs ins
  have hj := (strideG hn x).dry
  have tok := Dry.token b n S x
  have o := oND hD' hj hs'
  exact cycleG hn hnS x ((Dry.wc 0).congr fun i => rfl) ((Dry.branch o tok o).congr fun d => rfl)

theorem nextD {n s L : ι → ℕ} (hD : b.Dry S (a E3) D) (hn : b.Dry S w n) (hs : b.Dry S w s)
    (hL : b.Grain S L) (hLS : Small S L) : b.Dry S w fun i => nextN (D i) (n i) (s i) (L i) := by
  let x : ι → ℕ → T w := fun i j => nextN (D i) (n i) (s i) j
  have ins := Instant.climbs (t := w) b L x
  have hD' := Dry.transfer hD ins
  have hs' := Dry.transfer hs ins
  have hn' := Dry.transfer hn ins
  have hj := (strideG hL x).dry
  have tok := Dry.token b L S x
  have o := oND hD' hj hs'
  have inner := Dry.branch (PolyCan.wlt hn' hj) (Dry.wc 0) o
  refine cycleG hL hLS x ((Dry.wc 0).congr fun i => rfl) ((Dry.branch tok inner tok).congr fun d => ?_)
  show _ = nextN _ _ _ (d.j + 1)
  rw [nextN]
  by_cases h : n d.i < d.j <;> simp [h, x]

theorem flagD {n : ι → ℕ} (hD : b.Dry S (a E3) D) (hn : b.Grain S n) (hnS : Small S n)
    (hL : b.Grain S fun i => (D i).len) (hLS : Small S fun i => (D i).len) :
    b.Dry S w fun i => flagN (D i) (n i) := by
  have hx := Dry.look hD hn.dry
  have l1 := lastD hD (Dry.fst hx) hn hnS
  have l2 := lastD hD (Dry.fst (Dry.snd hx)) hn hnS
  have n3 := nextD hD hn.dry (Dry.fst (Dry.snd hx)) hL hLS
  have f1 := iteEqD l1 (Dry.wc 2) (Dry.wc 0) (Dry.wc 1)
  have f2 := iteEqD l2 (Dry.wc 1) (Dry.wc 0) (Dry.wc 2)
  have f3 := iteEqD n3 (Dry.wc 1) (Dry.wc 0) (Dry.wc 4)
  have f12 := PolyCan.wadd f1 f2 ((Small.const _ 3).mono fun i => by split_ifs <;> omega)
  exact Dry.congr (PolyCan.wadd f12 f3 ((Small.const _ 7).mono fun i => by split_ifs <;> omega))
    fun i => rfl

theorem evTape_core (hD : b.Dry S (a E3) D) (hlB : Small b.size fun i => (D i).len)
    (hlS : Small S fun i => (D i).len) : b.Dry S (a Design.Ev) fun i => evTape (D i) := by
  have hL : b.Grain S fun i => (D i).len := ⟨lenD hD hlB, hlB⟩
  let c := b.scan fun i => (D i).len
  have ins : c.Instant b During.i := Instant.scan b _
  have hD' := Dry.transfer hD ins
  have hn := chopG hL
  have hnS : Small (fun d : During (fun i => (D i).len) => S d.i) During.j :=
    (hlS.reindex During.i).mono fun d => d.hj.le
  have hL' := grain_lift (n := fun i => (D i).len) hL
  have hlS' : Small (fun d : During (fun i => (D i).len) => S d.i) fun d => (D d.i).len :=
    hlS.reindex During.i
  have hx := Dry.look hD' hn.dry
  have fl := flagD hD' hn hnS hL' hlS'
  have ent := ((Dry.fst hx).pair (Dry.fst (Dry.snd hx))).pair ((Dry.snd (Dry.snd hx)).pair fl)
  exact (arrayG hL hlS (fun i n => ((((D i).look n (0, 0, 0)).1, ((D i).look n (0, 0, 0)).2.1),
    (((D i).look n (0, 0, 0)).2.2, flagN (D i) n))) ent).congr fun i => rfl

/-- **The event tape of a derivable edge tape** (the edge tape is computed once and bound). -/
theorem evTape_dry (hD : b.Dry S (a E3) D) (hlB : Small b.size fun i => (D i).len)
    (hlS : Small S fun i => (D i).len) : b.Dry S (a Design.Ev) fun i => evTape (D i) :=
  PolyCan.bind hD (evTape_core (b := b.extend (a E3) D) PolyCan.second hlB hlS)

end Events

/-! ## The cube dimension and the candidates -/

/-- The bench knows the cube dimension `M`, and `2^M` is small for the measure and the words. -/
structure Dim (b : Bench false ι) (S M : ι → ℕ) : Prop where
  grain : b.Grain S M
  sS : Small S fun i => 2 ^ M i
  sB : Small b.size fun i => 2 ^ M i

namespace Dim
variable (h : Dim b S M)
include h

theorem mS : Small S M := h.sS.mono fun _ => Nat.lt_two_pow_self.le
theorem mB : Small b.size M := h.sB.mono fun _ => Nat.lt_two_pow_self.le
theorem pow : b.Grain S fun i => 2 ^ M i := Grain.twoPow h.grain h.mS h.sB
theorem nS : Small S fun i => nCodes (M i) := h.sS.mul h.mS
theorem nB : Small b.size fun i => nCodes (M i) := h.sB.mul h.mB
theorem codes : b.Grain S fun i => nCodes (M i) := h.pow.mul h.grain

end Dim

theorem Dim.transfer {q : Bench false κ} {S M : κ → ℕ} (h : Dim q S M) {f : ι → κ}
    (g : b.Instant q f) : Dim b (fun i => S (f i)) (fun i => M (f i)) :=
  ⟨h.grain.transfer g, h.sS.reindex f, (h.sB.reindex f).trans g.covers⟩

theorem Dim.scan (h : Dim b S M) (n : ι → ℕ) : Dim (b.scan n) (fun d => S d.i) (fun d => M d.i) :=
  Dim.transfer h (Instant.scan b n)

theorem pos_of_lt_nCodes {m c : ℕ} (h : c < nCodes m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [nCodes] at h
  · exact hm

section Candidates
variable (h : Dim b S M)
include h

theorem bitG {x j : ι → ℕ} (hx : b.Grain S x) (hj : b.Grain S j) (hjm : ∀ i, j i ≤ M i) :
    b.Grain S fun i => bitN (x i) (j i) :=
  ((hx.div (Grain.twoPow hj (h.mS.mono hjm)
    (h.sB.mono fun i => Nat.pow_le_pow_right (by norm_num) (hjm i)))).residue (Grain.wc 2)).congr
    fun _ => rfl

theorem pcG {y n : ι → ℕ} (hy : b.Grain S y) (hn : b.Grain S n) (hnm : ∀ i, n i ≤ M i) :
    b.Grain S fun i => pcN (y i) (n i) :=
  sumG hn (h.mS.mono hnm) (fun i j => bitN (y i) j)
    (bitG (h.scan n) (grain_lift hy) (chopG hn) fun d => d.hj.le.trans (hnm d.i)).dry
    (h.mB.mono fun i => (pcN_le _ _).trans (hnm i))

theorem keyG {y j : ι → ℕ} (hy : b.Grain S y) (hj : b.Grain S j) (hjm : ∀ i, j i ≤ M i) :
    b.Grain S fun i => keyN (M i) (y i) (j i) := by
  have p1 := pcG h hy hj hjm
  have p2 := pcG h hy h.grain fun _ => le_rfl
  have a1 := grain_sub (grain_sub (((Grain.wc 2).mul p1).add ((Grain.wc 2).mul h.grain)) hj) p2
  exact (((((a1.mul (Grain.wc 2)).add (hj.residue (Grain.wc 2))).mul h.grain).add hj).mul
    h.pow |>.add hy).congr fun _ => rfl

omit h in
theorem mod_le_of_lt {c : ι → ℕ} (hlt : ∀ i, c i < nCodes (M i)) (i : ι) : c i % M i ≤ M i :=
  (Nat.mod_lt _ (pos_of_lt_nCodes (hlt i))).le

theorem validG {c : ι → ℕ} (hc : b.Grain S c) (hlt : ∀ i, c i < nCodes (M i)) :
    b.Grain S fun i => bitN (c i / M i) (c i % M i) :=
  bitG h (hc.div h.grain) (hc.residue h.grain) (mod_le_of_lt hlt)

theorem keyCG {c : ι → ℕ} (hc : b.Grain S c) (hlt : ∀ i, c i < nCodes (M i)) :
    b.Grain S fun i => keyC (M i) (c i) :=
  keyG h (hc.div h.grain) (hc.residue h.grain) (mod_le_of_lt hlt)

/-- The number of upward edges: a count over the candidates. -/
theorem nEdgesG : b.Grain S fun i => nEdges (M i) := by
  have h' := h.scan fun i => nCodes (M i)
  have j := chopG h.codes
  have v := validG h' j fun d => d.hj
  exact count_grain h.codes h.nS (fun i c => validN (M i) c) _ (grain_sub (Grain.wc 1) v).dry
    fun d => by
      unfold validN
      have := bitN_le (d.j / M d.i) (d.j % M d.i)
      simp only [decide_eq_true_eq]; omega

/-- The rank of a candidate: a count over the candidates. -/
theorem rankG {c : ι → ℕ} (hc : b.Grain S c) (hlt : ∀ i, c i < nCodes (M i)) :
    b.Grain S fun i => rankN (M i) (c i) := by
  have h' := h.scan fun i => nCodes (M i)
  have j := chopG h.codes
  have v := validG h' j fun d => d.hj
  have k1 := keyCG h' j fun d => d.hj
  have k2 := keyCG h' (grain_lift (n := fun i => nCodes (M i)) hc) fun d => hlt d.i
  exact count_grain h.codes h.nS
    (fun i c' => validN (M i) c' && decide (keyC (M i) c' < keyC (M i) (c i))) _
    ((grain_sub (Grain.wc 1) v).mul (Grain.cmp k1 k2)).dry
    fun d => and_word _ (bitN_le _ _) _

/-- The candidate of rank `e`: a bounded search over the candidates. -/
theorem posG {e : ι → ℕ} (he : b.Grain S e) : b.Grain S fun i => posN (M i) (e i) := by
  have h' := h.scan fun i => nCodes (M i)
  have j := chopG h.codes
  have v := validG h' j fun d => d.hj
  have r := rankG h' j fun d => d.hj
  have q := eqG r.dry (grain_lift (n := fun i => nCodes (M i)) he).dry
  exact findD_grain h.codes h.nS
    (fun i c => validN (M i) c && decide (rankN (M i) c = e i)) _
    ((grain_sub (Grain.wc 1) v).mul q).dry
    fun d => and_word _ (bitN_le _ _) _

end Candidates

/-! ## The edge tapes -/

theorem posN_le (m e : ℕ) : posN m e ≤ nCodes m := by
  unfold posN
  cases hf : (List.range (nCodes m)).find? (fun c => validN m c && decide (rankN m c = e)) with
  | none => simp
  | some k => exact (List.mem_range.1 (List.mem_of_find?_eq_some hf)).le

theorem nEdges_le (m : ℕ) : nEdges m ≤ nCodes m := countP_range_le _ _

theorem upTape_len (m : ℕ) : (upTape m).len = nEdges m := rfl
theorem downTape_len (m : ℕ) : (downTape m).len = nEdges m := rfl

theorem upTapeD (h : Dim b S M) : b.Dry S (a E3) fun i => upTape (M i) := by
  have hE := nEdgesG h
  have hES : Small S fun i => nEdges (M i) := h.nS.mono fun i => nEdges_le _
  have h' := h.scan fun i => nEdges (M i)
  have hpos : ∀ d : During (fun i => nEdges (M i)), 0 < M d.i := fun d =>
    pos_of_lt_nCodes (d.hj.trans_le (nEdges_le _))
  have P := posG h' (chopG hE)
  have q := P.div h'.grain
  have r := P.residue h'.grain
  have hr : ∀ d : During (fun i => nEdges (M i)), posN (M d.i) d.j % M d.i ≤ M d.i :=
    fun d => (Nat.mod_lt _ (hpos d)).le
  have pw := Grain.twoPow r (h'.mS.mono hr)
    (h'.sB.mono fun d => Nat.pow_le_pow_right (by norm_num) (hr d))
  exact (arrayG hE hES (fun i e => (posN (M i) e / M i, posN (M i) e / M i + 2 ^ (posN (M i) e % M i),
    posN (M i) e % M i)) (q.dry.pair ((q.add pw).dry.pair r.dry))).congr fun i => rfl

/-- The descending edge tape from a bound ascending one. -/
theorem downTape_of (h : Dim b S M) (hU : b.Dry S (a E3) fun i => upTape (M i)) :
    b.Dry S (a E3) fun i => downTape (M i) := by
  have hE := nEdgesG h
  have hES : Small S fun i => nEdges (M i) := h.nS.mono fun i => nEdges_le _
  have ins := Instant.scan b fun i => nEdges (M i)
  have hU' := Dry.transfer hU ins
  have hE' := grain_lift (n := fun i => nEdges (M i)) hE
  have idx := grain_sub (grain_sub hE' (Grain.wc 1)) (chopG hE)
  have hx := Dry.look hU' idx.dry
  exact (arrayG hE hES (fun i n => (((upTape (M i)).look (nEdges (M i) - 1 - n) (0, 0, 0)).2.1,
      ((upTape (M i)).look (nEdges (M i) - 1 - n) (0, 0, 0)).1,
      ((upTape (M i)).look (nEdges (M i) - 1 - n) (0, 0, 0)).2.2))
    ((Dry.fst (Dry.snd hx)).pair ((Dry.fst hx).pair (Dry.snd (Dry.snd hx))))).congr fun i => rfl

/-! ## The event tables -/

theorem tables_core (h : Dim b S M) (hU : b.Dry S (a E3) fun i => upTape (M i)) :
    b.Dry S (p (a Design.Ev) (a Design.Ev)) fun i =>
      (Design.table (Schedule.upEdges (M i)), Design.table (Schedule.downEdges (M i))) := by
  have hlB : Small b.size fun i => nEdges (M i) := h.nB.mono fun i => nEdges_le _
  have hlS : Small S fun i => nEdges (M i) := h.nS.mono fun i => nEdges_le _
  have up := evTape_dry hU hlB hlS
  have down := evTape_dry (downTape_of h hU) hlB hlS
  exact (up.pair down).congr fun i => by rw [upTable_eq, downTable_eq]

/-- **The ascending and descending event tables** of the cube of dimension `M i`, in schedule
order with their run flags (the ascending edge tape is computed once and bound). -/
theorem tables_dry (h : Dim b S M) :
    b.Dry S (p (a Design.Ev) (a Design.Ev)) fun i =>
      (Design.table (Schedule.upEdges (M i)), Design.table (Schedule.downEdges (M i))) :=
  PolyCan.bind (upTapeD h)
    (tables_core (b := b.extend (a E3) fun i => upTape (M i))
      (Dim.transfer h (Instant.extend b _)) PolyCan.second)

/-- The event tables of the three passes in temporal order: ascending, descending, ascending. -/
def passTables (m : ℕ) : Tape (Tape Design.Ev.T) :=
  Tape.tab 3 fun j => if j = 1 then Design.table (Schedule.downEdges m) else Design.table (Schedule.upEdges m)

theorem passTables_core :
    let T : ι → T (p (a Design.Ev) (a Design.Ev)) := fun i =>
      (Design.table (Schedule.upEdges (M i)), Design.table (Schedule.downEdges (M i)))
    (b.extend (p (a Design.Ev) (a Design.Ev)) T).Dry S (a (a Design.Ev)) fun i => passTables (M i) := by
  intro T
  let b1 := b.extend (p (a Design.Ev) (a Design.Ev)) T
  have tT : b1.Dry S (p (a Design.Ev) (a Design.Ev)) T := PolyCan.second
  have ins := Instant.scan b1 fun _ => 3
  have tT' := Dry.transfer tT ins
  have hj : (b1.scan fun _ => 3).Dry (fun d => S d.i) w During.j := PolyCan.second
  have ent := iteEqD hj (Dry.wc 1) (Dry.snd tT') (Dry.fst tT')
  exact (arrayG (Grain.wc 3) (Small.const _ 3) (fun i j => if j = 1 then (T i).2 else (T i).1)
    ent).congr fun i => rfl

/-- **The tape `[up, down, up]` of the event tables of the three passes.** -/
theorem passTables_dry (h : Dim b S M) : b.Dry S (a (a Design.Ev)) fun i => passTables (M i) :=
  PolyCan.bind (tables_dry h) passTables_core

end

end Cube.PlanEvents


