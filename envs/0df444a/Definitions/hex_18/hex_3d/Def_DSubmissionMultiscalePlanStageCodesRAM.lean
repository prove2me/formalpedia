-- Prove2me | Definitions.hex_18.hex_3d.Def_DSubmissionMultiscalePlanStageCodesRAM
-- name    : DSubmissionMultiscalePlanStageCodesRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:06:28.852735+00:00
-- url     : https://prove2.me/theorems/183d3e65-6e84-503d-a64f-37996efb2364
-- title:
--   D module Submission.Multiscale.PlanStageCodesRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6a.hex_2c.Def_DSubmissionMultiscalePlanStageCodesPure
import Definitions.hex_c4.hex_c4.Def_DSubmissionAdaptiveEnvelopeEngine
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Stage A1 (codes), generic `Dry` derivations

* `sufN_dry`: the tape of the mixed-radix enumeration `sufN O w 0 n`, built position by
  position (each step a `Tape.tab` of the product length).
* `greedy_dry`: the tape of `Cover.greedy` on code lists, for a cover relation given by a
  word `F i c x` (cover iff `≠ 0`) derivable on every bench above `b` (`Oracle`). The loop
  state is the pair of tapes `(remaining items, chosen codes)` (`gstep_iter`); every round
  finds the first candidate of maximal gain by an inner loop over the candidates
  (`best_take_succ`), counts gains with `count_grain`, filters with `filter_dry`. -/

namespace Multiscale.PlanStageCodes
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Bench
open Multiscale.PlanCanList (ofList optEnc ofList_look climbs_scan count_grain filter_dry)

noncomputable section
variable {ι : Type} {b : Bench false ι} {S : ι → ℕ}

/-! ## Small helpers -/

theorem blank_w : (w : Ty).blank = (0 : ℕ) := rfl

/-- Length of a derived tape. -/
theorem dryLen {t : Ty} {x : ι → Tape (T t)} (h : b.Dry S (a t) x)
    (hs : Small b.size fun i => (x i).len) : b.Grain S fun i => (x i).len :=
  ⟨let ⟨d, h⟩ := h; ⟨d, Can.len h hs⟩, hs⟩

theorem getD_le_of_bound (L : List ℕ) (e M : ℕ) (h : ∀ x ∈ L, x ≤ M) : L.getD e 0 ≤ M := by
  rw [List.getD_eq_getElem?_getD]
  cases hL : L[e]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hL)

/-- Reading a stored list at a derived index. -/
theorem lookG {L : ι → List ℕ} {e M : ι → ℕ} (h : b.Dry S (a w) fun i => ofList 0 (L i))
    (he : b.Grain S e) (hM : Small b.size M) (hb : ∀ i, ∀ x ∈ L i, x ≤ M i) :
    b.Grain S fun i => (L i).getD (e i) 0 :=
  ⟨(Dry.look h he.dry).congr fun i => by rw [blank_w, ofList_look],
    hM.mono fun i => getD_le_of_bound _ _ _ (hb i)⟩

theorem nil_dry : b.Dry S (a w) fun _ => ofList 0 ([] : List ℕ) := by
  have hs : (b.scan fun _ => 0).Moves (fun _ => 0) w fun _ => 0 := Moves.wc 0
  exact Moves.dunes ((arrayNow (t := w) (Nick.wc 0) (fun _ _ => 0) hs).congr fun i =>
    (PlanCanList.ofList_nil 0).symm) S

theorem single_eq : ofList 0 [0] = Tape.tab 1 fun _ => (0 : ℕ) := by
  unfold ofList
  exact PlanCanList.tab_congr fun e he => by
    obtain rfl : e = 0 := by simpa using he
    rfl

theorem single_dry : b.Dry S (a w) fun _ => ofList 0 [0] := by
  have hs : (b.scan fun _ => 1).Moves (fun _ => 0) w fun _ => 0 := Moves.wc 0
  exact ((arrayNow (t := w) (Nick.wc 1) (fun _ _ => 0) hs).congr fun i =>
    single_eq.symm).dry (Small.const _ 1)

theorem self_instant {κ : Type} (q : Bench false κ) : q.Instant q id := ⟨Can.id, Small.self _⟩

theorem countP_range_getD (p : ℕ → Bool) (l : List ℕ) :
    (List.range l.length).countP (fun j => p (l.getD j 0)) = (l.filter p).length := by
  rw [PlanCanList.filter_eq_filter_range l 0 p, List.length_map, List.countP_eq_length_filter]

/-! ## The mixed-radix enumeration -/

theorem sufN_dry {n : ι → ℕ} (hn : b.Grain S n) (hk : Small S n)
    (O : ι → ℕ → List ℕ) (wt : ι → ℕ → ℕ)
    (hO : (b.scan n).Dry (fun d => S d.i) (a w) fun d => ofList 0 (O d.i d.j))
    (hw : (b.scan n).Grain (fun d => S d.i) fun d => wt d.i d.j)
    (M : ι → ℕ) (hM : Small b.size M) (hMS : Small S M)
    (hbd : ∀ i s, s ≤ n i → (sufN (O i) (wt i) 0 s).length ≤ M i ∧
      ∀ x ∈ sufN (O i) (wt i) 0 s, x ≤ M i)
    (hOl : ∀ i j, j < n i → (O i j).length ≤ M i ∧ ∀ x ∈ O i j, x ≤ M i) :
    b.Dry S (a w) fun i => ofList 0 (sufN (O i) (wt i) 0 (n i)) := by
  let F : ι → ℕ → T (a w) := fun i s => ofList 0 (sufN (O i) (wt i) 0 s)
  let c := b.climbs n (a w) F
  have isc : c.Instant (b.scan n) fun e => e := climbs_scan b n hn.small (a w) F
  have tok : c.Moves (fun _ => 0) (a w) fun e => F e.i e.j := tokenNow (t := a w) b n F
  have hMc : Small c.size fun e => M e.i := hM.reindex During.i
  have hMSc : Small (fun e : During n => S e.i) fun e => M e.i := hMS.reindex During.i
  have Ot : c.Dry (fun e => S e.i) (a w) fun e => ofList 0 (O e.i e.j) := Dry.transfer hO isc
  have wG : c.Grain (fun e => S e.i) fun e => wt e.i e.j := Grain.transfer hw isc
  have l1 : c.Grain (fun e => S e.i) fun e => (F e.i e.j).len :=
    dryLen (Moves.dunes tok _) (hMc.mono fun e => (hbd e.i e.j e.hj.le).1)
  have l2 : c.Grain (fun e => S e.i) fun e => (O e.i e.j).length :=
    dryLen Ot (hMc.mono fun e => (hOl e.i e.j e.hj).1)
  have hN := l1.mul l2
  have hNS : Small (fun e : During n => S e.i) fun e => (F e.i e.j).len * (O e.i e.j).length :=
    (hMSc.mul hMSc).mono fun e =>
      Nat.mul_le_mul (hbd e.i e.j e.hj.le).1 (hOl e.i e.j e.hj).1
  let c2 := c.scan fun e => (F e.i e.j).len * (O e.i e.j).length
  have i2 : c2.Instant c During.i := Instant.scan c _
  have j2 := chopG hN
  have hM2 : Small c2.size fun e => M e.i.i := hMc.reindex During.i
  have q1 := lookG (b := c2) (S := fun e => S e.i.i) (L := fun e : During _ => sufN (O e.i.i) (wt e.i.i) 0 e.i.j)
    (Moves.dunes (Moves.transfer tok i2) _)
    (j2.div (Grain.transfer (f := During.i) l2 i2)) hM2 fun e => (hbd e.i.i e.i.j e.i.hj.le).2
  have q2 := lookG (b := c2) (S := fun e => S e.i.i) (L := fun e : During _ => O e.i.i e.i.j) (Dry.transfer Ot i2)
    (j2.residue (Grain.transfer (f := During.i) l2 i2)) hM2 fun e => (hOl e.i.i e.i.j e.i.hj).2
  have ent := q1.add (q2.mul (Grain.transfer (f := During.i) wG i2))
  have newT := arrayG (t := w) hN hNS (fun e e' =>
    (sufN (O e.i) (wt e.i) 0 e.j).getD (e' / (O e.i e.j).length) 0 +
      (O e.i e.j).getD (e' % (O e.i e.j).length) 0 * wt e.i e.j) ent.dry
  refine cycleG hn hk F (single_dry.congr fun _ => rfl) (newT.congr fun e => ?_)
  show _ = ofList 0 (sufN (O e.i) (wt e.i) 0 (e.j + 1))
  rw [sufN_succ', zero_add, ofList_flatMap_map]
  rfl

/-! ## The greedy cover -/

/-- A word function of `(index, candidate, item)` derivable on every bench that sees `b`. -/
def Oracle (b : Bench false ι) (S : ι → ℕ) (F : ι → ℕ → ℕ → ℕ) : Prop :=
  ∀ {κ : Type} (q : Bench false κ) (f : κ → ι) (u v : κ → ℕ), q.Instant b f →
    q.Grain (fun e => S (f e)) u → q.Grain (fun e => S (f e)) v →
    q.Grain (fun e => S (f e)) fun e => F (f e) (u e) (v e)

/-- The gain of a derived candidate against a stored item list, on any bench. -/
theorem gainG {κ : Type} {q : Bench false κ} {S' : κ → ℕ} (F : κ → ℕ → ℕ → ℕ)
    (hF : ∀ {μ : Type} (r : Bench false μ) (f : μ → κ) (u v : μ → ℕ), r.Instant q f →
      r.Grain (fun e => S' (f e)) u → r.Grain (fun e => S' (f e)) v →
      r.Grain (fun e => S' (f e)) fun e => F (f e) (u e) (v e))
    (L : κ → List ℕ) (M : κ → ℕ) (hL : q.Dry S' (a w) fun e => ofList 0 (L e))
    (hM : Small q.size M) (hMS : Small S' M) (hl : ∀ e, (L e).length ≤ M e)
    (hb : ∀ e, ∀ x ∈ L e, x ≤ M e) (u : κ → ℕ) (hu : q.Grain S' u) :
    q.Grain S' fun e => Cover.gain (fun c x => decide (F e c x ≠ 0)) (L e) (u e) := by
  have hn : q.Grain S' fun e => (L e).length := dryLen hL (hM.mono hl)
  have hnS : Small S' fun e => (L e).length := hMS.mono hl
  let r := q.scan fun e => (L e).length
  have ir : r.Instant q During.i := Instant.scan q _
  have hx := lookG (b := r) (S := fun d => S' d.i) (L := fun d : During _ => L d.i) (Dry.transfer hL ir) (chopG hn)
    (hM.reindex During.i) fun d => hb d.i
  have pv := hF r During.i (fun d => u d.i) _ ir (Grain.transfer hu ir) hx
  have h := count_grain hn hnS (fun e j => decide (F e (u e) ((L e).getD j 0) ≠ 0)) _ pv.dry
    (fun d => by simp)
  exact h.congr fun e => by
    unfold Cover.gain; exact countP_range_getD (fun x => decide (F e (u e) x ≠ 0)) (L e)

theorem greedy_dry (C I : ι → List ℕ) (fuel : ι → ℕ) (F : ι → ℕ → ℕ → ℕ)
    (hC : b.Dry S (a w) fun i => ofList 0 (C i))
    (hI : b.Dry S (a w) fun i => ofList 0 (I i))
    (hfuel : b.Grain S fuel) (hfuelS : Small S fuel)
    (V : ι → ℕ) (hV : Small b.size V) (hVS : Small S V)
    (hCl : ∀ i, (C i).length ≤ V i) (hIl : ∀ i, (I i).length ≤ V i)
    (hCv : ∀ i, ∀ c ∈ C i, c ≤ V i) (hIv : ∀ i, ∀ x ∈ I i, x ≤ V i)
    (hF : Oracle b S F) :
    b.Dry S (a w) fun i =>
      ofList 0 (Cover.greedy (fun c x => decide (F i c x ≠ 0)) (C i) (fuel i) (I i)) := by
  let cv : ι → ℕ → ℕ → Bool := fun i c x => decide (F i c x ≠ 0)
  let st : ι → ℕ → List ℕ × List ℕ := fun i j => (gstep (cv i) (C i))^[j] (I i, [])
  let X : ι → ℕ → T (p (a w) (a w)) := fun i j => (ofList 0 (st i j).1, ofList 0 (st i j).2)
  have inv := fun i j => gstep_iter_inv (cv i) (C i) (I i) j
  let c := b.climbs fuel (p (a w) (a w)) X
  let S' : During fuel → ℕ := fun e => S e.i
  have ic : c.Instant b During.i := Instant.climbs b fuel X
  have tok : c.Moves (fun _ => 0) (p (a w) (a w)) fun e => X e.i e.j :=
    tokenNow (t := p (a w) (a w)) b fuel X
  have hVc : Small c.size fun e => V e.i := hV.reindex During.i
  have hVSc : Small S' fun e => V e.i := hVS.reindex During.i
  have hfc : Small c.size fun e => fuel e.i := hfuel.small.reindex During.i
  have hfSc : Small S' fun e => fuel e.i := hfuelS.reindex During.i
  have itT : c.Dry S' (a w) fun e => ofList 0 (st e.i e.j).1 := Moves.dunes tok.fst _
  have acT : c.Dry S' (a w) fun e => ofList 0 (st e.i e.j).2 := Moves.dunes tok.snd _
  have itB : ∀ e : During fuel, ∀ x ∈ (st e.i e.j).1, x ≤ V e.i :=
    fun e x hx => hIv e.i x ((inv e.i e.j).1 x hx)
  have itL : ∀ e : During fuel, (st e.i e.j).1.length ≤ V e.i :=
    fun e => (inv e.i e.j).2.1.trans (hIl e.i)
  have acB : ∀ e : During fuel, ∀ x ∈ (st e.i e.j).2, x ≤ V e.i :=
    fun e x hx => hCv e.i x ((inv e.i e.j).2.2.1 x hx)
  have acL : ∀ e : During fuel, (st e.i e.j).2.length ≤ fuel e.i :=
    fun e => (inv e.i e.j).2.2.2.trans e.hj.le
  have nI : c.Grain S' fun e => (st e.i e.j).1.length := dryLen itT (hVc.mono itL)
  have cT : c.Dry S' (a w) fun e => ofList 0 (C e.i) := Dry.transfer hC ic
  have nC : c.Grain S' fun e => (C e.i).length := dryLen cT (hVc.mono fun e => hCl e.i)
  have hnCS : Small S' fun e => (C e.i).length := hVSc.mono fun e => hCl e.i
  -- the cover oracle above `c`
  have hFc : ∀ {μ : Type} (r : Bench false μ) (f : μ → During fuel) (u v : μ → ℕ),
      r.Instant c f → r.Grain (fun e => S' (f e)) u → r.Grain (fun e => S' (f e)) v →
      r.Grain (fun e => S' (f e)) fun e => F (f e).i (u e) (v e) :=
    fun r f u v hr hu hv => hF r (fun e => (f e).i) u v (Instant.next hr ic) hu hv
  -- the best candidate: an inner loop over the candidates
  let Y : During fuel → ℕ → T (p w w) := fun e j =>
    optEnc (Cover.best (cv e.i) ((C e.i).take j) (st e.i e.j).1)
  let c3 := c.climbs (fun e => (C e.i).length) (p w w) Y
  let S3 : During (fun e : During fuel => (C e.i).length) → ℕ := fun d => S' d.i
  have i3 : c3.Instant c During.i := Instant.climbs c _ Y
  have tokY : c3.Moves (fun _ => 0) (p w w) fun d => Y d.i d.j :=
    tokenNow (t := p w w) c _ Y
  have hV3 : Small c3.size fun d => V d.i.i := hVc.reindex During.i
  have hYb : ∀ d : During (fun e : During fuel => (C e.i).length),
      (Y d.i d.j).1 ≤ 1 ∧ (Y d.i d.j).2 ≤ V d.i.i := fun d =>
    best_enc_le _ _ _ _ fun x hx => hCv d.i.i x (List.mem_of_mem_take hx)
  have y1 : c3.Grain S3 fun d => (Y d.i d.j).1 :=
    ⟨Moves.dunes tokY.fst _, (Small.const _ 1).mono fun d => (hYb d).1⟩
  have y2 : c3.Grain S3 fun d => (Y d.i d.j).2 :=
    ⟨Moves.dunes tokY.snd _, hV3.mono fun d => (hYb d).2⟩
  have cand : c3.Grain S3 fun d => (C d.i.i).getD d.j 0 :=
    lookG (b := c3) (S := S3) (Dry.transfer cT i3) (strideG nC Y) hV3 fun d => hCv d.i.i
  have gainAt : ∀ (u : During (fun e : During fuel => (C e.i).length) → ℕ),
      c3.Grain S3 u → c3.Grain S3 fun d => Cover.gain (cv d.i.i) (st d.i.i d.i.j).1 (u d) :=
    fun u hu => gainG (q := c3) (S' := S3) (fun d => F d.i.i)
      (fun r f u v hr hu hv => hFc r (fun e => (f e).i) u v (Instant.next hr i3) hu hv)
      (fun d => (st d.i.i d.i.j).1) (fun d => V d.i.i) (Dry.transfer itT i3) hV3
      (hVSc.reindex During.i) (fun d => itL d.i) (fun d => itB d.i) u hu
  have g1 := gainAt _ y2
  have g2 := gainAt _ cand
  have newY : c3.Dry S3 (p w w) fun d =>
      if (Y d.i d.j).1 = 0 then (1, (C d.i.i).getD d.j 0) else
        if (if Cover.gain (cv d.i.i) (st d.i.i d.i.j).1 (Y d.i d.j).2 <
            Cover.gain (cv d.i.i) (st d.i.i d.i.j).1 ((C d.i.i).getD d.j 0) then 1 else 0) = 0
        then Y d.i d.j else (1, (C d.i.i).getD d.j 0) :=
    Dry.branch y1.dry ((Dry.wc 1).pair cand.dry)
      (Dry.branch (g1.cmp g2).dry (Moves.dunes tokY _) ((Dry.wc 1).pair cand.dry))
  have bestE : c.Dry S' (p w w) fun e =>
      optEnc (Cover.best (cv e.i) (C e.i) (st e.i e.j).1) := by
    have h := cycleG nC hnCS Y ((Dry.wc 0).pair (Dry.wc 0) |>.congr fun e => by
      show (0, 0) = optEnc (Cover.best (cv e.i) ((C e.i).take 0) (st e.i e.j).1)
      rw [List.take_zero, best_eq]; rfl) (newY.congr fun d => by
        show _ = optEnc (Cover.best (cv d.i.i) ((C d.i.i).take (d.j + 1)) (st d.i.i d.i.j).1)
        rw [best_take_succ _ _ _ _ d.hj, optEnc_bstep])
    exact h.congr fun e => by simp only [Y, List.take_length]
  have hbB : ∀ e : During fuel,
      (optEnc (Cover.best (cv e.i) (C e.i) (st e.i e.j).1)).1 ≤ 1 ∧
      (optEnc (Cover.best (cv e.i) (C e.i) (st e.i e.j).1)).2 ≤ V e.i :=
    fun e => best_enc_le _ _ _ _ (hCv e.i)
  have flag : c.Grain S' fun e => (optEnc (Cover.best (cv e.i) (C e.i) (st e.i e.j).1)).1 :=
    ⟨bestE.fst, (Small.const _ 1).mono fun e => (hbB e).1⟩
  have cs : c.Grain S' fun e => (optEnc (Cover.best (cv e.i) (C e.i) (st e.i e.j).1)).2 :=
    ⟨bestE.snd, hVc.mono fun e => (hbB e).2⟩
  have gs := gainG (q := c) (S' := S') (fun e => F e.i) hFc (fun e => (st e.i e.j).1) (fun e => V e.i)
    itT hVc hVSc itL itB _ cs
  have prod := (flag.mul nI).mul gs
  -- the filtered items
  let cstar : During fuel → ℕ := fun e => (optEnc (Cover.best (cv e.i) (C e.i) (st e.i e.j).1)).2
  have hnIS : Small S' fun e => (st e.i e.j).1.length := hVSc.mono itL
  let r := c.scan fun e => (st e.i e.j).1.length
  have ir : r.Instant c During.i := Instant.scan c _
  have itx := lookG (b := r) (S := fun d => S' d.i) (L := fun d : During _ => (st d.i.i d.i.j).1) (Dry.transfer itT ir)
    (chopG nI) (hVc.reindex During.i) fun d => itB d.i
  have pvF := hFc r During.i (fun d => cstar d.i) _ ir (Grain.transfer cs ir) itx
  have pv := pvF.cmp (Grain.wc 1)
  have newI := filter_dry (t := w) nI hnIS
    (fun e j => !cv e.i (cstar e) ((st e.i e.j).1.getD j 0)) _ (fun e j => (st e.i e.j).1.getD j 0)
    pv.dry (fun d => by simp [cv]) itx.dry
  -- the extended choice list
  have nA : c.Grain S' fun e => (st e.i e.j).2.length := dryLen acT (hfc.mono acL)
  have nA1 := nA.add (Grain.wc 1)
  have hnA1 : Small S' fun e => (st e.i e.j).2.length + 1 :=
    (hfSc.add (Small.const _ 1)).mono fun e => by have := acL e; omega
  let r2 := c.scan fun e => (st e.i e.j).2.length + 1
  have ir2 : r2.Instant c During.i := Instant.scan c _
  have ent := Dry.branch ((chopG nA1).cmp (Grain.transfer nA ir2)).dry
    (Grain.transfer cs ir2).dry (Dry.look (Dry.transfer acT ir2) (chopG nA1).dry)
  have newA := arrayG (t := w) nA1 hnA1 (fun e e' =>
    if (if e' < (st e.i e.j).2.length then 1 else 0) = 0 then cstar e
    else (ofList 0 (st e.i e.j).2).look e' w.blank) ent
  have step := Dry.branch prod.dry (Moves.dunes tok _) (newI.pair newA)
  refine Dry.snd (cycleG hfuel hfuelS X (hI.pair nil_dry |>.congr fun i => rfl)
    (step.congr fun e => ?_)) |>.congr fun i => ?_
  · show _ = (ofList 0 (st e.i (e.j + 1)).1, ofList 0 (st e.i (e.j + 1)).2)
    have hst : st e.i (e.j + 1) = gstep (cv e.i) (C e.i) (st e.i e.j) :=
      Function.iterate_succ_apply' _ _ _
    rw [hst, gstep_eq]
    split_ifs with h0
    · rfl
    · refine Prod.ext ?_ ?_
      · show _ = ofList 0 ((st e.i e.j).1.filter _)
        conv_rhs => rw [PlanCanList.filter_eq_filter_range (st e.i e.j).1 0]
        rfl
      · show _ = ofList 0 ((st e.i e.j).2 ++ [_])
        rw [PlanCanList.ofList_concat]; rfl
  · show ofList 0 (st i (fuel i)).2 = _
    rw [gstep_iter]; rfl

end

end Multiscale.PlanStageCodes


