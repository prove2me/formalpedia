-- Prove2me | solution 1 for DynApproxIdx.Main.native_register_rectangle_witness
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:16:29.783926+00:00
-- url     : https://prove2.me/submissions/e0e8839e-c406-4233-9560-f64748957971

import Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree
import Theorems.hex_65.hex_40.Thm_DynApproxIdx_Main_RangeTree_RAM_radix_bucket_correct
import Definitions.hex_15.hex_a8.Def_DynApproxIdx_Main_RectangleWitness
import Theorems.hex_c8.hex_f5.Thm_DynApproxIdx_Main_RangeTree_canonical_rank_cover
import Definitions.hex_0c.hex_b0.Def_DynApproxIdx_Main_RectangleWitnessRegister
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
@[simp] theorem addr_eq {f l b s g k a j : ℕ} :
    addr f l b s = addr g k a j ↔ f = g ∧ l = k ∧ b = a ∧ s = j := by simp [addr,Nat.pair_eq_pair]

theorem addr_ge (f l b s : ℕ) : 128 ≤ addr f l b s := by simp [addr]

theorem cap_gt_sigma (σ : ℕ) : σ < cap σ := by
  have pos : 0 < σ+3 := by omega
  have le : σ+3 ≤ (σ+3)^8 := by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 8)
  exact lt_of_lt_of_le (by omega : σ < σ+3) le

theorem words_point_le {pts : Points} {σ} (hw : BoundedWords (pointWords pts) σ) :
    pts.length ≤ σ ∧ ∀ p ∈ pts, p.1 ≤ σ ∧ p.2.1 ≤ σ ∧ p.2.2 ≤ σ := by
  refine ⟨hw _ (by simp [pointWords]),?_⟩
  intro p hp
  have inside (x : ℕ) (hx : x ∈ [p.1,p.2.1,p.2.2]) : x ≤ σ :=
    hw x (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,hp,hx⟩))
  exact ⟨inside _ (by simp),inside _ (by simp),inside _ (by simp)⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem cap_ge (σ : ℕ) : 128 < cap σ := by
  have := Nat.pow_le_pow_left (show 3 ≤ σ+3 by omega) 8
  norm_num at this
  exact lt_of_lt_of_le (by decide : 128 < 6561) this


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM

theorem while_bounded {R : ℕ} {a b : Expr} {body : Cmd}
    (I : NatState → Prop) (potential : NatState → ℕ)
    (test : ∀ s, I s → a.small R s.mem ∧ b.small R s.mem)
    (exitCost : ∀ s, I s → 0 < potential s)
    (advance : ∀ s, I s → a.eval s.mem < b.eval s.mem →
      ∃ n t, BEval R body s n t ∧ I t ∧ 1+n+potential t ≤ potential s)
    (s : NatState) (inv : I s) :
    BRun R (.whileLt a b body) s (potential s) (fun t => I t ∧ b.eval t.mem ≤ a.eval t.mem) := by
  by_cases lt : a.eval s.mem < b.eval s.mem
  · obtain ⟨n,t,he,ht,hp⟩ := advance s inv lt
    obtain ⟨k,q,hq,hk,post⟩ := while_bounded I potential test exitCost advance t ht
    exact ⟨1+n+k,q,.more (test s inv) lt he hq,by omega,post⟩
  · exact ⟨1,s,.stop (test s inv) (by omega), exitCost s inv,inv,by omega⟩
termination_by potential s
decreasing_by omega

@[simp] theorem eval_address (m : ℕ → ℕ) (f l b s : Expr) :
    (address f l b s).eval m = addr (f.eval m) (l.eval m) (b.eval m) (s.eval m) := rfl
@[simp] theorem eval_table (m : ℕ → ℕ) (f l b s : Expr) :
    (table f l b s).eval m = m (addr (f.eval m) (l.eval m) (b.eval m) (s.eval m)) := rfl
@[simp] theorem addr_external (f l b s : ℕ) : Outside 64 (addr f l b s) := Or.inr (by simp [addr])
@[simp] theorem small_address (R : ℕ) (m) (f l b s : Expr) :
    (address f l b s).small R m ↔
      128 < R ∧ f.small R m ∧ l.small R m ∧ b.small R m ∧ s.small R m := Iff.rfl
@[simp] theorem small_table (R : ℕ) (m) (f l b s : Expr) :
    (table f l b s).small R m ↔
      (address f l b s).small R m ∧ m (addr (f.eval m) (l.eval m) (b.eval m) (s.eval m)) < R := by
  simp only [table, Expr.small, eval_address, addr_external, true_and]

@[simp] theorem natPut_here (s : NatState) (i x : ℕ) : (s.put i x).mem i = x := by simp [NatState.put]
theorem natPut_other (s : NatState) (j i x : ℕ) (h : i ≠ j) : (s.put j x).mem i = s.mem i := by
  simp [NatState.put,Function.update_of_ne h]

/-- Counted loops test before the first and after the last iteration.
The body preserves the counter and provides the invariant for its successor. -/
theorem forUp_bounded {R r N C} {lo hi : Expr} {body : Cmd}
    (I : ℕ → NatState → Prop) (s : NatState)
    (localReg : r < 64) (endSmall : N < R) (loSmall : lo.small R s.mem)
    (bounded : ∀ i st, I i st → i ≤ N ∧ st.mem r = i ∧ hi.eval st.mem = N ∧ hi.small R st.mem)
    (start : I (lo.eval s.mem) (s.put r (lo.eval s.mem)))
    (advance : ∀ i st, I i st → i < N → ∃ n u, BEval R body st n u ∧ n ≤ C ∧
      u.mem r = i ∧ I (i+1) (u.put r (i+1))) :
    BRun R (forUp r lo hi body) s (2+(N-lo.eval s.mem)*(C+2)) (I N) := by
  let J := fun st => I (st.mem r) st
  let potential := fun st : NatState => 1+(N-st.mem r)*(C+2)
  have stJ : J (s.put r (lo.eval s.mem)) := by simpa [J] using start
  have work := while_bounded (R := R) (a := Expr.reg r) (b := hi) (body := .seq body (incr r))
    J potential (fun st hj => by
      obtain ⟨hle,_,_,small⟩ := bounded _ _ hj
      exact ⟨⟨Or.inl localReg, hle.trans_lt endSmall⟩,small⟩)
    (fun st _ => by dsimp [potential]; omega) (fun st hj lt => by
      let i := st.mem r
      obtain ⟨_,_,eq,_⟩ := bounded _ _ hj
      have inside : i < N := by simpa [i,Expr.eval,eq] using lt
      obtain ⟨n,u,he,hn,hu,hnew⟩ := advance i st hj inside
      have inc : BEval R (incr r) u 1 (u.put r (i+1)) := by
        have hx : ((Expr.reg r)+1).small R u.mem := ⟨⟨Or.inl localReg,by omega⟩,by change 1<R; omega⟩
        simpa [incr, Expr.eval, Op.nat, hu] using (Executes.set (testOK := fun s a b => a.small R s.mem ∧ b.small R s.mem)
          (check := fun s e => e.small R s.mem) (readOK := fun x => x < R) (r := r) hx)
      refine ⟨n+1,_, .seq he inc, ?_, ?_⟩
      · simpa [J] using hnew
      · simp only [potential,natPut_here]
        change _ ≤ 1+(N-i)*(C+2)
        rw [show N-i = N-(i+1)+1 by omega,Nat.add_mul]
        omega) _ stJ
  obtain ⟨n,t,ht,hcost,j,done⟩ := work
  obtain ⟨le,_,eq,_⟩ := bounded _ _ j
  have endEq : t.mem r = N := by change _ ≤ t.mem r at done; omega
  refine ⟨1+n,t,.seq (.set loSmall) ht, ?_, endEq ▸ j⟩
  simp only [potential,natPut_here] at hcost
  omega

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem cap_linear (σ : ℕ) : 8*(σ+1)+128 < cap σ := by
  have hp := Nat.pow_le_pow_right (n := σ+3) (by omega) (by decide : 5 ≤ 8)
  change _ < (σ+3)^8
  exact lt_of_lt_of_le (by nlinarith [Nat.zero_le (σ^3),Nat.zero_le (σ^4),Nat.zero_le (σ^5)] : 8*(σ+1)+128 < (σ+3)^5) hp

theorem point_key_bound {pts : Points} {σ i} (hw : BoundedWords (pointWords pts) σ) (hi : i < pts.length) :
    (point pts i).1 ≤ σ ∧ (point pts i).2.1 ≤ σ := by
  have hh := (words_point_le hw).2 _ (List.getElem_mem hi)
  simpa [point,List.getElem?_eq_getElem hi] using And.intro hh.1 hh.2.1


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem evalSet {R r e s v} (h : e.small R s.mem) (eq : e.eval s.mem = v) :
    BEval R (.set r e) s 1 (s.put r v) := eq ▸ Executes.set h

theorem smallReg {R r} {s : NatState} (hr : r < 64) (v : s.mem r < R) :
    (reg r).small R s.mem := ⟨Or.inl hr,v⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM

structure Changes (allow : ℕ → Prop) (s t : NatState) : Prop where
  input : t.input = s.input
  output : t.output = s.output
  keep : ∀ a, ¬ allow a → t.mem a = s.mem a

theorem Changes.refl {W} (s : NatState) : Changes W s s := ⟨rfl,rfl,fun _ _ => rfl⟩
theorem Changes.trans {W s t u} (a : Changes W s t) (b : Changes W t u) : Changes W s u :=
  ⟨b.input.trans a.input,b.output.trans a.output,fun i h => (b.keep i h).trans (a.keep i h)⟩
theorem Changes.put {W s t i v} (h : Changes W s t) (hi : W i) : Changes W s (t.put i v) :=
  ⟨h.input,h.output,fun a ha => (natPut_other _ _ _ _ (fun (eq : a = i) => ha (eq.symm ▸ hi))).trans (h.keep a ha)⟩
theorem Changes.mono {W V s t} (h : Changes W s t) (sub : ∀ a, W a → V a) : Changes V s t :=
  ⟨h.input,h.output,fun a ha => h.keep a (fun h => ha (sub a h))⟩

@[simp] theorem xOrder_length (pts : Points) : (xOrder pts).length = pts.length := by simp [xOrder]

theorem xOrder_ids {pts : Points} {i : ℕ} : i ∈ xOrder pts ↔ i < pts.length := by simp [xOrder]

theorem xOrder_nodup (pts : Points) : (xOrder pts).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (List.nodup_range)

@[simp] theorem catalog_length (pts : Points) (l b : ℕ) :
    (catalog pts l b).length = min (2^l) (pts.length-b*2^l) := by simp [catalog]

theorem catalog_mem_lt {pts : Points} {l b i : ℕ} (hm : i ∈ catalog pts l b) : i < pts.length :=
  xOrder_ids.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_mergeSort.mp hm)))

theorem catalog_nodup (pts : Points) (l b : ℕ) : (catalog pts l b).Nodup := by
  exact (List.mergeSort_perm ..).nodup_iff.mpr (xOrder_nodup pts).drop.take

theorem catalog_singleton {pts : Points} {b : ℕ} (h : b < pts.length) :
    catalog pts 0 b = [(xOrder pts)[b]'(by simpa using h)] := by
  have hb : b < (xOrder pts).length := by simpa using h
  unfold catalog; simp only [pow_zero,mul_one]; rw [List.drop_eq_getElem_cons hb]; change [_].mergeSort _ = _; simp

theorem full_nextLive {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) (j : ℕ) :
    nextLive ids S j = succID ids j := by
  classical
  by_cases inside : j+1 < ids.length
  · have hm := all _ (List.getElem_mem inside)
    simp only [nextLive,succID,List.drop_eq_getElem_cons inside,List.find?_cons, hm,decide_true,
      List.getElem?_eq_getElem inside]
  · have le : ids.length ≤ j+1 := by omega
    simp [nextLive,succID,List.drop_eq_nil_of_le le,List.getElem?_eq_none le]

theorem full_occupied {ids : List ℕ} {S : Set ℕ} (all : ∀ i ∈ ids, i ∈ S) {k r : ℕ}
    (inside : r*2^k < ids.length) : occupied ids S k r = 1 := by
  classical
  have len : 0 < ((ids.drop (r*2^k)).take (2^k)).length := by
    simp only [List.length_take,List.length_drop]; have := Nat.two_pow_pos k; omega
  let piece := (ids.drop (r*2^k)).take (2^k)
  have mem := List.getElem_mem len
  exact if_pos ⟨piece[0],mem,all _ (List.mem_of_mem_drop (List.mem_of_mem_take mem))⟩

def AlwInit (l b a : ℕ) := 15 ≤ a ∧ a ≤ 19 ∨ ∃ f j, 4 ≤ f ∧ f ≤ 6 ∧ a = addr f l b j

theorem init_reg {l b r} (h : r < 15) : ¬ AlwInit l b r := by
  rintro (hr|⟨f,j,_,_,eq⟩)
  · omega
  · have := addr_ge f l b j; omega

theorem init_cell {l b f i} (h : f < 4) : ¬ AlwInit l b (addr f l b i) := by
  rintro (hr|⟨g,j,lo,_,eq⟩)
  · have := addr_ge f l b i; omega
  · have := (addr_eq.mp eq).1; omega

theorem init_allow_reg {l b r} (lo : 15 ≤ r) (hi : r ≤ 19) : AlwInit l b r := Or.inl ⟨lo,hi⟩
theorem init_allow_cell {l b f j} (lo : 4 ≤ f) (hi : f ≤ 6) : AlwInit l b (addr f l b j) :=
  Or.inr ⟨f,j,lo,hi,rfl⟩

/-- The identifiers have already been stored in y-order. -/
structure CatalogInput (R l b : ℕ) (ids : List ℕ) (s : NatState) : Prop where
  level : s.mem 12 = l
  block : s.mem 13 = b
  length : s.mem 14 = ids.length
  width : s.mem 8 = 2^l
  fits : ids.length ≤ 2^l
  bound : 2*2^l + l + b + 130 < R
  items : ∀ x ∈ ids, x+1 < R
  nodup : ids.Nodup
  slots : ∀ j (hj : j < ids.length), s.mem (addr 3 l b j) = ids[j]

theorem CatalogInput.frame {R l b ids s t} (h : CatalogInput R l b ids s)
    (w : Changes (AlwInit l b) s t) : CatalogInput R l b ids t := by
  refine ⟨(w.keep _ (init_reg (by decide))).trans h.level,(w.keep _ (init_reg (by decide))).trans h.block,
    (w.keep _ (init_reg (by decide))).trans h.length,(w.keep _ (init_reg (by decide))).trans h.width,
    h.fits,h.bound,h.items,h.nodup,?_⟩
  intro j hj; rw [w.keep _ (init_cell (by decide))]; exact h.slots j hj

def Threads (ids : List ℕ) (l b limit : ℕ) (s : NatState) : Prop :=
  ∀ j (hj : j < ids.length), j < limit →
    s.mem (addr 4 l b ids[j]) = j ∧ s.mem (addr 5 l b j) = succID ids j

def Bits (ids : List ℕ) (l b limit : ℕ) (s : NatState) : Prop :=
  ∀ k < limit, ∀ r, r*2^k < ids.length → s.mem (addr 6 l b (Nat.pair k r)) = 1

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

structure Val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop where
  eval : e.eval s.mem = x
  small : e.small R s.mem

theorem Val.lit {R s x} (h : x < R) : Val R s (.lit x) x := ⟨rfl,h⟩
theorem Val.var {R s r x} (hr : r < 64) (hx : s.mem r = x) (h : x < R) : Val R s (reg r) x :=
  ⟨hx,Or.inl hr,hx ▸ h⟩
theorem Val.bin {R s e f x y} (a : Val R s e x) (op : Op) (b : Val R s f y) :
    Val R s (.bin op e f) (op.nat x y) :=
  ⟨congrArg₂ op.nat a.eval b.eval, a.small,b.small⟩
theorem Val.yes {R s a b av bv c d n t} (ha : Val R s a av) (hb : Val R s b bv)
    (lt : av < bv) (run : BEval R c s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .yes ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ lt) run
theorem Val.no {R s a b av bv c d n t} (ha : Val R s a av) (hb : Val R s b bv)
    (le : bv ≤ av) (run : BEval R d s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .no ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ le) run
theorem Val.assign {R s e x} (a : Val R s e x) (r : ℕ) : BEval R (.set r e) s 1 (s.put r x) :=
  evalSet a.small a.eval
theorem Val.store {R s a e ptr x} (ha : Val R s a ptr) (he : Val R s e x) (ext : Outside 64 ptr) :
    BEval R (.store a e) s 1 (s.put ptr x) := by
  rw [← ha.eval,← he.eval]; exact .store ha.small (ha.eval ▸ ext) he.small

theorem Val.addr {R s f l b j fv lv bv jv} (base : 128 < R) (hf : Val R s f fv)
    (hl : Val R s l lv) (hb : Val R s b bv) (hj : Val R s j jv) :
    Val R s (address f l b j) (DynApproxIdx.Main.RangeTree.addr fv lv bv jv) :=
  ⟨by rw [eval_address,hf.eval,hl.eval,hb.eval,hj.eval],base,hf.small,hl.small,hb.small,hj.small⟩

theorem Val.load {R s a ptr x} (h : Val R s a ptr) (ext : Outside 64 ptr)
    (hv : s.mem ptr = x) (hx : x < R) : Val R s (.load a) x := by
  refine ⟨by change s.mem (a.eval s.mem) = x; rw [h.eval,hv],h.small,h.eval ▸ ext,?_⟩
  rw [h.eval,hv]; exact hx

abbrev cf (f j : Expr) := table f (reg 12) (reg 13) j
abbrev cfWrite (f j v : Expr) := setTable f (reg 12) (reg 13) j v

theorem CatalogInput.addr {R s l b ids j i} (h : CatalogInput R l b ids s)
    (f : ℕ) (hf : f < R) (hj : Val R s j i) :
    Val R s (address (.lit f) (reg 12) (reg 13) j) (addr f l b i) := by
  have bound := h.bound
  exact Val.addr (by omega) (.lit hf) (.var (by decide) h.level (by omega))
    (.var (by decide) h.block (by omega)) hj

theorem CatalogInput.slot {R s l b ids j i} (h : CatalogInput R l b ids s)
    (hj : Val R s j i) (hi : i < ids.length) : Val R s (cf 3 j) ids[i] := by
  have bound := h.bound; have item := h.items _ (List.getElem_mem hi)
  exact (h.addr 3 (by omega) hj).load (addr_external ..) (h.slots i hi) (by omega)

theorem CatalogInput.store {R s l b ids j i v x} (h : CatalogInput R l b ids s)
    (f : ℕ) (hf : f < R) (hj : Val R s j i) (hv : Val R s v x) :
    BEval R (cfWrite (.lit f) j v) s 1 (s.put (DynApproxIdx.Main.RangeTree.addr f l b i) x) :=
  (h.addr f hf hj).store hv (addr_external ..)

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def Cmd.avoids (a : ℕ) : Cmd → Prop
  | .read r | .set r _ => r ≠ a
  | .store e _ => ∀ m, e.eval m ≠ a
  | .seq x y | .ifLt _ _ x y => x.avoids a ∧ y.avoids a
  | .whileLt _ _ x => x.avoids a
  | .skip | .write _ => True

theorem BEval.keep {R c s n t a} (he : BEval R c s n t) (h : c.avoids a) :
    t.mem a = s.mem a := by
  induction he with
  | skip | write | stop => rfl
  | set | read => exact natPut_other _ _ _ _ (Ne.symm h)
  | store => exact natPut_other _ _ _ _ (Ne.symm (h _))
  | seq _ _ ih jh => exact (jh h.2).trans (ih h.1)
  | yes _ _ _ ih => exact ih h.1
  | no _ _ _ ih => exact ih h.2
  | more _ _ _ _ ih jh => exact (jh h).trans (ih h)

private theorem sortArray_avoids (e : Expr) (x : ℕ) (g : ℕ) (hg : 16 ≤ g) :
    ∀ m : ℕ → ℕ, (address (15-Expr.reg 7) 0 0 e).eval m ≠ addr g 0 0 x := by
  intro m h
  have eq := (addr_eq.mp h).1
  change 15-m 7 = g at eq; omega

theorem sort_high {R s n t} (he : BEval R sortX s n t) (g j : ℕ) (hg : 16 ≤ g) :
    t.mem (addr g 0 0 j) = s.mem (addr g 0 0 j) := by
  apply he.keep
  have ge := addr_ge g 0 0 j
  simp only [sortX,mergeRuns,forUp,cmds,List.foldr_cons,List.foldr_nil,incr,Cmd.avoids]
  repeat' constructor
  all_goals first | exact sortArray_avoids _ _ _ hg | omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def LiveAt (ids : List ℕ) (S : Set ℕ) (j : ℕ) := ∃ i, ids[j]?=some i ∧ i∈S

theorem LiveAt.lt {ids S j} (h : LiveAt ids S j) : j < ids.length := by
  obtain ⟨i,hi,_⟩ := h; exact (List.getElem?_eq_some_iff.mp hi).1

theorem live_at_get {ids S j i} (hj : ids[j]? = some i) : LiveAt ids S j ↔ i∈S := by
  constructor
  · rintro ⟨a,ha,mem⟩; rw [hj] at ha; cases ha; exact mem
  · exact fun h => ⟨i,hj,h⟩

def Piece (w b j : ℕ) := b*w ≤ j ∧ j < b*w+w

def HasLive (ids : List ℕ) (S : Set ℕ) (w b : ℕ) := ∃ j, LiveAt ids S j ∧ Piece w b j

theorem occupied_iff {ids S k b} :
    occupied ids S k b = if (Classical.propDecidable (HasLive ids S (2^k) b)).decide then 1 else 0 := by
  classical
  have iff : (∃ i ∈ (ids.drop (b*2^k)).take (2^k), i∈S) ↔ HasLive ids S (2^k) b := by
    constructor
    · rintro ⟨i,hi,live⟩
      obtain ⟨j,hj,hv⟩ := List.mem_iff_getElem.mp hi
      have lim : j < min (2^k) (ids.length-b*2^k) := by simpa using hj
      have opt : ids[b*2^k+j]? = some i := by
        rw [List.getElem?_eq_getElem (by omega : b*2^k+j < ids.length)]
        exact congrArg some (by simpa only [List.getElem_take,List.getElem_drop] using hv)
      exact ⟨b*2^k+j,⟨i,opt,live⟩,by simp [Piece];omega⟩
    · rintro ⟨j,⟨i,opt,live⟩,lo,hi⟩
      obtain ⟨len,val⟩ := List.getElem?_eq_some_iff.mp opt
      refine ⟨i,List.mem_iff_getElem.mpr ⟨j-b*2^k,by simp;omega,?_⟩,live⟩
      simpa only [List.getElem_take,List.getElem_drop, Nat.add_sub_of_le lo] using val
  unfold occupied
  by_cases h : HasLive ids S (2^k) b
  · simp [iff.mpr h,h]
  · rw [if_neg (fun ex => h (iff.mp ex))]; simp [h]

theorem occ_pos {ids S k b} : 0 < occupied ids S k b ↔ HasLive ids S (2^k) b := by
  classical
  rw [occupied_iff]; by_cases h : HasLive ids S (2^k) b <;> simp [h]

theorem occ_le_one (ids S k b) : occupied ids S k b ≤ 1 := by
  classical
  rw [occupied_iff]; split <;> decide

def DirLe (f : Bool) (x y : ℕ) := if f then x≤y else y≤x

structure Nearest (ids : List ℕ) (S : Set ℕ) (f : Bool) (fromSlot ans : ℕ) : Prop where
  bound : ans ≤ ids.length
  live : ans < ids.length → LiveAt ids S ans ∧ DirLe f fromSlot ans
  first : ∀ j, LiveAt ids S j → DirLe f fromSlot j → ans < ids.length ∧ DirLe f ans j

theorem nearest_exists (ids : List ℕ) (S : Set ℕ) (f : Bool) (start : ℕ) :
    ∃ ans, Nearest ids S f start ans := by
  classical
  let eligible := fun j => LiveAt ids S j ∧ DirLe f start j
  by_cases existsLive : ∃ j, eligible j
  · cases f with
    | true =>
      let ans := Nat.find existsLive
      have spec : eligible ans := Nat.find_spec existsLive
      exact ⟨ans,spec.1.lt.le,fun _ => spec,fun j hj elig => ⟨spec.1.lt,Nat.find_min' existsLive ⟨hj,elig⟩⟩⟩
    | false =>
      obtain ⟨j,mem⟩ := existsLive
      let reflected := fun r => r < ids.length ∧ eligible (ids.length-1-r)
      have ex : ∃ r, reflected r := by
        have lt := mem.1.lt
        exact ⟨ids.length-1-j,by omega,by simpa [show ids.length-1-(ids.length-1-j)=j by omega] using mem⟩
      let r := Nat.find ex
      let ans := ids.length-1-r
      have sp : reflected r := Nat.find_spec ex
      have aa : eligible ans := sp.2
      refine ⟨ans,aa.1.lt.le,fun _ => aa,fun k hk ek => ⟨aa.1.lt,?_⟩⟩
      have kk := hk.lt
      have rr : reflected (ids.length-1-k) := ⟨by omega,by simpa [show ids.length-1-(ids.length-1-k)=k by omega] using And.intro hk ek⟩
      have le : r ≤ ids.length-1-k := Nat.find_min' ex rr
      change k ≤ ids.length-1-r;omega
  · exact ⟨ids.length,le_rfl,fun h => (Nat.lt_irrefl _ h).elim,fun j hj he => (existsLive ⟨j,hj,he⟩).elim⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def sibAllowed (f : Bool) (b : ℕ) := if f then b%2=0 else b%2=1
def sib (f : Bool) (b : ℕ) := if f then b+1 else b-1
def favorite (f : Bool) (b : ℕ) := if f then 2*b else 2*b+1
def alternate (f : Bool) (b : ℕ) := if f then 2*b+1 else 2*b

/-- The scan has exhausted the eligible part of the current piece. -/
def Beyond (f : Bool) (w b a : ℕ) := if f then b*w+w≤a else a<b*w

structure Climbing (ids : List ℕ) (f : Bool) (start ans w b : ℕ) : Prop where
  start_piece : Piece w b start
  beyond : ans < ids.length → Beyond f w b ans

structure Located (ids : List ℕ) (f : Bool) (start ans w b : ℕ) : Prop where
  in_bounds : ans < ids.length
  answer_piece : Piece w b ans
  eligible : ∀ j, Piece w b j → DirLe f start j

private theorem pieces (w b j : ℕ) : Piece (2*w) b j ↔ Piece w (2*b) j ∨ Piece w (2*b+1) j := by
  simp only [Piece, Nat.add_mul,one_mul,show b*(2*w)=2*b*w by ring]; omega

private theorem halves (b : ℕ) : ∃ a, b=2*a ∨ b=2*a+1 := ⟨b/2,by omega⟩

private theorem sib_eligible {f w b start j} (hs : Piece w b start) (ok : sibAllowed f b)
    (hj : Piece w (sib f b) j) : DirLe f start j := by
  obtain ⟨a,rfl|rfl⟩ := halves b <;> cases f <;>
    simp [sibAllowed,sib,DirLe,Piece,Nat.add_mul] at * <;> omega

theorem locate_sibling {ids S f start ans w b} (goal : Nearest ids S f start ans)
    (cl : Climbing ids f start ans w b) (ok : sibAllowed f b) (yes : HasLive ids S w (sib f b)) :
    Located ids f start ans w (sib f b) := by
  obtain ⟨j,hj,inP⟩ := yes
  have eligible := sib_eligible cl.start_piece ok inP
  obtain ⟨inRange,best⟩ := goal.first j hj eligible
  have past := cl.beyond inRange
  refine ⟨inRange,?_,fun z hz => sib_eligible cl.start_piece ok hz⟩
  obtain ⟨a,rfl|rfl⟩ := halves b <;> cases f <;>
    simp [sibAllowed,sib,DirLe,Piece,Beyond,Nat.add_mul] at * <;> omega

theorem climb_parent {ids S f start ans w b} (goal : Nearest ids S f start ans)
    (cl : Climbing ids f start ans w b)
    (no : sibAllowed f b → ¬HasLive ids S w (sib f b)) :
    Climbing ids f start ans (2*w) (b/2) := by
  obtain ⟨a,rfl|rfl⟩ := halves b
  · have eq : 2*a/2=a := by omega
    rw [eq]; refine ⟨(pieces ..).mpr (Or.inl cl.start_piece),?_⟩
    intro live
    have past := cl.beyond live
    cases f with
    | false => simpa [Beyond,show a*(2*w)=2*a*w by ring] using past
    | true =>
      have absent := no (by simp [sibAllowed])
      have out : ¬Piece w (2*a+1) ans := fun h => absent ⟨ans,(goal.live live).1,h⟩
      simp only [Beyond,if_true,Piece,Nat.add_mul,one_mul,show a*(2*w)=2*a*w by ring] at *
      omega
  · have eq : (2*a+1)/2=a := by omega
    rw [eq]; refine ⟨(pieces ..).mpr (Or.inr cl.start_piece),?_⟩
    intro live
    have past := cl.beyond live
    cases f with
    | true =>
      simp only [Beyond,if_true,Nat.add_mul,one_mul,show a*(2*w)=2*a*w by ring] at *; omega
    | false =>
      have absent := no (by simp [sibAllowed])
      have sy : sib false (2*a+1) = 2*a := by simp [sib]
      have out : ¬Piece w (2*a) ans := fun h => absent ⟨ans,(goal.live live).1,sy ▸ h⟩
      simp only [Beyond,Bool.false_eq_true,if_false,Piece,Nat.add_mul,one_mul,show a*(2*w)=2*a*w by ring] at *
      omega

theorem located_child {ids S f start ans w b} (goal : Nearest ids S f start ans)
    (cl : Located ids f start ans (2*w) b) :
    (HasLive ids S w (favorite f b) → Located ids f start ans w (favorite f b)) ∧
    (¬HasLive ids S w (favorite f b) → Located ids f start ans w (alternate f b)) := by
  have halves := (pieces ..).mp cl.answer_piece
  have scope (z) (h : Piece w (2*b) z ∨ Piece w (2*b+1) z) := cl.eligible z ((pieces ..).mpr h)
  cases f <;> constructor
  · rintro ⟨j,hj,pj⟩
    have best := (goal.first j hj (scope _ (Or.inr pj))).2
    refine ⟨cl.in_bounds,?_,fun _ h => scope _ (Or.inr h)⟩
    rcases halves with left|right
    · simp [Piece,DirLe,favorite,Nat.add_mul] at *; omega
    · exact right
  · intro no
    exact ⟨cl.in_bounds,halves.resolve_right (fun h => no ⟨ans,(goal.live cl.in_bounds).1,h⟩),fun _ h => scope _ (Or.inl h)⟩
  · rintro ⟨j,hj,pj⟩
    have best := (goal.first j hj (scope _ (Or.inl pj))).2
    refine ⟨cl.in_bounds,?_,fun _ h => scope _ (Or.inl h)⟩
    rcases halves with left|right
    · exact left
    · simp [Piece,DirLe,favorite,Nat.add_mul] at *; omega
  · intro no
    exact ⟨cl.in_bounds,halves.resolve_left (fun h => no ⟨ans,(goal.live cl.in_bounds).1,h⟩),fun _ h => scope _ (Or.inr h)⟩

theorem climbing_root {ids S f start ans w b} (goal : Nearest ids S f start ans)
    (h : Climbing ids f start ans w b) (start_lt : start < ids.length) (width : ids.length ≤ w) :
    ans=ids.length := by
  have bound := goal.bound
  by_contra! diff; have lt : ans < ids.length := by omega
  have past := h.beyond lt; have ⟨lo,hi⟩ := h.start_piece
  have bz : b=0 := by
    by_contra! pos; have := Nat.le_mul_of_pos_left w (by omega : 0<b); omega
  subst b; cases f <;> simp [Beyond] at past <;> omega

theorem seek_leaf {ids S f start ans} (goal : Nearest ids S f start ans) :
    (LiveAt ids S start → Located ids f start ans 1 start) ∧
    (¬LiveAt ids S start → Climbing ids f start ans 1 start) := by
  constructor
  · intro live
    have refl : DirLe f start start := by cases f <;> simp [DirLe]
    obtain ⟨lt,best⟩ := goal.first start live refl
    have ok := (goal.live lt).2
    have eq : ans=start := by cases f <;> simp [DirLe] at * <;> omega
    refine ⟨lt,by simp [Piece,eq],?_⟩
    intro j pj; have je : j=start := by simp [Piece] at pj;omega
    exact je ▸ refl
  · intro no; refine ⟨by simp [Piece],?_⟩
    intro lt
    have ⟨live,ok⟩ := goal.live lt
    have diff : ans ≠ start := fun eq => no (eq ▸ live)
    cases f <;> simp [Beyond,DirLe] at * <;> omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev SeekReg (r : ℕ) := r=27 ∨ 35≤r ∧ r≤41
abbrev occExpr (k j : Expr) := cf 6 (.bin .pair k j)
abbrev hasSibExpr (f : Bool) : Expr := if f then 1-reg 36%2 else reg 36%2
abbrev sibExpr (f : Bool) : Expr := if f then reg 36+1 else reg 36-1
abbrev favExpr (f : Bool) : Expr := if f then 2*reg 36 else 2*reg 36+1
abbrev altExpr (f : Bool) : Expr := if f then 2*reg 36+1 else 2*reg 36

abbrev probeCmd (f : Bool) := cmds [.set 40 (sibExpr f),
  .ifLt (reg 40*reg 37) (reg 14)
    (.ifLt 0 (occExpr (reg 35) (reg 40)) (cmds [.set 36 (reg 40),.set 38 1]) .skip) .skip]

abbrev parentCmd := cmds [.set 36 (reg 36/2),incr 35,.set 37 (2*reg 37)]

abbrev advanceCmd (f : Bool) := cmds [.ifLt 0 (hasSibExpr f) (probeCmd f) .skip,
  .ifLt (reg 38) 1 parentCmd .skip]

abbrev upBody (f : Bool) := Cmd.ifLt 0 (reg 38) (.set 39 0)
  (.ifLt (reg 35) (reg 12) (advanceCmd f) (.set 39 0))

abbrev upCmd (f : Bool) := Cmd.whileLt 0 (reg 39) (upBody f)

abbrev childChoice := Cmd.ifLt (reg 40*reg 37) (reg 14)
  (.ifLt 0 (occExpr (reg 35) (reg 40)) (.set 36 (reg 40)) (.set 36 (reg 41))) (.set 36 (reg 41))

abbrev downBody (f : Bool) := cmds [.set 35 (reg 35-1),.set 37 (reg 37/2),.set 40 (favExpr f),
  .set 41 (altExpr f),childChoice]

abbrev downCmd (f : Bool) := Cmd.whileLt 0 (reg 35) (downBody f)

structure SeekInput (R l b : ℕ) (ids : List ℕ) (S : Set ℕ) (s : NatState) : Prop where
  level : s.mem 12 = l
  block : s.mem 13 = b
  length : s.mem 14 = ids.length
  fits : ids.length ≤ 2^l
  room : 4*2^l + l + b + 130 < R
  occupiedAt : ∀ k ≤ l, ∀ j, j*2^k < ids.length →
    s.mem (addr 6 l b (Nat.pair k j)) = occupied ids S k j

theorem seek_away {r : ℕ} (h : r<27 ∨ 27<r ∧ r<35 ∨ 41<r) : ¬SeekReg r := by
  rintro (eq|rng) <;> omega

theorem SeekInput.frame {R l b ids S s t} (h : SeekInput R l b ids S s) (fr : Changes SeekReg s t) :
    SeekInput R l b ids S t := by
  refine ⟨(fr.keep _ (by decide)).trans h.level,(fr.keep _ (by decide)).trans h.block,
    (fr.keep _ (by decide)).trans h.length,h.fits,h.room,?_⟩
  intro k hk j hj
  rw [fr.keep _ (seek_away (Or.inr (Or.inr (by have := addr_ge 6 l b (Nat.pair k j);omega))))]
  exact h.occupiedAt k hk j hj

theorem SeekInput.occ {R l b ids S s e f k j} (h : SeekInput R l b ids S s)
    (ve : Val R s e k) (vf : Val R s f j) (hk : k≤l) (inside : j*2^k < ids.length) :
    Val R s (occExpr e f) (occupied ids S k j) := by
  have room := h.room; have bound := occ_le_one ids S k j
  exact (Val.addr (by omega) (Val.lit (by omega : 6<R)) (.var (by decide) h.level (by omega))
    (.var (by decide) h.block (by omega)) (ve.bin .pair vf)).load (addr_external ..) (h.occupiedAt k hk j inside) (by omega)

theorem piece_left {j w b} (p : Piece w b j) : b*w ≤ j := p.1

theorem piece_node_lt {j w b N} (p : Piece w b j) (lt : j<N) (wpos : 0<w) : b<N :=
  (Nat.le_mul_of_pos_right _ wpos).trans_lt (p.1.trans_lt lt)

theorem sibVal {R s b} (f : Bool) (v : Val R s (reg 36) b) (room : 2<R) :
    Val R s (sibExpr f) (sib f b) := by
  cases f
  · exact v.bin .sub (Val.lit (by omega : 1<R))
  · exact v.bin .add (Val.lit (by omega : 1<R))

theorem hasSibVal {R s b} (f : Bool) (v : Val R s (reg 36) b) (room : 2<R) :
    Val R s (hasSibExpr f) (if f then 1-b%2 else b%2) := by
  cases f
  · exact v.bin .mod (Val.lit room)
  · exact (Val.lit (by omega : 1<R)).bin .sub (v.bin .mod (Val.lit room))

theorem hasSib_pos (f : Bool) (b : ℕ) :
    0 < (if f then 1-b%2 else b%2) ↔ sibAllowed f b := by cases f <;> simp [sibAllowed] <;> omega

theorem favVal {R s b} (f : Bool) (v : Val R s (reg 36) b) (room : 2<R) :
    Val R s (favExpr f) (favorite f b) := by
  cases f
  · exact ((Val.lit room).bin .mul v).bin .add (Val.lit (by omega : 1<R))
  · exact (Val.lit room).bin .mul v

theorem altVal {R s b} (f : Bool) (v : Val R s (reg 36) b) (room : 2<R) :
    Val R s (altExpr f) (alternate f b) := by
  cases f
  · exact (Val.lit room).bin .mul v
  · exact ((Val.lit room).bin .mul v).bin .add (Val.lit (by omega : 1<R))

theorem no_piece_beyond {ids S w b} (out : ids.length ≤ b*w) : ¬HasLive ids S w b := by
  rintro ⟨j,live,p⟩
  exact (Nat.not_lt_of_ge out) (p.1.trans_lt live.lt)

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem child_search {R l b ids S s f start ans k p}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans)
    (whereAt : Located ids f start ans (2*2^k) p) (kl : k≤l)
    (vk : Val R s (reg 35) k) (vw : Val R s (reg 37) (2^k))
    (vf : Val R s (reg 40) (favorite f p)) (va : Val R s (reg 41) (alternate f p)) :
    ∃ n q, BEval R childChoice s n (s.put 36 q) ∧ n≤3 ∧ Located ids f start ans (2^k) q := by
  have room := env.room; have fit := env.fits
  have choice := located_child goal whereAt
  have vn : Val R s (reg 14) ids.length := .var (by decide) env.length (by omega)
  have zero : Val R s 0 0 := Val.lit (by omega : 0<R)
  by_cases inside : favorite f p * 2^k < ids.length
  · have vo := env.occ vk vf kl inside
    by_cases occ : 0 < occupied ids S k (favorite f p)
    · exact ⟨3,_,(vf.bin .mul vw).yes vn inside (zero.yes vo occ (vf.assign 36)),le_rfl,choice.1 (occ_pos.mp occ)⟩
    · exact ⟨3,_,(vf.bin .mul vw).yes vn inside (zero.no vo (Nat.le_of_not_gt occ) (va.assign 36)),le_rfl,
        choice.2 (fun active => occ (occ_pos.mpr active))⟩
  · exact ⟨2,_,(vf.bin .mul vw).no vn (Nat.le_of_not_gt inside) (va.assign 36),by decide,choice.2 (no_piece_beyond (Nat.le_of_not_gt inside))⟩

theorem down_run {R l b ids S f start ans k p s}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans)
    (whereAt : Located ids f start ans (2^k) p) (kl : k≤l)
    (level : s.mem 35=k) (node : s.mem 36=p) (width : s.mem 37=2^k) :
    BRun R (downCmd f) s (1+8*k) (fun t => Changes SeekReg s t ∧ t.mem 36=ans) := by
  have room := env.room; have fit := env.fits
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  have one {t : NatState} : Val R t 1 1 := Val.lit (by omega : 1<R)
  have two {t : NatState} : Val R t 2 2 := Val.lit (by omega : 2<R)
  have vk : Val R s (reg 35) k := .var (by decide) level (by omega)
  cases k with
  | zero =>
    have piece := whereAt.answer_piece
    have eq : p=ans := by simp [Piece] at piece;omega
    exact ⟨1,s,.stop ⟨zero.small,vk.small⟩ (by rw [vk.eval];exact Nat.le_refl 0),by decide,Changes.refl _,node.trans eq⟩
  | succ k =>
    have nlev : 2^(k+1) ≤ 2^l := Nat.pow_le_pow_right (by decide) kl
    have nw : 2^k ≤ 2^l := Nat.pow_le_pow_right (by decide) (by omega)
    have pw : Located ids f start ans (2*2^k) p := by simpa [pow_succ,Nat.mul_comm] using whereAt
    have pl := piece_node_lt whereAt.answer_piece whereAt.in_bounds (Nat.two_pow_pos _)
    have sf : favorite f p<R := by cases f <;> simp [favorite] <;> omega
    have sa : alternate f p<R := by cases f <;> simp [alternate] <;> omega
    let u := s.put 35 k
    let t := u.put 37 (2^k)
    let v := t.put 40 (favorite f p)
    let z := v.put 41 (alternate f p)
    have h₁ : BEval R (.set 35 (reg 35-1)) s 1 u := (vk.bin .sub one).assign _
    have vu : Val R u (reg 37) (2^(k+1)) := .var (by decide) (by simpa [u,NatState.put] using width) (by omega)
    have h₂ : BEval R (.set 37 (reg 37/2)) u 1 t := by
      have hh := (vu.bin .div two).assign 37
      change BEval R (.set 37 (reg 37/2)) u 1 (u.put 37 (2^(k+1)/2)) at hh
      simpa [pow_succ,t] using hh
    have vt : Val R t (reg 36) p := .var (by decide) (by simpa [t,u,NatState.put] using node) (by omega)
    have h₃ : BEval R (.set 40 (favExpr f)) t 1 v := (favVal f vt (by omega)).assign _
    have vv : Val R v (reg 36) p := .var (by decide) (by simpa [v,t,u,NatState.put] using node) (by omega)
    have h₄ : BEval R (.set 41 (altExpr f)) v 1 z := (altVal f vv (by omega)).assign _
    have fz : Changes SeekReg s z :=
      ((((Changes.refl _).put (by decide)).put (by decide)).put (by decide)).put (by decide)
    have z35 : z.mem 35=k := by simp [z,v,t,u,NatState.put]
    have z37 : z.mem 37=2^k := by simp [z,v,t,NatState.put]
    obtain ⟨m,q,hm,bm,pq⟩ := child_search (env.frame fz) goal pw (by omega) (.var (by decide) z35 (by omega))
      (.var (by decide) z37 (by omega)) (.var (by decide) (by simp [z,v,NatState.put]) sf) (.var (by decide) (natPut_here ..) sa)
    have fr : Changes SeekReg s (z.put 36 q) := fz.put (by decide)
    obtain ⟨n,last,hn,bn,fLast,eq⟩ := down_run (env.frame fr) goal pq (by omega)
      (by simpa [NatState.put] using z35) (natPut_here ..) (by simpa [NatState.put] using z37)
    have body : BEval R (downBody f) s (1+(1+(1+(1+(m+0))))) (z.put 36 q) :=
      .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq hm (.skip _)))))
    exact ⟨_,last,.more ⟨zero.small,vk.small⟩ (by rw [vk.eval];exact Nat.zero_lt_succ _) body hn,by omega,fr.trans fLast,eq⟩
termination_by k

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev ProbeReg (r : ℕ) := r=36 ∨ r=38 ∨ r=40
theorem probe_seek {r} (h : ProbeReg r) : SeekReg r := by rcases h with rfl|rfl|rfl <;> decide

def ProbeOutcome (ids : List ℕ) (S : Set ℕ) (f : Bool) (start ans k p : ℕ) (t : NatState) : Prop :=
  (t.mem 36=p ∧ t.mem 38=0 ∧ (sibAllowed f p → ¬HasLive ids S (2^k) (sib f p))) ∨
  (t.mem 36=sib f p ∧ t.mem 38=1 ∧ Located ids f start ans (2^k) (sib f p))

theorem try_sibling {R l b ids S f start ans k p s}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans)
    (cl : Climbing ids f start ans (2^k) p) (inside : start < ids.length) (kl : k≤l)
    (sk : s.mem 35=k) (sp : s.mem 36=p) (sw : s.mem 37=2^k) (flag : s.mem 38=0) :
    BRun R (.ifLt 0 (hasSibExpr f) (probeCmd f) .skip) s 6
      (fun t => Changes ProbeReg s t ∧ ProbeOutcome ids S f start ans k p t) := by
  classical
  have room := env.room; have fit := env.fits
  have bound := Nat.pow_le_pow_right (by decide : 0<2) kl
  have pl := piece_node_lt cl.start_piece inside (Nat.two_pow_pos k)
  have vp : Val R s (reg 36) p := .var (by decide) sp (by omega)
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  have one {t : NatState} : Val R t 1 1 := Val.lit (by omega : 1<R)
  have has := hasSibVal f vp (by omega)
  by_cases ok : sibAllowed f p
  · have yes := (hasSib_pos f p).mpr ok
    let j := sib f p
    have js : j<R := by cases f <;> simp [j,sib] <;> omega
    let u := s.put 40 j
    have write : BEval R (.set 40 (sibExpr f)) s 1 u := (sibVal f vp (by omega)).assign _
    have fr : Changes ProbeReg s u := (Changes.refl _).put (by decide)
    have hu := env.frame (fr.mono (fun _ x => probe_seek x))
    have vj : Val R u (reg 40) j := .var (by decide) (natPut_here ..) js
    have vk : Val R u (reg 35) k := .var (by decide) (by simpa [u,NatState.put] using sk) (by omega)
    have vw : Val R u (reg 37) (2^k) := .var (by decide) (by simpa [u,NatState.put] using sw) (by omega)
    have vn : Val R u (reg 14) ids.length := .var (by decide) hu.length (by omega)
    have oldp : u.mem 36 = p := by simpa [u,NatState.put] using sp
    have oldf : u.mem 38 = 0 := by simpa [u,NatState.put] using flag
    by_cases valid : j*2^k < ids.length
    · have vo := hu.occ vk vj kl valid
      by_cases lit : 0 < occupied ids S k j
      · let v := u.put 36 j
        let t := v.put 38 1
        have select : BEval R (cmds [.set 36 (reg 40),.set 38 1]) u 2 t :=
          .seq (vj.assign 36) (.seq (one.assign 38) (.skip _))
        refine ⟨6,t,zero.yes has yes (.seq write (.seq ((vj.bin .mul vw).yes vn valid (zero.yes vo lit select)) (.skip _))),
          le_rfl,(fr.put (by decide)).put (by decide),Or.inr ⟨?_,natPut_here ..,locate_sibling goal cl ok (occ_pos.mp lit)⟩⟩
        simp [t,v,NatState.put,j]
      · exact ⟨4,u,zero.yes has yes (.seq write (.seq ((vj.bin .mul vw).yes vn valid
          (zero.no vo (Nat.le_of_not_gt lit) (.skip _))) (.skip _))),by decide,fr,
          Or.inl ⟨oldp,oldf,fun _ active => lit (occ_pos.mpr active)⟩⟩
    · exact ⟨3,u,zero.yes has yes (.seq write (.seq ((vj.bin .mul vw).no vn (Nat.le_of_not_gt valid) (.skip _)) (.skip _))),
        by decide,fr,Or.inl ⟨oldp,oldf,fun _ => no_piece_beyond (Nat.le_of_not_gt valid)⟩⟩
  · exact ⟨1,s,zero.no has (Nat.le_of_not_gt (fun h => ok ((hasSib_pos f p).mp h))) (.skip _),
      by decide,Changes.refl _,Or.inl ⟨sp,flag,fun h => (ok h).elim⟩⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

def UpPost (ids : List ℕ) (f : Bool) (start ans l : ℕ) (s : NatState) : Prop :=
  (s.mem 38=0 ∧ ans=ids.length) ∨ (s.mem 38=1 ∧ ∃ k p, k≤l ∧ s.mem 35=k ∧ s.mem 36=p ∧
    s.mem 37=2^k ∧ Located ids f start ans (2^k) p)

theorem found_stop {R l ids f start ans k p s} (room : 2<R)
    (whereAt : Located ids f start ans (2^k) p) (kl : k≤l) (vk : s.mem 35=k)
    (vp : s.mem 36=p) (vw : s.mem 37=2^k) (found : s.mem 38=1) (go : s.mem 39=1) :
    BRun R (upCmd f) s 4 (fun t => Changes SeekReg s t ∧ UpPost ids f start ans l t) := by
  let t := s.put 39 0
  have zero {u : NatState} : Val R u 0 0 := Val.lit (by omega : 0<R)
  have vf : Val R s (reg 38) 1 := .var (by decide) found (by omega)
  have vg : Val R s (reg 39) 1 := .var (by decide) go (by omega)
  have last : Val R t (reg 39) 0 := .var (by decide) (natPut_here ..) (by omega)
  have stop : BEval R (upCmd f) t 1 t := .stop ⟨zero.small,last.small⟩ (last.eval ▸ Nat.le_refl 0)
  have body : BEval R (upBody f) s 2 t := zero.yes vf (by decide) (zero.assign _)
  exact ⟨4,t,.more ⟨zero.small,vg.small⟩ (vg.eval ▸ Nat.zero_lt_one) body stop,le_rfl,
    (Changes.refl _).put (by decide),Or.inr ⟨by simpa [t,NatState.put] using found,k,p,kl,
      by simpa [t,NatState.put] using vk,by simpa [t,NatState.put] using vp,by simpa [t,NatState.put] using vw,whereAt⟩⟩

theorem up_run {R l b ids S f start ans k p s}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans)
    (cl : Climbing ids f start ans (2^k) p) (inside : start < ids.length) (kl : k≤l)
    (sk : s.mem 35=k) (sp : s.mem 36=p) (sw : s.mem 37=2^k) (flag : s.mem 38=0) (go : s.mem 39=1) :
    BRun R (upCmd f) s (6+16*(l-k)) (fun t => Changes SeekReg s t ∧ UpPost ids f start ans l t) := by
  have room := env.room; have fit := env.fits
  have zero {u : NatState} : Val R u 0 0 := Val.lit (by omega : 0<R)
  have one {u : NatState} : Val R u 1 1 := Val.lit (by omega : 1<R)
  have two {u : NatState} : Val R u 2 2 := Val.lit (by omega : 2<R)
  have vg : Val R s (reg 39) 1 := .var (by decide) go (by omega)
  have vf : Val R s (reg 38) 0 := .var (by decide) flag (by omega)
  have vk : Val R s (reg 35) k := .var (by decide) sk (by omega)
  have vl : Val R s (reg 12) l := .var (by decide) env.level (by omega)
  by_cases lt : k<l
  · obtain ⟨n,t,he,hn,ft,outcome⟩ := try_sibling env goal cl inside kl sk sp sw flag
    have tk := (ft.keep 35 (by decide)).trans sk; have tw := (ft.keep 37 (by decide)).trans sw
    have code := (ft.keep 39 (by decide)).trans go
    have fr := ft.mono (fun _ x => probe_seek x)
    rcases outcome with ⟨atP,no,none⟩|⟨atS,yes,found⟩
    · let u := t.put 36 (p/2)
      let v := u.put 35 (k+1)
      let z := v.put 37 (2^(k+1))
      have pl := piece_node_lt cl.start_piece inside (Nat.two_pow_pos k)
      have vp : Val R t (reg 36) p := .var (by decide) atP (by omega)
      have vv : Val R u (reg 35) k := .var (by decide) (by simpa [u,NatState.put] using tk) (by omega)
      have ww := Nat.pow_le_pow_right (by decide : 0<2) kl
      have vw : Val R v (reg 37) (2^k) := .var (by decide) (by simpa [v,u,NatState.put] using tw) (by omega)
      have w₁ : BEval R (.set 36 (reg 36/2)) t 1 u := (vp.bin .div two).assign _
      have w₂ : BEval R (incr 35) u 1 v := (vv.bin .add one).assign _
      have w₃ : BEval R (.set 37 (2*reg 37)) v 1 z := by
        have wr := (two.bin .mul vw).assign 37
        change BEval R (.set 37 (2*reg 37)) v 1 (v.put 37 (2*2^k)) at wr
        simpa [z,pow_succ,Nat.mul_comm] using wr
      have parent : BEval R parentCmd t 3 z := .seq w₁ (.seq w₂ (.seq w₃ (.skip _)))
      have tf : Val R t (reg 38) 0 := .var (by decide) no (by omega)
      have body : BEval R (upBody f) s (1+(1+(n+(4+0)))) z := zero.no vf (by decide) (vk.yes vl lt
        (.seq he (.seq (tf.yes one (by decide) parent) (.skip _))))
      have fz : Changes SeekReg s z := ((fr.put (by decide)).put (by decide)).put (by decide)
      have parentCl : Climbing ids f start ans (2^(k+1)) (p/2) := by
        simpa [pow_succ,Nat.mul_comm] using climb_parent goal cl none
      obtain ⟨m,last,run,bm,fl,post⟩ := up_run (env.frame fz) goal parentCl inside lt
        (by simp [z,v,NatState.put]) (by simp [z,v,u,NatState.put]) (natPut_here ..)
        (by simpa [z,v,u,NatState.put] using no) (by simpa [z,v,u,NatState.put] using code)
      exact ⟨_,last,.more ⟨zero.small,vg.small⟩ (vg.eval ▸ Nat.zero_lt_one) body run,by omega,fz.trans fl,post⟩
    · have tf : Val R t (reg 38) 1 := .var (by decide) yes (by omega)
      have body : BEval R (upBody f) s (1+(1+(n+(1+0)))) t := zero.no vf (by decide) (vk.yes vl lt
        (.seq he (.seq (tf.no one (by decide) (.skip _)) (.skip _))))
      obtain ⟨m,last,run,bm,fl,post⟩ := found_stop (by omega : 2<R) found kl tk atS tw yes code
      exact ⟨_,last,.more ⟨zero.small,vg.small⟩ (vg.eval ▸ Nat.zero_lt_one) body run,by omega,fr.trans fl,post⟩
  · have eq : k=l := by omega
    let t := s.put 39 0
    have last : Val R t (reg 39) 0 := .var (by decide) (natPut_here ..) (by omega)
    have stop : BEval R (upCmd f) t 1 t := .stop ⟨zero.small,last.small⟩ (last.eval ▸ Nat.le_refl 0)
    have body : BEval R (upBody f) s 3 t := zero.no vf (by decide) (vk.no vl (by omega) (zero.assign _))
    exact ⟨5,t,.more ⟨zero.small,vg.small⟩ (vg.eval ▸ Nat.zero_lt_one) body stop,by omega,
      (Changes.refl _).put (by decide),Or.inl ⟨by simpa [t,NatState.put] using flag,climbing_root goal cl inside (eq ▸ fit)⟩⟩
termination_by l-k
decreasing_by omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem up_preserves_result {R f s n t} (run : BEval R (upCmd f) s n t) : t.mem 27=s.mem 27 := by
  apply run.keep
  simp [upCmd,upBody,advanceCmd,parentCmd,probeCmd,cmds,incr,Cmd.avoids]

theorem live_leaf (ids S j) : HasLive ids S 1 j ↔ LiveAt ids S j := by
  constructor
  · rintro ⟨i,hi,loc⟩
    have eq : i=j := by simp [Piece] at loc;omega
    exact eq ▸ hi
  · exact fun h => ⟨j,h,by simp [Piece]⟩

private abbrev finishSeek (f : Bool) := Cmd.ifLt 0 (reg 38) (cmds [downCmd f,.set 27 (reg 36)]) .skip

private theorem finish_seek_run {R f l b ids S start ans s}
    (env : SeekInput R l b ids S s) (goal : Nearest ids S f start ans) (post : UpPost ids f start ans l s)
    (sentinel : s.mem 27 = ids.length) :
    BRun R (finishSeek f) s (3+8*l) (fun u => Changes SeekReg s u ∧ u.mem 27=ans) := by
  have room := env.room; have fit := env.fits; have bound := goal.bound
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  rcases post with ⟨none,empty⟩|⟨found,k,p,kl,vk,vp,vw,located⟩
  · have flag : Val R s (reg 38) 0 := .var (by decide) none (by omega)
    exact ⟨1,s,zero.no flag (by decide) (.skip _),by omega,Changes.refl _,sentinel.trans empty.symm⟩
  · obtain ⟨n,t,he,hn,ft,val⟩ := down_run env goal located kl vk vp vw
    have flag : Val R s (reg 38) 1 := .var (by decide) found (by omega)
    have result : Val R t (reg 36) ans := .var (by decide) val (by omega)
    exact ⟨_,_,zero.yes flag (by decide) (.seq he (.seq (result.assign _) (.skip _))),
      by omega,ft.put (by decide),natPut_here ..⟩

theorem seek_slot_run {R l b ids S f start ans s} (env : SeekInput R l b ids S s)
    (goal : Nearest ids S f start ans) (whereStart : s.mem 26=start)
    (startSmall : start<R) (domain : start < ids.length ∨ f=true) :
    BRun R (seekSlot f) s (40*(l+1)) (fun t => Changes SeekReg s t ∧ t.mem 27 = ans) := by
  have room := env.room; have fit := env.fits
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  have one {t : NatState} : Val R t 1 1 := Val.lit (by omega : 1<R)
  let a := s.put 27 ids.length
  have fa : Changes SeekReg s a := (Changes.refl _).put (by decide)
  have ea := env.frame fa
  have vn : Val R s (reg 14) ids.length := .var (by decide) env.length (by omega)
  have vn' : Val R a (reg 14) ids.length := .var (by decide) ea.length (by omega)
  have va : Val R a (reg 26) start := .var (by decide) ((fa.keep _ (by decide)).trans whereStart) startSmall
  by_cases inside : start < ids.length
  · let u := a.put 35 0
    let v := u.put 36 start
    let t := v.put 37 1
    let flag := occupied ids S 0 start
    let z := t.put 38 flag
    let q := z.put 39 1
    have ft : Changes SeekReg s t := ((fa.put (by decide)).put (by decide)).put (by decide)
    have fq : Changes SeekReg s q := (ft.put (by decide)).put (by decide)
    have et := env.frame ft
    have startV : Val R u (reg 26) start := .var (by decide) (by simpa [u,a,NatState.put] using whereStart) startSmall
    have startT : Val R t (reg 26) start := .var (by decide) ((ft.keep _ (by decide)).trans whereStart) startSmall
    have load : Val R t (occExpr 0 (reg 26)) flag := et.occ zero startT (Nat.zero_le _) (by simpa using inside)
    have q35 : q.mem 35=0 := by simp [q,z,t,v,u,NatState.put]
    have q36 : q.mem 36=start := by simp [q,z,t,v,NatState.put]
    have q37 : q.mem 37=2^0 := by simp [q,z,t,NatState.put]
    have q38 : q.mem 38=flag := by simp [q,z,NatState.put]
    have q27 : q.mem 27=ids.length := by simp [q,z,t,v,u,a,NatState.put]
    have upward : BRun R (upCmd f) q (6+16*l) (fun t => Changes SeekReg q t ∧ UpPost ids f start ans l t) := by
      by_cases lit : LiveAt ids S start
      · have positive : 0<flag := occ_pos.mpr (by simpa only [pow_zero] using (live_leaf ..).mpr lit)
        have oneFlag : flag=1 := by have := occ_le_one ids S 0 start; change flag ≤ 1 at this;omega
        obtain ⟨n,t,he,hn,post⟩ := found_stop (by omega : 2<R) ((seek_leaf goal).1 lit) (Nat.zero_le l) q35 q36 q37
          (q38.trans oneFlag) (natPut_here ..)
        exact ⟨n,t,he,by omega,post⟩
      · have neg : ¬HasLive ids S (2^0) start := by simpa [live_leaf] using lit
        have zeroFlag : flag=0 := Nat.eq_zero_of_not_pos (fun hh => neg (occ_pos.mp hh))
        simpa using up_run (env.frame fq) goal ((seek_leaf goal).2 lit) inside (Nat.zero_le l)
          q35 q36 q37 (q38.trans zeroFlag) (natPut_here ..)
    obtain ⟨n,y,hy,hn,fy,post⟩ := upward
    obtain ⟨m,last,hm,bm,fl,ansEq⟩ := finish_seek_run (env.frame (fq.trans fy)) goal post
      ((up_preserves_result hy).trans q27)
    refine ⟨_,last,.seq (vn.assign _) (.seq (va.yes vn' inside (.seq (zero.assign _)
      (.seq (startV.assign _) (.seq (one.assign _) (.seq (load.assign _) (.seq (one.assign _)
        (.seq hy (.seq hm (.skip _))))))))) (.skip _)),by omega,(fq.trans fy).trans fl,ansEq⟩
  · have dir := domain.resolve_left inside
    have answer : ans=ids.length := by
      by_contra! diff; have lt : ans < ids.length := lt_of_le_of_ne goal.bound diff
      have ⟨_,elig⟩ := goal.live lt; simp [dir,DirLe] at elig;omega
    exact ⟨2,a,.seq (vn.assign _) (.seq (va.no vn' (Nat.le_of_not_gt inside) (.skip _)) (.skip _)),
      by omega,fa,(natPut_here ..).trans answer.symm⟩

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

def encodedSlot (ids : List ℕ) (j : ℕ) := (ids[j]?.map Nat.succ).getD 0

theorem encoded_empty {ids : List ℕ} : encodedSlot ids ids.length = 0 := by simp [encodedSlot]
theorem encoded_some {ids : List ℕ} {j i : ℕ} (h : ids[j]?=some i) : encodedSlot ids j=i+1 := by simp [encodedSlot,h]

theorem next_nearest {ids S j z} (n : Nearest ids S true (j+1) z) :
    nextLive ids S j = encodedSlot ids z := by
  classical
  by_cases inside : z < ids.length
  · have ⟨⟨x,hx,mem⟩,le⟩ := n.live inside
    change j+1≤z at le
    have find : (ids.drop (j+1)).find? (fun i => decide (i∈S)) = some x := by
      apply List.find?_eq_some_iff_getElem.mpr
      refine ⟨by simpa using mem,z-(j+1),by simp;omega,?_,?_⟩
      · simp only [List.getElem_drop,Nat.add_sub_of_le le]; exact (List.getElem?_eq_some_iff.mp hx).2
      · intro a ha
        simp only [List.getElem_drop,Bool.not_eq_true',decide_eq_false_iff_not]
        intro live
        have hidx : j+1+a < ids.length := by omega
        have hlive : LiveAt ids S (j+1+a) := ⟨_,List.getElem?_eq_getElem hidx,live⟩
        have min := (n.first _ hlive (by change j+1≤j+1+a;omega)).2
        change z≤j+1+a at min;omega
    simp [nextLive,encodedSlot,hx,find]
  · have eq : z=ids.length := le_antisymm n.bound (by omega)
    rw [eq,encoded_empty]
    have find : (ids.drop (j+1)).find? (fun i => decide (i∈S)) = none := by
      apply List.find?_eq_none.mpr
      intro i hm h
      obtain ⟨a,ha,val⟩ := List.mem_iff_getElem.mp hm
      have lim : j+1+a < ids.length := by simp at ha;omega
      have lookup : ids[j+1+a]?=some i := by
        rw [List.getElem?_eq_getElem lim]; exact congrArg some (by simpa only [List.getElem_drop] using val)
      exact inside (n.first _ ⟨i,lookup,by simpa using h⟩ (by change j+1≤j+1+a;omega)).1
    simp [nextLive,find]

theorem next_small {ids : List ℕ} {S : Set ℕ} {R : ℕ}
    (h : ∀ i ∈ ids, i+1<R) (pos : 0<R) (j : ℕ) : nextLive ids S j<R := by
  obtain ⟨z,hz⟩ := nearest_exists ids S true (j+1)
  rw [next_nearest hz]
  cases hx : ids[z]? with
  | none => simpa [encodedSlot,hx] using pos
  | some i => rw [encoded_some hx]; exact h i (List.mem_of_getElem? hx)

theorem erased_slot {ids : List ℕ} {S : Set ℕ} {deleted t j : ℕ} (nd : ids.Nodup) (hx : ids[t]?=some deleted) :
    LiveAt ids (S \ {deleted}) j ↔ LiveAt ids S j ∧ j≠t := by
  constructor
  · rintro ⟨i,hi,mem⟩
    refine ⟨⟨i,hi,mem.1⟩,?_⟩
    rintro rfl; rw [hi] at hx; cases hx; exact mem.2 rfl
  · rintro ⟨⟨i,hi,live⟩,ne⟩
    refine ⟨i,hi,live,?_⟩
    intro eq; change i=deleted at eq
    obtain ⟨hit,val⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨htt,delval⟩ := List.getElem?_eq_some_iff.mp hx
    exact ne (nd.getElem_inj_iff.mp (val.trans (eq.trans delval.symm)))

theorem next_skip_erased {ids S t j x} (nd : ids.Nodup) (hx : ids[t]?=some x)
    (miss : ¬Nearest ids S true (j+1) t) :
    nextLive ids (S \ {x}) j = nextLive ids S j := by
  obtain ⟨z,hz⟩ := nearest_exists ids S true (j+1)
  have diff : z≠t := fun eq => miss (eq ▸ hz)
  have updated : Nearest ids (S \ {x}) true (j+1) z := by
    refine ⟨hz.bound,fun inside => ?_,fun k hk el => hz.first k ((erased_slot nd hx).mp hk).1 el⟩
    obtain ⟨live,el⟩ := hz.live inside
    exact ⟨(erased_slot nd hx).mpr ⟨live,diff⟩,el⟩
  rw [next_nearest updated,next_nearest hz]

theorem next_replace_erased {ids S t p x} (nd : ids.Nodup) (hx : ids[t]?=some x)
    (lt : p<t) (gap : ∀ k, p<k → k<t → ¬ LiveAt ids S k) :
    nextLive ids (S \ {x}) p = nextLive ids S t := by
  obtain ⟨z,hz⟩ := nearest_exists ids S true (t+1)
  have updated : Nearest ids (S \ {x}) true (p+1) z := by
    refine ⟨hz.bound,fun inside => ?_,?_⟩
    · obtain ⟨live,el⟩ := hz.live inside
      change t+1≤z at el
      exact ⟨(erased_slot nd hx).mpr ⟨live,by omega⟩,by change p+1≤z;omega⟩
    · intro k hk el; obtain ⟨live,diff⟩ := (erased_slot nd hx).mp hk
      apply hz.first k live
      change p+1≤k at el; change t+1≤k
      by_contra! h; exact gap k (by omega) (by omega) live
  rw [next_nearest updated,next_nearest hz]

end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
def NodeThreads (m : ℕ → ℕ) (ids : List ℕ) (S : Set ℕ) (l b : ℕ) : Prop :=
  ∀ j, LiveAt ids S j → m (addr 5 l b j) = nextLive ids S j


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
structure NodeRep (m : ℕ → ℕ) (ids : List ℕ) (S : Set ℕ) (l b : ℕ) : Prop where
  slots : ∀ j i, ids[j]?=some i → m (addr 3 l b j)=i ∧ m (addr 4 l b i)=j
  threads : NodeThreads m ids S l b
  bits : ∀ k ≤ l, ∀ j, j*2^k < ids.length → m (addr 6 l b (Nat.pair k j))=occupied ids S k j


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem catalog_members {pts : Points} (l b i : ℕ) :
    i∈catalog pts l b ↔ i<pts.length ∧ (xOrder pts).idxOf i/2^l=b := by
  rw [← radix_bucket_correct]
  simp [Radix.yStream,Radix.byKey,Radix.bucketID,xOrder_ids]
  intro _; exact decide_eq_true_iff


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem Layout.node {m pts S} (h : Layout m pts S) {k b} (hk : k≤height pts.length) (hb : b*2^k<pts.length) :
    NodeRep m (catalog pts k b) S k b := by
  obtain ⟨slots,bits⟩ := h.2.2.2 k hk b hb
  exact ⟨fun j i opt => ⟨(slots j i opt).1,(slots j i opt).2.1⟩,
    fun j ⟨i,opt,live⟩ => (slots j i opt).2.2 live,bits⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem cap_room (σ : ℕ) : 32*(σ+1)+256 < cap σ := by
  have p := Nat.pow_le_pow_right (n:=σ+3) (by omega) (by decide : 6≤8)
  exact lt_of_lt_of_le (by nlinarith [Nat.zero_le (σ^3),Nat.zero_le (σ^4),Nat.zero_le (σ^5),Nat.zero_le (σ^6)] :
    32*(σ+1)+256 < (σ+3)^6) p


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem layout_congr {f g : ℕ → ℕ} {pts S} (h : Layout f pts S)
    (four : g 4 = f 4) (heap : ∀ i ≥ 128, g i = f i) : Layout g pts S := by
  have ha (a b c d) : g (addr a b c d) = f (addr a b c d) := heap _ (by simp [addr])
  simpa only [Layout, four, ha] using h


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

abbrev BinReg (r : ℕ) := 28 ≤ r ∧ r ≤ 30

private theorem half_shrinks_clog {m d : ℕ} (h : 0<d) (hm : m ≤ d/2) :
    Nat.clog 2 (m+1)+1 ≤ Nat.clog 2 (d+1) := by
  let k := Nat.clog 2 (d+1)
  have kp : 0 < k := Nat.clog_pos (by decide) (by omega)
  have fits := Nat.le_pow_clog (by decide : 1<2) (d+1)
  change d+1 ≤ 2^k at fits
  have poweq : 2^k = 2^(k-1)*2 := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [poweq] at fits
  have child := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (by omega : m+1 ≤ 2^(k-1))
  change _ ≤ k; omega

/-- Search a monotone threshold with first satisfying index cut, allowing the
two sentinel cuts 0 and N. Only three local variables may change. -/
theorem lower_bound_run {R N cut : ℕ} {len threshold : Expr} {key : Expr → Expr} (s : NatState)
    (nsmall : N<R) (room : 2<R) (bound : cut≤N)
    (startLen : Val R (s.put 28 0) len N)
    (lookup : ∀ t, Changes BinReg s t → ∀ j < N, t.mem 30=j →
      (key (reg 30)).small R t.mem ∧ threshold.small R t.mem ∧
        ((key (reg 30)).eval t.mem < threshold.eval t.mem ↔ j < cut)) :
    BRun R (lowerBound len threshold key) s (3+4*Nat.clog 2 (N+1))
      (fun t => Changes BinReg s t ∧ t.mem 28=cut) := by
  let I := fun t => Changes BinReg s t ∧ t.mem 28 ≤ cut ∧ cut ≤ t.mem 29 ∧ t.mem 29≤N
  let pot := fun t : NatState => 1+4*Nat.clog 2 (t.mem 29-t.mem 28+1)
  let u := s.put 28 0
  let v := u.put 29 N
  have zero {t : NatState} : Val R t 0 0 := Val.lit (by omega : 0<R)
  have one {t : NatState} : Val R t 1 1 := Val.lit (by omega : 1<R)
  have two {t : NatState} : Val R t 2 2 := Val.lit room
  have initial : I v := by
    refine ⟨((Changes.refl _).put (by decide)).put (by decide),?_,by simpa [v] using bound,by simp [v]⟩
    simp [v,u,NatState.put]
  let body := cmds [.set 30 ((reg 28+reg 29)/2),
    .ifLt (key (reg 30)) threshold (.set 28 (reg 30+1)) (.set 29 (reg 30))]
  have work := while_bounded (R := R) (a := reg 28) (b := reg 29) (body := body)
    I pot (fun t ⟨_,lo,hi,nn⟩ => ⟨smallReg (by decide) (by omega),smallReg (by decide) (by omega)⟩)
    (fun t _ => by dsimp [pot]; omega)
    (fun t ⟨fr,lo,hi,nn⟩ test => by
      change t.mem 28<t.mem 29 at test
      let a := t.mem 28
      let b := t.mem 29
      let m := (a+b)/2
      let z := t.put 30 m
      have ma : a ≤ m := by dsimp [a,b,m];omega
      have mb : m<b := by dsimp [a,b,m];omega
      have mn : m<N := mb.trans_le nn
      have vm : Val R z (reg 30) m := .var (by decide) (natPut_here ..) (mn.trans nsmall)
      have vp : Val R t (reg 28) a := .var (by decide) rfl (by dsimp [a]; omega)
      have vq : Val R t (reg 29) b := .var (by decide) rfl (by dsimp [b]; omega)
      have wm : BEval R (.set 30 ((reg 28+reg 29)/2)) t 1 z := ((vp.bin .add vq).bin .div two).assign _
      have fz : Changes BinReg s z := fr.put (by decide)
      obtain ⟨small,st,cond⟩ := lookup z fz m mn (natPut_here ..)
      have smaller (d : ℕ) (hd : d≤(b-a)/2) := half_shrinks_clog (show 0<b-a by dsimp [a,b];omega) hd
      by_cases yes : m<cut
      · let last := z.put 28 (m+1)
        have branch : BEval R (.ifLt (key (reg 30)) threshold (.set 28 (reg 30+1)) (.set 29 (reg 30))) z 2 last :=
          .yes ⟨small,st⟩ (cond.mpr yes) ((vm.bin .add one).assign 28)
        have ub : last.mem 29=b := by simp [last,z,NatState.put,b]
        have lb : last.mem 28=m+1 := natPut_here ..
        have shr := smaller (b-(m+1)) (by dsimp [m];omega)
        refine ⟨3,last,.seq wm (.seq branch (.skip _)),⟨fz.put (by decide),by rw [lb];omega,ub ▸ hi,ub ▸ nn⟩,?_⟩
        change 1+3+(1+4*Nat.clog 2 (last.mem 29-last.mem 28+1)) ≤ 1+4*Nat.clog 2 (b-a+1)
        rw [ub,lb];omega
      · let last := z.put 29 m
        have branch : BEval R (.ifLt (key (reg 30)) threshold (.set 28 (reg 30+1)) (.set 29 (reg 30))) z 2 last :=
          .no ⟨small,st⟩ (Nat.le_of_not_gt fun hh => yes (cond.mp hh)) (vm.assign 29)
        have lb : last.mem 28=a := by simp [last,z,NatState.put,a]
        have ub : last.mem 29=m := natPut_here ..
        have shr := smaller (m-a) (by dsimp [m];omega)
        refine ⟨3,last,.seq wm (.seq branch (.skip _)),⟨fz.put (by decide),lb ▸ lo,by rw [ub];omega,ub ▸ mn.le⟩,?_⟩
        change 1+3+(1+4*Nat.clog 2 (last.mem 29-last.mem 28+1)) ≤ 1+4*Nat.clog 2 (b-a+1)
        rw [ub,lb];omega) v initial
  obtain ⟨n,t,he,hn,⟨fr,lo,hi,_⟩,stop⟩ := work
  refine ⟨1+(1+(n+0)),t,.seq (zero.assign _) (.seq (startLen.assign _) (.seq he (.skip _))),?_,fr,?_⟩
  · simp [pot,v,u,NatState.put] at hn; omega
  · change t.mem 29 ≤ t.mem 28 at stop; omega

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM

abbrev Y (pts : Points) (i : ℕ) := (point pts i).2.1
abbrev X (pts : Points) (i : ℕ) := (point pts i).1

def OrderedKeys (ids : List ℕ) (key : ℕ → ℕ) := ∀ j k (hj : j < ids.length) (hk : k < ids.length), j≤k → key ids[j] ≤ key ids[k]

theorem sorted_keys (key : ℕ → ℕ) (xs : List ℕ) : OrderedKeys (Radix.byKey key xs) key := by
  let rel := fun i j => decide (key i ≤ key j)
  have trans : ∀ a b c, rel a b → rel b c → rel a c := by simp [rel];exact fun _ _ _ => le_trans
  have total : ∀ a b, rel a b || rel b a := by simp [rel];exact fun _ _ => le_total _ _
  have pair := List.pairwise_iff_getElem.mp (List.pairwise_mergeSort trans total xs)
  intro j k hj hk le
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact of_decide_eq_true (pair j k hj hk lt)

theorem ordered_x (pts : Points) : OrderedKeys (xOrder pts) (X pts) := sorted_keys _ _
theorem ordered_y (pts : Points) (l b) : OrderedKeys (catalog pts l b) (Y pts) := sorted_keys _ _

structure Cut (ids : List ℕ) (key : ℕ → ℕ) (v q : ℕ) : Prop where
  bound : q ≤ ids.length
  spec : ∀ j (hj : j < ids.length), key ids[j] < v ↔ j<q

theorem cut_exists (ids : List ℕ) (key : ℕ → ℕ) (o : OrderedKeys ids key) (v : ℕ) : ∃ q, Cut ids key v q := by
  obtain ⟨q,h⟩ := nearest_exists ids {i | v≤key i} true 0
  refine ⟨q,h.bound,?_⟩
  intro j hj
  constructor
  · intro less
    by_contra! le
    have hq : q < ids.length := le.trans_lt hj
    have live := (live_at_get (List.getElem?_eq_getElem hq)).mp (h.live hq).1
    change v≤key ids[q] at live
    exact (Nat.not_le_of_lt less) (live.trans (o q j hq hj le))
  · intro before
    by_contra! large
    have m := (h.first j ⟨ids[j],List.getElem?_eq_getElem hj,large⟩ (Nat.zero_le _)).2
    change q≤j at m;omega

theorem opt_rank {ids : List ℕ} (nd : ids.Nodup) {j x} (opt : ids[j]?=some x) : ids.idxOf x=j := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp opt
  exact nd.idxOf_getElem j lt

def SuffixHit (ids : List ℕ) (S : Set ℕ) (key : ℕ → ℕ) (p d i : ℕ) :=
  i∈ids ∧ i∈S ∧ p ≤ ids.idxOf i ∧ key i≤d

noncomputable def hitCount (P : Prop) : ℕ := by classical exact if P then 1 else 0
theorem hit_yes {P} (h : P) : hitCount P=1 := if_pos h
theorem hit_no {P} (h : ¬P) : hitCount P=0 := if_neg h

theorem suffix_empty {ids S key p d q} (h : Nearest ids S true p q) (out : q=ids.length) (i) :
    ¬SuffixHit ids S key p d i := by
  rintro ⟨mem,live,after,_⟩
  have b := (h.first _ ⟨i,List.getElem?_idxOf mem,live⟩ after).1
  omega

theorem suffix_above {ids S key p d q x} (h : Nearest ids S true p q) (o : OrderedKeys ids key)
    (opt : ids[q]?=some x) (large : d<key x) (i) : ¬SuffixHit ids S key p d i := by
  rintro ⟨mem,live,after,ok⟩
  have le := (h.first _ ⟨i,List.getElem?_idxOf mem,live⟩ after).2
  obtain ⟨b,v⟩ := List.getElem?_eq_some_iff.mp opt
  obtain ⟨bi,vi⟩ := List.getElem?_eq_some_iff.mp (List.getElem?_idxOf mem)
  have k := o q _ b bi le
  rw [v,vi] at k;omega

theorem suffix_cons {ids S key p d q x} (h : Nearest ids S true p q) (nd : ids.Nodup)
    (opt : ids[q]?=some x) (ok : key x≤d) (i) :
    hitCount (SuffixHit ids S key (q+1) d i)+(if x=i then 1 else 0)=hitCount (SuffixHit ids S key p d i) := by
  obtain ⟨b,_⟩ := List.getElem?_eq_some_iff.mp opt
  have pq : p≤q := (h.live b).2
  have rx := opt_rank nd opt
  by_cases eq : x=i
  · subst i; rw [if_pos rfl,hit_no (P:=SuffixHit ids S key (q+1) d x) (fun u => by have := u.2.2.1;omega),
      hit_yes (P:=SuffixHit ids S key p d x) ⟨List.mem_of_getElem? opt,(live_at_get opt).mp (h.live b).1,by omega,ok⟩]
  · rw [if_neg eq,Nat.add_zero]
    apply congrArg hitCount;apply propext
    constructor
    · rintro ⟨m,l,r,k⟩;exact ⟨m,l,by omega,k⟩
    · rintro ⟨m,l,r,k⟩
      have xi := List.getElem?_idxOf m
      have le : q ≤ ids.idxOf i := (h.first _ ⟨i,xi,l⟩ r).2
      have ne : q≠ids.idxOf i := by intro e;rw [← e,opt] at xi;exact eq (Option.some.inj xi)
      exact ⟨m,l,by omega,k⟩

structure Emitted (W : ℕ → Prop) (s t : NatState) (out : List ℕ) : Prop where
  input : t.input=s.input
  output : t.output=s.output++out
  keep : ∀ a, ¬W a → t.mem a=s.mem a

theorem Changes.emits {W s t} (h : Changes W s t) : Emitted W s t [] := ⟨h.input,by simpa using h.output,h.keep⟩
theorem Emitted.trans {W s t u a b} (h : Emitted W s t a) (f : Emitted W t u b) : Emitted W s u (a++b) :=
  ⟨f.input.trans h.input,by rw [f.output,h.output,List.append_assoc],fun i hi => (f.keep i hi).trans (h.keep i hi)⟩
theorem Emitted.mono {W V s t out} (h : Emitted W s t out) (sub : ∀ a, W a → V a) : Emitted V s t out :=
  ⟨h.input,h.output,fun a ha => h.keep a (fun h => ha (sub a h))⟩

abbrev WalkReg (r : ℕ) := r=45 ∨ r=46
abbrev QueryReg (r : ℕ) := 8≤r ∧ r≤56
theorem queryHeap {r} (le : 128≤r) : ¬QueryReg r := by unfold QueryReg;omega
theorem emitted_layout {W pts S s t out} (h : Emitted W s t out) (sub : ∀ r,W r → QueryReg r) (lay : Layout s.mem pts S) :
    Layout t.mem pts S := layout_congr lay (h.keep _ (fun x => (by decide : ¬QueryReg 4) (sub 4 x)))
      (fun a ha => h.keep _ (fun x => queryHeap ha (sub a x)))
theorem layout_put {pts S r v} {s : NatState} (h : Layout s.mem pts S) (lo : 4<r) (hi : r<64) : Layout (s.put r v).mem pts S :=
  layout_congr h (natPut_other _ _ _ _ (by omega)) (fun a ha => natPut_other _ _ _ _ (by omega))

theorem globalVal {R s e i f x} (room : 128<R) (ff : f<R) (vi : Val R s e i)
    (cell : s.mem (addr f 0 0 i)=x) (small : x<R) : Val R s (table (.lit f) 0 0 e) x :=
  (Val.addr room (Val.lit ff) (Val.lit (by omega : 0<R)) (Val.lit (by omega : 0<R)) vi).load (addr_external ..) cell small

theorem fieldVal {R s e i f l b x} (room : 128<R) (ff : f<R) (vl : Val R s (.reg 12) l)
    (vb : Val R s (.reg 13) b) (vi : Val R s e i) (cell : s.mem (addr f l b i)=x) (small : x<R) :
    Val R s (cf (.lit f) e) x := (Val.addr room (Val.lit ff) vl vb vi).load (addr_external ..) cell small

end DynApproxIdx.Main.RangeTree.RAM

namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RectangleWitness
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem samples_empty {P : ℕ → Prop} (h : ∀ i, ¬ P i) : Samples [] P :=
  ⟨by simp,fun ⟨i,p⟩ => (h i p).elim⟩
theorem samples_one {P : ℕ → Prop} {x : ℕ} (h : P x) : Samples [x] P :=
  ⟨by simpa using h, by simp⟩
theorem samples_iff {out : List ℕ} {P Q : ℕ → Prop}
    (h : Samples out P) (eq : ∀ i, P i ↔ Q i) : Samples out Q :=
  ⟨fun i hi => (eq i).mp (h.1 i hi),fun ⟨i,hi⟩ => h.2 ⟨i,(eq i).mpr hi⟩⟩
theorem samples_join {a b : List ℕ} {P Q : ℕ → Prop} (h : Samples a P) (k : Samples b Q) :
    Samples (a++b) (fun i => P i ∨ Q i) := by
  constructor
  · intro i hi
    rcases List.mem_append.mp hi with x|x
    · exact Or.inl (h.1 i x)
    · exact Or.inr (k.1 i x)
  · rintro ⟨i,hi|hi⟩ empty
    · exact h.2 ⟨i,hi⟩ (List.append_eq_nil_iff.mp empty).1
    · exact k.2 ⟨i,hi⟩ (List.append_eq_nil_iff.mp empty).2
structure WalkEnv (σ : ℕ) (pts : Points) (S : Set ℕ) (l b d : ℕ) (s : NatState) : Prop where
  words : BoundedWords (pointWords pts) σ
  layout : Layout s.mem pts S
  level : s.mem 12=l
  block : s.mem 13=b
  upper : s.mem 54=d
  valid : l≤height pts.length
  inside : b*2^l<pts.length
  room : 4*2^l+l+b+130<cap σ
  bound : d<cap σ

theorem WalkEnv.frame {σ pts S l b d s t out} (h : WalkEnv σ pts S l b d s) (f : Emitted WalkReg s t out) : WalkEnv σ pts S l b d t :=
  ⟨h.words,emitted_layout f (fun a ha => by rcases ha with rfl|rfl <;> decide) h.layout,
    (f.keep _ (by decide)).trans h.level,(f.keep _ (by decide)).trans h.block,(f.keep _ (by decide)).trans h.upper,
    h.valid,h.inside,h.room,h.bound⟩

theorem sample_slot_run {σ pts S l b d s p q} (env : WalkEnv σ pts S l b d s)
    (near : Nearest (catalog pts l b) S true p q) (at45 : s.mem 45=encodedSlot (catalog pts l b) q) :
    ∃ n t out, BEval (cap σ) candidate s n t ∧ Emitted WalkReg s t out ∧
      Samples out (SuffixHit (catalog pts l b) S (Y pts) p d) ∧ out.length≤1 ∧ n≤8 := by
  let ids := catalog pts l b
  have room := env.room;have size := (words_point_le env.words).1;have base := cap_room σ
  have zero {t : NatState} : Val (cap σ) t 0 0 := Val.lit (by omega : 0<cap σ)
  have one {t : NatState} : Val (cap σ) t 1 1 := Val.lit (by omega : 1<cap σ)
  by_cases inside : q < ids.length
  · obtain ⟨⟨x,opt,live⟩,le⟩ := near.live inside
    have xi := catalog_mem_lt (List.mem_of_getElem? opt)
    have val := at45.trans (encoded_some opt)
    have vi : Val (cap σ) s (reg 45) (x+1) := .var (by decide) val (by omega)
    have guard : (0 : Expr).eval s.mem < (reg 45).eval s.mem := by change 0<s.mem 45;omega
    let u := s.put 46 x
    have write46 : BEval (cap σ) (.set 46 (reg 45-1)) s 1 u := by
      have z := (vi.bin .sub one).assign 46
      change BEval _ (.set 46 (reg 45-1)) s 1 (s.put 46 (x+1-1)) at z
      simpa only [Nat.add_sub_cancel] using z
    have fu : Changes WalkReg s u := (Changes.refl _).put (by decide)
    have eu := env.frame fu.emits
    have vx : Val (cap σ) u (reg 46) x := .var (by decide) (natPut_here ..) (by omega)
    have vd : Val (cap σ) u (reg 54) d := .var (by decide) eu.upper env.bound
    have vy := globalVal (by omega) (by omega : 1<cap σ) vx (eu.layout.2.1 x xi).2
      ((point_key_bound env.words xi).2.trans_lt (cap_gt_sigma σ))
    by_cases large : d<Y pts x

    · exact ⟨_,u,[],zero.yes vi (by omega) (.seq write46 (.seq (vd.yes vy large (.skip _)) (.skip _))),
          fu.emits,samples_empty (suffix_above near (ordered_y pts l b) opt large),by decide,by decide⟩
    · let v : NatState := {u with output:=u.output++[x]}
      have write : BEval (cap σ) (.write (reg 46)) u 1 v := by
        have h : BEval (cap σ) (.write (reg 46)) u 1 {u with output:=u.output++[(reg 46).eval u.mem]} := .write vx.small
        simpa only [vx.eval] using h
      have fv : Emitted WalkReg s v [x] := ⟨fu.input,by change u.output++[x]=_;rw [fu.output],fu.keep⟩

      have slot : ids.idxOf x=q := opt_rank (catalog_nodup ..) opt
      change p ≤ q at le
      have insideX : SuffixHit ids S (Y pts) p d x := ⟨List.mem_of_getElem? opt,live,by omega,by omega⟩
      exact ⟨_,v,[x],zero.yes vi (by omega) (.seq write46 (.seq (vd.no vy (Nat.le_of_not_gt large) write) (.skip _))),
        fv,samples_one insideX,by simp,by decide⟩
  · have eq : q=(catalog pts l b).length := le_antisymm near.bound (Nat.le_of_not_gt inside)
    have v0 := at45.trans (eq ▸ encoded_empty)
    have done : Val (cap σ) s (reg 45) 0 := .var (by decide) v0 (by omega)
    exact ⟨_,s,[],zero.no done (by omega) (.skip _),(Changes.refl _).emits,samples_empty (suffix_empty near eq),by decide,by decide⟩


abbrev NodeReg (r : ℕ) := r=14 ∨ 26≤r ∧ r≤46
theorem node_query {r} (h : NodeReg r) : QueryReg r := by rcases h with rfl|h <;> unfold QueryReg <;> omega
theorem seek_node {r} (h : SeekReg r) : NodeReg r := by rcases h with rfl|h <;> right <;> omega
theorem bin_node {r} (h : BinReg r) : NodeReg r := by unfold BinReg at h;right;omega

theorem height_room (n : ℕ) : max 1 n≤2^(height n) := Nat.le_pow_clog (by decide : 1<2) _
theorem clog_for_search {n N : ℕ} (h : N≤n) : Nat.clog 2 (N+1) ≤ H n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  have b := height_room n;have p := Nat.two_pow_pos (height n)
  unfold H;rw [pow_succ];omega

theorem counts_one_node {pts l b c d cut S} (hc : Cut (catalog pts l b) (Y pts) c cut) (i) :
    hitCount (SuffixHit (catalog pts l b) S (Y pts) cut d i)= catalogHits pts S [(l,b)] c d i := by
  classical
  by_cases mem : i∈catalog pts l b
  · have ⟨len,eq⟩ := (catalog_members ..).mp mem
    have ⟨j,hj⟩ := List.getElem?_eq_some_iff.mp (List.getElem?_idxOf mem)
    have spec := hc.spec _ j;rw [hj] at spec
    have low : (cut≤(catalog pts l b).idxOf i) ↔ c≤Y pts i := by omega
    simp [SuffixHit,hitCount,mem,low,catalogHits,len,containsRank,eq,Y]
  · have no := hit_no (P:=SuffixHit (catalog pts l b) S (Y pts) cut d i) (fun u => mem u.1)
    rw [no];unfold catalogHits
    split
    · rename_i h
      have ne : (xOrder pts).idxOf i/2^l≠b := fun eq => mem ((catalog_members ..).mpr ⟨h.1,eq⟩)
      simp [containsRank,ne]
    · rfl

theorem sample_node_run {pts σ S s l b c d} (env : WalkEnv σ pts S l b d s)
    (low : s.mem 53=c) (cs : c<cap σ) (width : s.mem 8=2^l) :
    ∃ n t out, BEval (cap σ) RectangleWitness.node s n t ∧ Emitted NodeReg s t out ∧
      Samples out (fun i => 0<catalogHits pts S [(l,b)] c d i) ∧ out.length≤1 ∧ n≤72*H pts.length := by
  let ids := catalog pts l b
  have il : ids.length=min (2^l) (pts.length-b*2^l) := catalog_length ..
  have fit : ids.length≤2^l := il.trans_le (min_le_left ..)
  have size := (words_point_le env.words).1;have room := env.room;have capL := cap_room σ
  have siz : ids.length≤pts.length := (il.trans_le (min_le_right ..)).trans (Nat.sub_le ..)
  let a := s.put 14 ids.length
  have vw : Val (cap σ) s (reg 8) (2^l) := .var (by decide) width (by omega)
  have vn : Val (cap σ) s (reg 4) pts.length := .var (by decide) env.layout.1 (by omega)
  have vb : Val (cap σ) s (reg 13) b := .var (by decide) env.block (by omega)
  have init : BEval (cap σ) (.set 14 (.bin .min (reg 8) (reg 4-reg 13*reg 8))) s 1 a := by
    change BEval _ _ _ _ (s.put 14 ids.length);rw [il];exact (vw.bin .min (vn.bin .sub (vb.bin .mul vw))).assign _
  have fa : Changes NodeReg s a := (Changes.refl _).put (by decide)
  obtain ⟨cut,hcut⟩ := cut_exists ids (Y pts) (ordered_y pts l b) c
  have len : Val (cap σ) (a.put 28 0) (reg 14) ids.length := .var (by decide) (by simp [a,NatState.put]) (by omega)
  obtain ⟨n,t,he,hn,ft,found⟩ := lower_bound_run (key:=fun j => table 1 0 0 (cf 3 j)) (threshold:=reg 53) a
    (by omega) (by omega) hcut.bound len (fun u fr j hj idx => by
      have fu := fa.trans (fr.mono (fun _ x => bin_node x))
      have lay := emitted_layout fu.emits (fun _ x => node_query x) env.layout
      have row := lay.node env.valid env.inside
      have vl : Val (cap σ) u (reg 12) l := .var (by decide) ((fu.keep _ (by decide)).trans env.level) (by omega)
      have blk : Val (cap σ) u (reg 13) b := .var (by decide) ((fu.keep _ (by decide)).trans env.block) (by omega)
      have vj : Val (cap σ) u (reg 30) j := .var (by decide) idx (by omega)
      have xi := catalog_mem_lt (List.getElem_mem (l:=ids) hj)
      have slot := fieldVal (by omega) (by omega : 3<cap σ) vl blk vj (row.slots j _ (List.getElem?_eq_getElem hj)).1 (by exact xi.trans (size.trans_lt (cap_gt_sigma σ)))
      have ky := globalVal (by omega) (by omega : 1<cap σ) slot (lay.2.1 _ xi).2 ((point_key_bound env.words xi).2.trans_lt (cap_gt_sigma σ))
      have vc : Val (cap σ) u (reg 53) c := .var (by decide) ((fu.keep _ (by decide)).trans low) cs
      exact ⟨ky.small,vc.small,ky.eval ▸ vc.eval ▸ hcut.spec j hj⟩)
  let u := t.put 26 cut
  have fu : Changes NodeReg s u := (fa.trans (ft.mono (fun _ x => bin_node x))).put (by decide)
  have lay := emitted_layout fu.emits (fun _ h => node_query h) env.layout
  have e : SeekInput (cap σ) l b ids S u := ⟨(fu.keep _ (by decide)).trans env.level,(fu.keep _ (by decide)).trans env.block,
    (natPut_other t 26 14 cut (by decide : 14≠26)).trans ((ft.keep _ (by decide)).trans (natPut_here ..)),fit,room,(lay.node env.valid env.inside).bits⟩
  have clt := hcut.bound.trans_lt (siz.trans_lt (size.trans_lt (cap_gt_sigma σ)))
  have vc : Val (cap σ) t (reg 28) cut := .var (by decide) found clt
  obtain ⟨q,near⟩ := nearest_exists ids S true cut
  obtain ⟨j,v,hj,bj,fv,res⟩ := seek_slot_run e near (natPut_here ..) clt (Or.inr rfl)
  have f := fu.trans (fv.mono fun _ h => seek_node h)
  have lenv := (fv.keep 14 (by decide)).trans e.length
  have vl : Val (cap σ) v (reg 14) ids.length := .var (by decide) lenv (by omega)
  have vq : Val (cap σ) v (reg 27) q := .var (by decide) res (near.bound.trans_lt (siz.trans_lt (size.trans_lt (cap_gt_sigma σ))))
  have log := clog_for_search siz
  have level : l+1≤H pts.length := by have := env.valid;unfold H;omega
  have hp : 0<H pts.length := by unfold H;omega
  by_cases lt : q < ids.length
  · let x := ids[q]
    let w := v.put 45 (x+1)
    have vlv : Val (cap σ) v (reg 12) l := .var (by decide) ((f.keep _ (by decide)).trans env.level) (by omega)
    have vbv : Val (cap σ) v (reg 13) b := .var (by decide) ((f.keep _ (by decide)).trans env.block) (by omega)
    have layv := emitted_layout f.emits (fun _ h => node_query h) env.layout
    have opt : ids[q]?=some x := List.getElem?_eq_getElem lt
    have xi := catalog_mem_lt (List.mem_of_getElem? opt)
    have idv := fieldVal (by omega) (by omega : 3<cap σ) vlv vbv vq ((layv.node env.valid env.inside).slots q x opt).1 (by omega)
    have fw : Changes NodeReg s w := f.put (by decide)
    have ew : WalkEnv σ pts S l b d w := ⟨env.words,emitted_layout fw.emits (fun _ h => node_query h) env.layout,
      (fw.keep _ (by decide)).trans env.level,(fw.keep _ (by decide)).trans env.block,(fw.keep _ (by decide)).trans env.upper,
      env.valid,env.inside,env.room,env.bound⟩
    obtain ⟨k,z,out,hk,fz,counts,sizOut,cost⟩ := sample_slot_run ew near (by rw [encoded_some opt];exact natPut_here ..)
    have fz' := fz.mono (V:=NodeReg) (fun i h => by rcases h with rfl|rfl <;> decide)
    exact ⟨_,z,out,.seq init (.seq he (.seq (vc.assign _) (.seq hj (.seq (vq.yes vl lt (.seq ((idv.bin .add (Val.lit (by omega : 1<cap σ))).assign _) (.seq hk (.skip _)))) (.skip _))))),
      fw.emits.trans fz',samples_iff counts (fun i => by rw [←counts_one_node hcut i]; simp [hitCount]; split <;> simp_all),sizOut,by omega⟩
  · have eq := le_antisymm near.bound (Nat.le_of_not_gt lt)
    exact ⟨_,v,[],.seq init (.seq he (.seq (vc.assign _) (.seq hj (.seq (vq.no vl (Nat.le_of_not_gt lt) (.skip _)) (.skip _))))),
      f.emits,samples_empty (fun i => by rw [←counts_one_node hcut i,hit_no (suffix_empty near eq i)]; omega),by decide,by omega⟩


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RectangleWitness
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)


abbrev PeelReg (r : ℕ) := r=13 ∨ NodeReg r
theorem peel_query {r} (h : PeelReg r) : QueryReg r := by rcases h with rfl|h;decide;exact node_query h

structure CoverEnv (pts : Points) (S : Set ℕ) (σ c d l lo hi : ℕ) (s : NatState) : Prop where
  words : BoundedWords (pointWords pts) σ
  layout : Layout s.mem pts S
  level : s.mem 12=l
  width : s.mem 8=2^l
  low : s.mem 53=c
  high : s.mem 54=d
  left : s.mem 55=lo
  right : s.mem 56=hi
  cs : c<cap σ
  ds : d<cap σ
  ls : lo≤pts.length+1
  rs : hi*2^l≤pts.length
  ws : 2^l≤2*(pts.length+1)

theorem CoverEnv.frame {pts S σ c d l lo hi s t out} (h : CoverEnv pts S σ c d l lo hi s)
    (fr : Emitted PeelReg s t out) : CoverEnv pts S σ c d l lo hi t := by
  exact ⟨h.words,emitted_layout fr (fun _ x => peel_query x) h.layout,(fr.keep _ (by decide)).trans h.level,
    (fr.keep _ (by decide)).trans h.width,(fr.keep _ (by decide)).trans h.low,(fr.keep _ (by decide)).trans h.high,
    (fr.keep _ (by decide)).trans h.left,(fr.keep _ (by decide)).trans h.right,h.cs,h.ds,h.ls,h.rs,h.ws⟩

theorem hits_nil (pts S c d i) : catalogHits pts S [] c d i=0 := by classical simp [catalogHits]
theorem hits_append (pts S c d i u v) : catalogHits pts S (u++v) c d i = catalogHits pts S u c d i + catalogHits pts S v c d i := by
  classical
  unfold catalogHits;split <;> simp

def peeled (l val b : ℕ) : List (ℕ×ℕ) := if val%2=1 then [(l,b)] else []

private theorem peel_run {pts S σ c d l lo hi s r val b idx} (h : CoverEnv pts S σ c d l lo hi s)
    (hl : l≤height pts.length) (hb : b*2^l<pts.length) (v : Val (cap σ) s (reg r) val)
    (vid : Val (cap σ) s idx b) :
    ∃ n t out, BEval (cap σ) (RectangleWitness.peel r idx) s n t ∧ Emitted PeelReg s t out ∧
      Samples out (fun i => 0<catalogHits pts S (peeled l val b) c d i) ∧ out.length≤(peeled l val b).length ∧
      n≤2+(peeled l val b).length*(72*H pts.length) := by
  have capL := cap_room σ;have size := (words_point_le h.words).1
  have zero {t : NatState} : Val (cap σ) t 0 0 := Val.lit (by omega : 0<cap σ)
  have parity := v.bin .mod (Val.lit (by omega : 2<cap σ))
  by_cases odd : val%2=1
  · let u := s.put 13 b
    have fu : Changes PeelReg s u := (Changes.refl _).put (by decide)
    have hu := h.frame fu.emits
    have bl := (Nat.le_mul_of_pos_right b (Nat.two_pow_pos l)).trans_lt hb
    have ll := Nat.lt_two_pow_self (n:=l);have ws := h.ws
    have env : WalkEnv σ pts S l b d u := ⟨h.words,hu.layout,hu.level,natPut_here ..,hu.high,hl,hb,by omega,h.ds⟩
    obtain ⟨n,t,out,he,fr,cnt,len,cost⟩ := sample_node_run env hu.low h.cs hu.width
    refine ⟨_,t,out,zero.yes parity (by change 0<val%2;omega) (.seq (vid.assign _) (.seq he (.skip _))),
      fu.emits.trans (fr.mono (fun _ x => Or.inr x)),?_,?_,?_⟩
    · simpa [peeled,odd] using cnt
    · simpa [peeled,odd] using len
    · simp [peeled,odd];omega
  · refine ⟨1,s,[],zero.no parity (by change val%2≤0;omega) (.skip _),(Changes.refl _).emits,?_,by simp,?_⟩
    · apply samples_empty;intro i;simp [peeled,odd,hits_nil]
    · simp [peeled,odd]

private theorem cover_stop {pts S σ c d l lo hi s fuel} (h : CoverEnv pts S σ c d l lo hi s)
    (done_ : hi≤lo) : ∃ n t out, BEval (cap σ) RectangleWitness.visit s n t ∧ Emitted QueryReg s t out ∧
    Samples out (fun i => 0<catalogHits pts S (cover fuel l lo hi) c d i) ∧ out.length≤(cover fuel l lo hi).length ∧
    n≤1+10*fuel+(cover fuel l lo hi).length*(72*H pts.length) := by
  have base := cap_room σ;have size := (words_point_le h.words).1;have ls := h.ls
  have hiBound := (Nat.le_mul_of_pos_right hi (Nat.two_pow_pos l)).trans h.rs
  have vl : Val (cap σ) s (reg 55) lo := .var (by decide) h.left (by omega)
  have vr : Val (cap σ) s (reg 56) hi := .var (by decide) h.right (by omega)
  have nil_ : cover fuel l lo hi=[] := by cases fuel <;> simp [cover,Nat.not_lt_of_ge done_]
  exact ⟨1,s,[],.stop ⟨vl.small,vr.small⟩ (vl.eval ▸ vr.eval ▸ done_),(Changes.refl _).emits,
    samples_empty (fun i => by simp [nil_,hits_nil]),by simp,by simp [nil_]⟩

theorem cover_run {pts S σ c d l lo hi s} (fuel : ℕ) (h : CoverEnv pts S σ c d l lo hi s)
    (levels : l+fuel=H pts.length) (limit : hi<2^fuel) :
    ∃ n t out, BEval (cap σ) RectangleWitness.visit s n t ∧ Emitted QueryReg s t out ∧
      Samples out (fun i => 0<catalogHits pts S (cover fuel l lo hi) c d i) ∧ out.length≤(cover fuel l lo hi).length ∧
      n≤1+10*fuel+(cover fuel l lo hi).length*(72*H pts.length) := by
  cases fuel with
  | zero =>
    simp only [pow_zero] at limit;exact cover_stop h (by omega)
  | succ fuel =>
    by_cases work : lo<hi
    · have hl : l≤height pts.length := by unfold H at levels;omega
      have base := cap_room σ;have size := (words_point_le h.words).1
      have ls := h.ls;have rs := h.rs;have ws := h.ws;have ll := Nat.lt_two_pow_self (n:=l)
      have hiBound := (Nat.le_mul_of_pos_right hi (Nat.two_pow_pos l)).trans rs
      have leftValid := (Nat.mul_lt_mul_of_pos_right work (Nat.two_pow_pos l)).trans_le rs
      have rightValid := (Nat.mul_lt_mul_of_pos_right (show hi-1<hi by omega) (Nat.two_pow_pos l)).trans_le rs
      have vl : Val (cap σ) s (reg 55) lo := .var (by decide) h.left (by omega)
      have vr : Val (cap σ) s (reg 56) hi := .var (by decide) h.right (by omega)
      obtain ⟨n,u,o,he,fu,cu,lu,bn⟩ := peel_run h hl leftValid vl vl
      have hu := h.frame fu
      have vu : Val (cap σ) u (reg 56) hi := .var (by decide) hu.right (by omega)
      have one {t : NatState} : Val (cap σ) t 1 1 := Val.lit (by omega : 1<cap σ)
      have two {t : NatState} : Val (cap σ) t 2 2 := Val.lit (by omega : 2<cap σ)
      obtain ⟨k,v,o',hk,fv,cv,lv,bk⟩ := peel_run hu hl rightValid vu (vu.bin .sub one)
      have hv := hu.frame fv
      let a := v.put 55 ((lo+1)/2)
      let b := a.put 56 (hi/2)
      let z := b.put 12 (l+1)
      let w := z.put 8 (2^(l+1))
      have v55 : Val (cap σ) v (reg 55) lo := .var (by decide) hv.left (by omega)
      have v56 : Val (cap σ) a (reg 56) hi := .var (by decide) (by simpa [a,NatState.put] using hv.right) (by omega)
      have v12 : Val (cap σ) b (reg 12) l := .var (by decide) (by simpa [b,a,NatState.put] using hv.level) (by omega)
      have v8 : Val (cap σ) z (reg 8) (2^l) := .var (by decide) (by simpa [z,b,a,NatState.put] using hv.width) (by omega)
      have wr8 : BEval (cap σ) (.set 8 (2*reg 8)) z 1 w := by
        have hh := (two.bin .mul v8).assign 8
        change BEval (cap σ) (.set 8 (2*reg 8)) z 1 (z.put 8 (2*2^l)) at hh
        simpa [w,pow_succ,Nat.mul_comm] using hh
      have fw : Changes QueryReg v w := ((((Changes.refl _).put (by decide)).put (by decide)).put (by decide)).put (by decide)
      have nextRS : (hi/2)*2^(l+1)≤pts.length := by
        rw [pow_succ,Nat.mul_comm (2^l) 2,← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self hi 2)).trans rs
      have nextWS := (Nat.le_mul_of_pos_left (2^l) (show 0<hi by omega)).trans rs
      have next : CoverEnv pts S σ c d (l+1) ((lo+1)/2) (hi/2) w := ⟨h.words,emitted_layout fw.emits (fun _ x=>x) hv.layout,
        by simp [w,z,NatState.put],natPut_here ..,by simpa [w,z,b,a,NatState.put] using hv.low,
        by simpa [w,z,b,a,NatState.put] using hv.high,by simp [w,z,b,a,NatState.put],by simp [w,z,b,NatState.put],
        h.cs,h.ds,by omega,nextRS,by rw [pow_succ];omega⟩
      obtain ⟨j,t,o'',hj,ft,ct,lt_,bj⟩ := cover_run fuel next (by omega) (by rw [pow_succ] at limit;omega)
      have nodes : cover (fuel+1) l lo hi = peeled l lo lo ++ peeled l hi (hi-1) ++ cover fuel (l+1) ((lo+1)/2) (hi/2) := by
        simp [cover,work,peeled]
      have guard : (reg 55).eval s.mem<(reg 56).eval s.mem := vl.eval ▸ vr.eval ▸ work
      refine ⟨_,t,(o++o')++o'',.more ⟨vl.small,vr.small⟩ guard (.seq he (.seq hk (.seq (((v55.bin .add one).bin .div two).assign 55)
        (.seq ((v56.bin .div two).assign 56) (.seq ((v12.bin .add one).assign 12) (.seq wr8 (.skip _))))))) hj,?_,?_,?_,?_⟩
      · have fe := ((fu.trans fv).mono fun _ x=>peel_query x).trans fw.emits
        simpa only [List.append_nil] using fe.trans ft
      · apply samples_iff (samples_join (samples_join cu cv) ct)
        intro i;rw [nodes];simp only [hits_append];omega
      · rw [nodes];simp only [List.length_append];omega
      · rw [nodes];simp only [List.length_append,Nat.add_mul];omega
    · exact cover_stop h (by omega)
termination_by fuel


end DynApproxIdx.Main.RangeTree.RAM
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RectangleWitness
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)


abbrev lookupX (j : Expr) := table 0 0 0 (table 3 0 j 0)
theorem primary_search_run {pts S σ s e v q} (hw : BoundedWords (pointWords pts) σ) (lay : Layout s.mem pts S)
    (cut : Cut (xOrder pts) (X pts) v q) (threshold : ∀ t, Changes BinReg s t → Val (cap σ) t e v) :
    BRun (cap σ) (lowerBound (reg 4) e lookupX) s (3+4*H pts.length) (fun t => Changes BinReg s t ∧ t.mem 28=q) := by
  have base := cap_room σ;have size := (words_point_le hw).1
  have qb : q≤pts.length := by simpa using cut.bound
  have len : Val (cap σ) (s.put 28 0) (reg 4) pts.length := .var (by decide)
    ((natPut_other _ _ _ _ (by decide : 4≠28)).trans lay.1) (by omega)
  obtain ⟨n,t,he,bn,ft,res⟩ := lower_bound_run (N:=pts.length) (key:=lookupX) s (by omega) (by omega) qb len
    (fun u fr j hj where_ => by
      have rep := emitted_layout fr.emits (fun _ x => node_query (bin_node x)) lay
      have row := rep.node (k:=0) (b:=j) (Nat.zero_le _) (by simpa using hj)
      have bound : j<(xOrder pts).length := by simpa using hj
      let x := (xOrder pts)[j]
      have xi : x<pts.length := xOrder_ids.mp (List.getElem_mem bound)
      have opt : (catalog pts 0 j)[0]?=some x := by rw [catalog_singleton hj];rfl
      have vj : Val (cap σ) u (reg 30) j := .var (by decide) where_ (by omega)
      have zero : Val (cap σ) u 0 0 := Val.lit (by omega : 0<cap σ)
      have idv := (Val.addr (by omega) (Val.lit (by omega : 3<cap σ)) zero vj zero).load (addr_external ..)
        (row.slots 0 x opt).1 (by omega)
      have key := globalVal (by omega) (by omega : 0<cap σ) idv (rep.2.1 x xi).1 ((point_key_bound hw xi).1.trans_lt (cap_gt_sigma σ))
      have vv := threshold u fr
      refine ⟨key.small,vv.small,?_⟩
      have kval : (lookupX (reg 30)).eval u.mem=X pts (xOrder pts)[j] := key.eval
      rw [kval,vv.eval];exact cut.spec j bound)
  have lg := clog_for_search (n:=pts.length) (N:=pts.length) le_rfl
  exact ⟨n,t,he,by omega,ft,res⟩


end DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RectangleWitness
set_option maxHeartbeats 1500000
private theorem tableHigh {e:Expr} (h:tableAddress e=true) (m:ℕ→ℕ):128≤e.eval m:=by
  cases e with
  | bin op a b =>
    cases op <;> try contradiction
    cases a <;> try contradiction
    rename_i n
    change decide (128≤n)=true at h
    change 128≤n+b.eval m
    have :=of_decide_eq_true h;omega
  | _ => contradiction
private theorem separateEval {R:ℕ} (e:Expr) (m v:ℕ→ℕ) (keep:∀i,i≠57 → v i=m i)
    (ok:separate e=true) (sm:e.small R m) : e.eval v=e.eval m ∧ e.small R v:=by
  induction e with
  | lit n=>exact ⟨rfl,sm⟩
  | reg r=>
    have h:r≠57:=by simpa [separate] using ok
    exact ⟨keep _ h,sm.1,(keep _ h) ▸ sm.2⟩
  | bin op a b ia ib=>
    obtain ⟨aok,bok⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨ea,sa⟩:=ia aok sm.1
    obtain ⟨eb,sb⟩:=ib bok sm.2
    exact ⟨congrArg₂ op.nat ea eb,sa,sb⟩
  | load a ia=>
    obtain ⟨heap,sep⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨ea,sa⟩:=ia sep sm.1
    have high:=tableHigh heap m
    have eq:=keep (a.eval m) (by omega)
    simp only [Expr.eval,Expr.small,ea,eq];exact ⟨trivial,sa,sm.2⟩
private theorem shadowExpr (base:List ℕ) {s:NatState} {R:ℕ} {e:Expr} (ok:separate e=true) (le:e.small R s.mem):
    e.eval (shadow base s).mem=e.eval s.mem ∧ e.small R (shadow base s).mem :=
  separateEval e _ _ (fun i hi=>by simp [shadow,NatState.put,Function.update_of_ne hi]) ok le
private theorem shadowPut (base:List ℕ) (s:NatState) (r v:ℕ) (ne:r≠57) :
    shadow base (s.put r v)=(shadow base s).put r v:=by
  simp [shadow,NatState.put,Function.update_comm ne]
theorem captureRun {R:ℕ} (one:1<R) (base:List ℕ) {c:Cmd} {s t:NatState} {n:ℕ}
    (path:BEval R c s n t) (safe:allowed c=true) (hlen:base.length ≤ s.output.length) :
    BEval R (capture c) (shadow base s) n (shadow base t) ∧ base.length ≤ t.output.length :=by
  induction path with
  | skip s=>exact ⟨.skip _,hlen⟩
  | @set r e s sm=>
    obtain ⟨ne,ok⟩:=Bool.and_eq_true_iff.mp safe
    have neq:r≠57:=by simpa using ne
    obtain ⟨eq,h⟩:=shadowExpr base ok sm
    rw [shadowPut base s r _ neq,←eq]
    exact ⟨.set h,hlen⟩
  | store => contradiction
  | @read r s x xs input bound=>
    have ne:r≠57:=by simpa [allowed] using safe
    have eq:shadow base {(s.put r x) with input:=xs}={((shadow base s).put r x) with input:=xs}:=by
      simp [shadow,NatState.put,Function.update_comm ne]
    rw [eq];exact ⟨.read input bound,hlen⟩
  | @write e s sm=>
    obtain ⟨eq,h⟩:=shadowExpr base safe sm
    have run:BEval R (.set 57 (e+1)) (shadow base s) 1 ((shadow base s).put 57 (e.eval s.mem+1)):=by
      rw [←eq];exact .set ⟨h,one⟩
    have word:lastWord ((s.output++[e.eval s.mem]).drop base.length)=e.eval s.mem+1:=by
      simp [lastWord,List.drop_append_of_le_length hlen]
    refine ⟨?_,by change base.length≤(s.output++[_]).length;simp;omega⟩
    simpa [capture,shadow,NatState.put,word] using run
  | seq left right il ir=>
    obtain ⟨sl,sr⟩:=Bool.and_eq_true_iff.mp safe
    obtain ⟨l,len⟩:=il sl hlen
    obtain ⟨r,lt_⟩:=ir sr len
    exact ⟨.seq l r,lt_⟩
  | yes ok test next ih=>
    simp only [allowed,Bool.and_eq_true] at safe
    obtain ⟨a,sa⟩:=shadowExpr base safe.1.1.1 ok.1
    obtain ⟨b,sb⟩:=shadowExpr base safe.1.1.2 ok.2
    obtain ⟨tr,h⟩:=ih safe.1.2 hlen
    exact ⟨.yes ⟨sa,sb⟩ (a ▸ b ▸ test) tr,h⟩
  | no ok test next ih=>
    simp only [allowed,Bool.and_eq_true] at safe
    obtain ⟨a,sa⟩:=shadowExpr base safe.1.1.1 ok.1
    obtain ⟨b,sb⟩:=shadowExpr base safe.1.1.2 ok.2
    obtain ⟨tr,h⟩:=ih safe.2 hlen
    exact ⟨.no ⟨sa,sb⟩ (a ▸ b ▸ test) tr,h⟩
  | stop ok test=>
    simp only [allowed,Bool.and_eq_true] at safe
    obtain ⟨a,sa⟩:=shadowExpr base safe.1.1 ok.1
    obtain ⟨b,sb⟩:=shadowExpr base safe.1.2 ok.2
    exact ⟨.stop ⟨sa,sb⟩ (a ▸ b ▸ test),hlen⟩
  | more ok test body rest ib ir=>
    have parts:=safe
    simp only [allowed,Bool.and_eq_true] at parts
    obtain ⟨a,sa⟩:=shadowExpr base parts.1.1 ok.1
    obtain ⟨b,sb⟩:=shadowExpr base parts.1.2 ok.2
    obtain ⟨first,h⟩:=ib parts.2 hlen
    obtain ⟨last,h'⟩:=ir safe h
    exact ⟨.more ⟨sa,sb⟩ (a ▸ b ▸ test) first last,h'⟩
namespace DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RectangleWitness
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
theorem register_samples (pts : Points) (S : Set ℕ) (a b c d σ : ℕ) (s : NatState)
    (hw : BoundedWords (pointWords pts) σ) (query : BoundedWords (RROp.report a b c d).words σ)
    (ra:s.mem 51=a) (rb:s.mem 52=b) (rc:s.mem 53=c) (rd:s.mem 54=d) (layout : Layout s.mem pts S) :
    ∃ n result out, BEval (cap σ) fromRegisters s n result ∧
      result.input=s.input ∧ Layout result.mem pts S ∧ result.output=s.output++out ∧
      Samples out (fun i => i ∈ inRect pts S a b c d) ∧ out.length ≤ 2*H pts.length ∧ n ≤ 200*(H pts.length)^2 ∧ (∀i,128 ≤ i → result.mem i=s.mem i) := by
  classical
  have size := (words_point_le hw).1;have base := cap_room σ
  have aa := query a (by simp [RROp.words]);have bb := query b (by simp [RROp.words])
  have cc := query c (by simp [RROp.words]);have dd := query d (by simp [RROp.words])
  have ly:=layout
  obtain ⟨lo,lower⟩ := cut_exists (xOrder pts) (X pts) (ordered_x pts) a
  obtain ⟨hi,upper⟩ := cut_exists (xOrder pts) (X pts) (ordered_x pts) (b+1)
  have hb : hi ≤ pts.length := by simpa using upper.bound
  have lb : lo ≤ pts.length := by simpa using lower.bound
  obtain ⟨n,t,he,bn,ft,found⟩ := primary_search_run (e:=reg 51) hw ly lower (fun u fr =>
    .var (by decide) ((fr.keep _ (by decide)).trans ra) (by omega))
  let u := t.put 55 lo
  have v28 : Val (cap σ) t (reg 28) lo := .var (by decide) found (by omega)
  have lu : Layout u.mem pts S := layout_put (emitted_layout ft.emits (fun _ x => node_query (bin_node x)) ly) (by decide) (by decide)
  have bu : u.mem 52=b := (natPut_other t 55 52 lo (by decide)).trans ((ft.keep _ (by decide)).trans rb)
  obtain ⟨k,v,hk,bk,fv,found'⟩ := primary_search_run (e:=reg 52+1) hw lu upper (fun w fr =>
    (Val.var (by decide) ((fr.keep _ (by decide)).trans bu) (by omega)).bin .add (Val.lit (by omega : 1<cap σ)))
  let z := v.put 56 hi
  let z' := z.put 12 0
  let w := z'.put 8 1
  have hi28 : Val (cap σ) v (reg 28) hi := .var (by decide) found' (by omega)
  have zero {t : NatState} : Val (cap σ) t 0 0 := Val.lit (by omega : 0<cap σ)
  have one {t : NatState} : Val (cap σ) t 1 1 := Val.lit (by omega : 1<cap σ)
  have lw := emitted_layout fv.emits (fun _ x => node_query (bin_node x)) lu
  have env : CoverEnv pts S σ c d 0 lo hi w := ⟨hw,layout_put (layout_put (layout_put lw (by decide) (by decide)) (by decide)
    (by decide)) (by decide) (by decide),by simp [w,z',NatState.put],by simp [w,NatState.put],
    by simp only [w,z',z,NatState.put,Function.update_of_ne (by decide : 53≠8),Function.update_of_ne (by decide : 53≠12),Function.update_of_ne (by decide : 53≠56)]
       rw [fv.keep _ (by decide)];exact (natPut_other t 55 53 lo (by decide)).trans ((ft.keep _ (by decide)).trans rc),
    by simp [w,z',z,NatState.put];rw [fv.keep _ (by decide)];exact (natPut_other t 55 54 lo (by decide)).trans ((ft.keep _ (by decide)).trans rd),
    by simp [w,z',z,NatState.put];rw [fv.keep _ (by decide)];exact natPut_here ..,by simp [w,z',z,NatState.put],by omega,by omega,by omega,by simpa using hb,by simp;omega⟩
  have rhs := height_room pts.length
  have lim : hi<2^(H pts.length) := by unfold H;rw [pow_succ];have := Nat.two_pow_pos (height pts.length);omega
  obtain ⟨j,result,out,hj,fr,counts,len,cost⟩ := cover_run (H pts.length) env (by simp) lim
  have iend : result.input=s.input := fr.input.trans (fv.input.trans ft.input)
  have outEq : result.output=s.output++out := by rw [fr.output];change v.output++out=_;rw [fv.output];change t.output++out=_;rw [ft.output]
  have drop_ : result.output.drop s.output.length=out := by simp [outEq]
  have hx : ∀ i < pts.length, (lo ≤ (xOrder pts).idxOf i ∧ (xOrder pts).idxOf i<hi) ↔ a ≤ (point pts i).1 ∧ (point pts i).1 ≤ b := by
    intro i valid
    have mem := xOrder_ids.mpr valid
    obtain ⟨r,val⟩ := List.getElem?_eq_some_iff.mp (List.getElem?_idxOf mem)
    have l := lower.spec _ r;have h := upper.spec _ r
    rw [val] at l h;change (_ ∧ _) ↔ a ≤ X pts i ∧ X pts i ≤ b
    omega
  obtain ⟨hlen,hcov⟩ := canonical_rank_cover _ 0 lo hi lim
  refine ⟨_,result,out,.seq he (.seq (v28.assign _) (.seq hk (.seq (hi28.assign _) (.seq (zero.assign _)
    (.seq (one.assign _) (.seq hj (.skip _))))))),iend,emitted_layout fr (fun _ x=>x) env.layout,outEq,?_,?_,?_,?_⟩

  · apply samples_iff counts
    intro i
    unfold catalogHits
    by_cases h : i<pts.length
    · have hrect : i ∈ inRect pts S a b c d ↔
          i ∈ S ∧ a  ≤  (point pts i).1 ∧ (point pts i).1  ≤  b ∧
            c  ≤  (point pts i).2.1 ∧ (point pts i).2.1  ≤  d := by
        simp only [inRect, Set.mem_ofPred_eq, List.getElem?_eq_getElem h, Option.some.injEq,
          exists_eq_left', point, Option.getD_some]
      rw [hrect];simp only [h,true_and,hcov,pow_zero,Nat.div_one,hx i h]
      split_ifs <;> simp_all
    · simp [inRect,h,List.getElem?_eq_none (by omega : pts.length  ≤  i)]
  · exact len.trans hlen
  · have positive : 0<H pts.length := by unfold H;omega
    have mulLe := Nat.mul_le_mul_right (72*H pts.length) hlen
    nlinarith [Nat.zero_le (H pts.length-1)]

  · intro j big
    have ej:=fr.keep j (queryHeap big)
    have bz:¬BinReg j:=by unfold BinReg;omega
    have neq (r:ℕ) (h:r ≤ 56):j≠r:=by omega
    simpa [w,z',z,u,NatState.put,Function.update_of_ne (neq _ (by decide : 8 ≤ 56)),
      Function.update_of_ne (neq _ (by decide : 12 ≤ 56)),Function.update_of_ne (neq _ (by decide : 56 ≤ 56)),Function.update_of_ne (neq _ (by decide : 55 ≤ 56)),
      fv.keep j bz,ft.keep j bz] using ej
end DynApproxIdx.Main.RangeTree.RAM
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RectangleWitness
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem solution (pts:Points) (S:Set ℕ) (a b c d σ:ℕ) (s:NatState)
    (hw:BoundedWords (pointWords pts) σ) (bounds:BoundedWords (RROp.report a b c d).words σ)
    (ra:s.mem 51=a) (rb:s.mem 52=b) (rc:s.mem 53=c) (rd:s.mem 54=d) (layout:Layout s.mem pts S) :
    ∃ (n:ℕ) (hit:Option ℕ) (v:NatState),BEval (cap σ) localQuery s n v ∧ n ≤ 1+200*(H pts.length)^2 ∧
      v.input=s.input ∧ v.output=s.output ∧ Layout v.mem pts S ∧ (∀i,128 ≤ i → v.mem i=s.mem i) ∧
      v.mem 57=(hit.map Nat.succ).getD 0 ∧ (∀i,hit=some i → i ∈ inRect pts S a b c d) ∧
      (hit=none ↔ inRect pts S a b c d=∅) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(localQuery.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (localQuery.emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ (localQuery.emit.size+2)*n ∧ (run P ω st j).pc=pc+localQuery.emit.size ∧
          Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
          ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by
  obtain ⟨n,t,out,steps,input,rep,output,hits,_,nt,heap⟩:=register_samples pts S a b c d σ s hw bounds ra rb rc rd layout
  let v:=shadow s.output t
  have capHigh:=cap_room σ
  have safe:allowed fromRegisters=true:=by decide
  obtain ⟨h,_⟩:=captureRun (by omega : 1<cap σ) s.output steps safe le_rfl
  have begin_:shadow s.output s=s.put 57 0:=by simp [shadow,lastWord,NatState.put]
  have silent:BEval (cap σ) localQuery s (1+n) v:=by
    rw [begin_] at h
    exact .seq (.set (by change 0<cap σ;omega)) h
  have rep':Layout v.mem pts S:=layout_put rep (by decide : 4<57) (by decide : 57<64)
  refine ⟨1+n,out.getLast?,v,silent,by omega,input,rfl,rep',?_,?_,?_,?_,?_⟩
  · intro j big
    simpa [v,shadow,NatState.put,Function.update_of_ne (by omega : j≠57)] using heap j big
  · simp [v,shadow,NatState.put,output,lastWord]
  · intro i h;exact hits.1 i (List.mem_of_getLast? h)
  · rw [List.getLast?_eq_none_iff,Set.eq_empty_iff_forall_notMem]
    constructor
    · intro empty i member;exact hits.2 ⟨i,member⟩ empty
    · intro empty;cases eq:out with
      | nil=>rfl
      | cons x xs=>exact (empty x (hits.1 x (by simp [eq]))).elim
  · intro w pc st P ω wide entry code start
    have room:localQuery.room:=by repeat' first | apply And.intro | exact True.intro | decide
    obtain ⟨j,time,pc',state,inside,frame⟩:=native_command_link localQuery room σ w wide s v _ silent P ω pc st entry code start
    exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,frame⟩
