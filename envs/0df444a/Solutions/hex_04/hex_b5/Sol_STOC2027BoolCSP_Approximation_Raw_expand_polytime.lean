-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.Raw.expand_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:51:02.69919+00:00
-- url     : https://prove2.me/submissions/b79fa52c-aa35-4f75-b616-d31b16055284

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw

namespace ExpandRaw

abbrev E := (List ℕ × List Bool) × ℚ
abbrev encE : E ↪ List Bool := encPair (encPair (encList encNat) encBits) Encoding.encRat
abbrev Y := RawInst × (E × ℕ)
abbrev encY : Y ↪ List Bool := encPair encRawInst (encPair encE encUnary)

@[fun_prop]
theorem dedup_t {γ α : Type} [DecidableEq α] {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} (h : ComputableTidilyInPolyTime list encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => (list x).dedup) encIn (encList encA) :=
  (ComputableInPolyTime.listDedup (.of_tidy h)).tidy

/-- Raw acceptance test: read the truth table at the index whose bit `i` is the value of the
variable at position `i` under the assignment number `v` of the distinct variables. -/
def accR (s : List ℕ) (tt : List Bool) (v : ℕ) : Bool :=
  tt.getD (ofBits (s.map fun x => v.testBit (s.dedup.idxOf x))) false

def clauseR (k : ℕ) (y : Y) (v f : ℕ) : E :=
  ((y.2.1.1.1.dedup ++ (List.range (k - y.2.1.1.1.dedup.length)).map
      (fun j => y.1.1 + (y.2.2 * 2 ^ k + v) * k + j),
    (List.range y.2.1.1.1.dedup.length).map (Nat.testBit v) ++
      (List.range (k - y.2.1.1.1.dedup.length)).map (Nat.testBit f)), y.2.1.2)

def consR (k : ℕ) (y : Y) : List E :=
  if decide (y.2.1.1.1.dedup.length ≤ k) then
    (List.range (2 ^ k)).flatMap fun v =>
      if decide (v < 2 ^ y.2.1.1.1.dedup.length) && accR y.2.1.1.1 y.2.1.1.2 v then
        (List.range (2 ^ k)).flatMap fun f =>
          if decide (f < 2 ^ (k - y.2.1.1.1.dedup.length)) then [clauseR k y v f] else []
      else []
  else []

def nR (k : ℕ) (x : RawInst) : ℕ := x.1 + x.2.length * 2 ^ k * k

def keep (k : ℕ) (x : RawInst) (e : E) : Bool :=
  decide (e.1.1.length = k) && decide (e.1.1.dedup.length = e.1.1.length) &&
    e.1.1.all (fun a => decide (a < nR k x))

def fixSigns (k : ℕ) (e : E) : E := ((e.1.1, (List.range k).map (fun j => e.1.2.getD j false)), e.2)

def expandR (k : ℕ) (x : RawInst) : RawInst :=
  (nR k x, (((x.2.zipIdx).flatMap (fun p => consR k (x, p))).filter (keep k x)).map (fixSigns k))

theorem s_pt : ComputableTidilyInPolyTime (fun y : Y => y.2.1.1.1) encY (encList encNat) := by
  unfold encY encE encRawInst; fun_prop

theorem accR_pt (v : ℕ) : ComputableTidilyInPolyTime (fun y : Y => accR y.2.1.1.1 y.2.1.1.2 v) encY encBool := by
  unfold accR
  have hidx : ComputableTidilyInPolyTime (fun p : Y × ℕ => p.1.2.1.1.1.dedup.idxOf p.2)
      (encPair encY encNat) encUnary :=
    (idxOf encNat).comp (g := fun p : Y × ℕ => (p.1.2.1.1.1.dedup, p.2))
      ((dedup_t (s_pt.comp (fst _ _))).prod (snd _ _))
  have htb : ComputableTidilyInPolyTime (fun p : Y × ℕ => v.testBit (p.1.2.1.1.1.dedup.idxOf p.2))
      (encPair encY encNat) encBool := binary_testBit (const v) hidx
  have hm := mapWithInput (f := fun (y : Y) (x : ℕ) => v.testBit (y.2.1.1.1.dedup.idxOf x)) s_pt htb
  have hb := bitsToNat.comp (listToBits.comp hm)
  have htt : ComputableTidilyInPolyTime (fun y : Y => y.2.1.1.2) encY encBits := by
    unfold encY encE encRawInst; fun_prop
  exact listGetD_binary (encA := encBool) (encL := encBits) false htt hb

theorem clauseR_pt (k v f : ℕ) : ComputableTidilyInPolyTime (fun y : Y => clauseR k y v f) encY encE := by
  unfold clauseR encY encE encRawInst
  fun_prop

theorem consR_pt (k : ℕ) : ComputableTidilyInPolyTime (consR k) encY (encList encE) := by
  unfold consR
  have h1 := accR_pt
  have h2 := clauseR_pt k
  have hr : ComputableTidilyInPolyTime (fun y : Y => y.2.1.1.1.dedup.length) encY encUnary := by
    unfold encY encE encRawInst; fun_prop
  fun_prop

theorem nR_pt (k : ℕ) : ComputableTidilyInPolyTime (nR k) encRawInst encUnary := by
  unfold nR encRawInst; fun_prop

theorem keep_pt (k : ℕ) : ComputableTidilyInPolyTime (fun p : RawInst × E => keep k p.1 p.2)
    (encPair encRawInst encE) encBool := by
  unfold keep
  have hv : ComputableTidilyInPolyTime (fun p : RawInst × E => p.2.1.1) (encPair encRawInst encE)
      (encList encNat) := (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hlen := (length_list encNat).comp hv
  have h1 : ComputableTidilyInPolyTime (fun p : RawInst × E => decide (p.2.1.1.length = k))
      (encPair encRawInst encE) encBool := decide_eq' (encB := encUnary) hlen (const k)
  have h2 : ComputableTidilyInPolyTime
      (fun p : RawInst × E => decide (p.2.1.1.dedup.length = p.2.1.1.length))
      (encPair encRawInst encE) encBool :=
    decide_eq' (encB := encUnary) ((length_list encNat).comp (dedup_t hv)) hlen
  have htest : ComputableTidilyInPolyTime (fun q : (RawInst × E) × ℕ => decide (q.2 < nR k q.1.1))
      (encPair (encPair encRawInst encE) encNat) encBool :=
    binary_lt' (snd _ _) (unary_to_binary.comp ((nR_pt k).comp ((fst _ _).comp (fst _ _))))
  have h3 := allWithInput (test := fun (p : RawInst × E) (a : ℕ) => decide (a < nR k p.1)) hv htest
  exact bool_and' (bool_and' h1 h2) h3

theorem fixSigns_pt (k : ℕ) : ComputableTidilyInPolyTime (fixSigns k) encE encE := by
  unfold fixSigns
  have htt : ComputableTidilyInPolyTime (fun e : E => e.1.2) encE encBits := (snd _ _).comp (fst _ _)
  have hm : ComputableTidilyInPolyTime (fun e : E => (List.range k).map (fun j => e.1.2.getD j false))
      encE (encList encBool) :=
    mapConst (List.range k) (f := fun (e : E) (j : ℕ) => e.1.2.getD j false)
      (fun j _ => bitsGetDWithInput htt (const j) false)
  exact (((fst _ _).comp (fst _ _)).prod (listToBits.comp hm)).prod (snd _ _)

theorem expandR_pt (k : ℕ) : ComputableTidilyInPolyTime (expandR k) encRawInst encRawInst := by
  unfold expandR
  have hz : ComputableTidilyInPolyTime (fun x : RawInst => x.2.zipIdx) encRawInst
      (encList (encPair encE encUnary)) := (zipIdx encE).comp (snd _ _)
  have hc := consR_pt k
  have hfm : ComputableTidilyInPolyTime (fun x : RawInst => (x.2.zipIdx).flatMap (fun p => consR k (x, p)))
      encRawInst (encList encE) := flatMapWithInput (f := fun x p => consR k (x, p)) hz hc
  have hfl := filterWithInput (test := keep k) hfm (keep_pt k)
  have hmp := mapWithInput (f := fun _ e => fixSigns k e) hfl ((fixSigns_pt k).comp (snd _ _))
  exact (nR_pt k).prod hmp


/-! ## Refinement -/

def eR (rc : RawClause) : E := ((rc.vars, rc.signs), rc.w)

def gC {n k : ℕ} (z : Conj n k × ℚ) : E :=
  ((List.ofFn fun j => (z.1.vars j).val, List.ofFn z.1.sign), z.2)

theorem nodup_iff_dedup_length {l : List ℕ} : l.Nodup ↔ l.dedup.length = l.length := by
  constructor
  · intro h; rw [List.dedup_eq_self.2 h]
  · intro h
    have := (List.dedup_sublist l).eq_of_length h
    rw [← List.dedup_eq_self, this]

theorem toConj_keep (k : ℕ) (x : RawInst) (rc : RawClause) :
    (rc.toConj (nR k x) k).map gC = if keep k x (eR rc) then some (fixSigns k (eR rc)) else none := by
  unfold RawClause.toConj keep
  by_cases h : rc.vars.length = k ∧ rc.vars.Nodup ∧ ∀ a ∈ rc.vars, a < nR k x
  · rw [dif_pos h]
    have hk : keep k x (eR rc) = true := by
      have := nodup_iff_dedup_length.1 h.2.1
      simp [keep, eR, h.1, this]
      exact h.2.2
    simp only [keep] at hk
    rw [if_pos hk]
    simp only [Option.map_some, gC, fixSigns, eR, Option.some.injEq, Prod.mk.injEq, and_true]
    constructor
    · apply List.ext_getElem (by simp [h.1])
      intro i h1 h2; simp
    · apply List.ext_getElem (by simp)
      intro i h1 h2; simp
  · rw [dif_neg h]
    have hk : ¬ (keep k x (eR rc) = true) := by
      simp only [keep, eR, Bool.and_eq_true, List.all_eq_true]
      rintro ⟨⟨h1, h2⟩, h3⟩
      exact h ⟨of_decide_eq_true h1, nodup_iff_dedup_length.2 (of_decide_eq_true h2),
        fun a ha => of_decide_eq_true (h3 a ha)⟩
    simp only [keep] at hk
    rw [if_neg hk]; rfl

theorem filter_map_eq (k : ℕ) (x : RawInst) (L : List RawClause) :
    ((L.map eR).filter (keep k x)).map (fixSigns k) = (L.filterMap (RawClause.toConj (nR k x) k)).map gC := by
  induction L with
  | nil => rfl
  | cons rc L ih =>
    have h := toConj_keep k x rc
    simp only [List.map_cons, List.filterMap_cons]
    by_cases hk : keep k x (eR rc) = true
    · rw [if_pos hk] at h
      rw [List.filter_cons_of_pos hk]
      cases hc : rc.toConj (nR k x) k with
      | none => rw [hc] at h; simp at h
      | some z =>
        rw [hc] at h
        simp only [Option.map_some, Option.some.injEq] at h
        simp [h, ih]
    · rw [if_neg hk] at h
      rw [List.filter_cons_of_neg hk]
      cases hc : rc.toConj (nR k x) k with
      | none => simpa using ih
      | some z => rw [hc] at h; simp at h

theorem rawAux_eq (n k t : ℕ) (cs : List (Constraint n)) :
    rawAux n k t cs = (cs.zipIdx t).flatMap (fun p => constraintRaw n k p.2 p.1) := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih => simp [rawAux, ih]

theorem idxOf_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) (a : α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases h : b = a
    · subst h; simp only [beq_self_eq_true, cond_true]
    · have : f b ≠ f a := fun e => h (hf e)
      have h1 : (f b == f a) = false := beq_eq_false_iff_ne.2 this
      have h2 : (b == a) = false := beq_eq_false_iff_ne.2 h
      rw [h1, h2]

theorem testBit_ofBits (w : List Bool) (i : ℕ) : (ofBits w).testBit i = w.getD i false := by
  induction w generalizing i with
  | nil => simp [ofBits]
  | cons b w ih =>
    have : ofBits (b :: w) = Nat.bit b (ofBits w) := rfl
    rw [this]
    cases i with
    | zero => simp
    | succ i => rw [Nat.testBit_bit_succ, ih]; simp

theorem ofBits_lt (w : List Bool) : ofBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [ofBits]
  | cons b w ih =>
    have : ofBits (b :: w) = Nat.bit b (ofBits w) := rfl
    rw [this, Nat.bit_val, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem flatMap_range_guard {α : Type} (N M : ℕ) (h : N ≤ M) (F : ℕ → List α) :
    (List.range M).flatMap (fun v => if decide (v < N) then F v else []) = (List.range N).flatMap F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.flatMap_append]
  have h1 : (List.range N).flatMap (fun v => if decide (v < N) then F v else []) =
      (List.range N).flatMap F := by
    apply List.flatMap_congr
    intro v hv
    rw [List.mem_range] at hv
    simp [hv]
  have h2 : ((List.range d).map (N + ·)).flatMap (fun v => if decide (v < N) then F v else []) = [] := by
    simp
  rw [h1, h2, List.append_nil]

def cR {n : ℕ} (c : Constraint n) : E :=
  ((List.ofFn fun j => (c.scope j).val, truthTableCode c.arity c.pred), c.weight)

theorem s_dedup {n : ℕ} (c : Constraint n) :
    (List.ofFn fun j => (c.scope j).val).dedup = c.distinctVars.map Fin.val := by
  unfold Constraint.distinctVars
  rw [← List.dedup_map_of_injective Fin.val_injective, List.map_ofFn]; rfl

theorem accR_eq {n : ℕ} (c : Constraint n) (v : ℕ) :
    accR (List.ofFn fun j => (c.scope j).val) (truthTableCode c.arity c.pred) v = c.accepts v := by
  unfold accR Constraint.accepts
  rw [s_dedup]
  have hmap : (List.ofFn fun j => (c.scope j).val).map
      (fun x => v.testBit ((c.distinctVars.map Fin.val).idxOf x)) =
      List.ofFn (fun j : Fin c.arity => v.testBit (c.distinctVars.idxOf (c.scope j))) := by
    rw [List.map_ofFn]; congr 1; funext j
    simp only [Function.comp_apply, idxOf_map_inj Fin.val_injective]
  rw [hmap]
  have hlt := ofBits_lt (List.ofFn (fun j : Fin c.arity => v.testBit (c.distinctVars.idxOf (c.scope j))))
  rw [List.length_ofFn] at hlt
  unfold truthTableCode
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_ofFn]
  congr 1; funext i
  rw [testBit_ofBits]; simp

theorem flatMap_single {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem consR_eq {n : ℕ} (k t : ℕ) (x : RawInst) (hx : x.1 = n) (c : Constraint n) :
    consR k (x, (cR c, t)) = (constraintRaw n k t c).map eR := by
  have hs := s_dedup c
  unfold consR constraintRaw
  simp only [cR, hs, List.length_map]
  by_cases hr : c.distinctVars.length ≤ k
  · rw [if_pos (by simpa using hr), if_pos hr]
    have hsplit : ∀ v, (if decide (v < 2 ^ c.distinctVars.length) &&
        accR (List.ofFn fun j => (c.scope j).val) (truthTableCode c.arity c.pred) v then
        (List.range (2 ^ k)).flatMap (fun f =>
          if decide (f < 2 ^ (k - c.distinctVars.length)) then
            [clauseR k (x, (((List.ofFn fun j => (c.scope j).val), truthTableCode c.arity c.pred),
              c.weight), t) v f] else [])
        else []) =
        (if decide (v < 2 ^ c.distinctVars.length) then
          (if c.accepts v then (List.range (2 ^ (k - c.distinctVars.length))).map (fun f =>
            clauseR k (x, (((List.ofFn fun j => (c.scope j).val), truthTableCode c.arity c.pred),
              c.weight), t) v f) else []) else []) := by
      intro v
      rw [accR_eq]
      by_cases hv : v < 2 ^ c.distinctVars.length
      · by_cases ha : c.accepts v
        · simp only [hv, ha, decide_true, Bool.and_self, if_true]
          rw [flatMap_range_guard _ _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))]
          exact flatMap_single _ _
        · simp [hv, ha]
      · simp [hv]
    rw [List.flatMap_congr (fun v _ => hsplit v),
      flatMap_range_guard _ _ (Nat.pow_le_pow_right (by norm_num) hr), List.map_flatMap]
    apply List.flatMap_congr
    intro v _
    split_ifs
    · rw [List.map_map]
      apply List.map_congr_left
      intro f _
      simp [clauseR, eR, fillerVar, hs, hx]
    · rfl
  · rw [if_neg (by simpa using hr), if_neg hr]; rfl

theorem expandR_eq (k : ℕ) (I : Instance) : expandR k (rawInst I) = rawConj (expandInst k I) := by
  have hn : nR k (rawInst I) = expandedN k I := by simp [nR, rawInst, expandedN]
  have hx : (rawInst I).2 = I.cons.map cR := rfl
  have hfm : ((rawInst I).2.zipIdx).flatMap (fun p => consR k (rawInst I, p)) =
      (rawAux I.n k 0 I.cons).map eR := by
    rw [hx, List.zipIdx_map, List.flatMap_map, rawAux_eq, List.map_flatMap]
    apply List.flatMap_congr
    intro p _
    exact consR_eq k p.2 (rawInst I) rfl p.1
  unfold expandR rawConj
  rw [hfm, filter_map_eq, hn]
  simp only [expandInst, expandList]
  congr 1
  rw [← List.ofFn_getElem_eq_map]
  rfl

end ExpandRaw

open Turing.MultiTapeTM STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw

/-- The conjunction expansion of Section 2 is computed in polynomial time on raw data. -/
theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ f : RawInst → RawInst, ComputableInPolyTime f encRawInst encRawInst ∧
      ∀ I : Instance, I.IsMaxkCSP k → f (rawInst I) = rawConj (expandInst k I) :=
  ⟨ExpandRaw.expandR k, ComputableInPolyTime.of_tidy (ExpandRaw.expandR_pt k),
    fun I _ => ExpandRaw.expandR_eq k I⟩
