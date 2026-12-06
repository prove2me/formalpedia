-- Prove2me | Definitions.hex_08.hex_a5.Def_SscHamOriginal
-- name    : SscHamOriginal
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:45:09.554506+00:00
-- url     : https://prove2.me/theorems/08a56376-63cf-582d-843e-979aaf2b2f0b
-- title:
--   Processing the original graph input
-- statement:
--   Read its adjacency matrix, stream sparse restrictions, collect their answers and define their transition charges.

import Definitions.hex_e1.hex_59.Def_SscTourSearch
import Definitions.hex_fd.hex_3d.Def_SscHamExternal
import Definitions.hex_67.hex_ed.Def_SscCoverExternal
import Mathlib.Data.Finset.Lattice.Fold

set_option maxHeartbeats 1200000

namespace Ssc.HamOriginal

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverQueryTask CoverTests HamCuts

def norm (raw : List Bool) := if MatrixTape.field raw=0 then HamExternal.ctx 1 (emptyMask 1) else HamExternal.external raw
def environment (ctx : List Bool) := TourPlan.env (HamMasks.nSize ctx) (HamMasks.ground ctx)
def cfg (ctx : List Bool) :=
  let v := HamMasks.nSize ctx
  let m := HamMasks.mSize ctx
  let cur := framed ctx (natWord (HamStream.ell v))
  framed cur (framed (framed cur (natWord (HamStream.limit v m))) (environment ctx))
def opening (s : State) :=
  let ctx := norm (s 0)
  threeWords (cfg ctx) (emptyMask (HamMasks.mSize ctx)) [false]
def closing (s : State) := threeWords (s 2) [] []
def restrictBits (m : ℕ) (a b : List Bool) := make m (fun i=>atBit a i && atBit b i)
def child (env mask : List Bool) := let v := TourPlan.nodes env
  TourPlan.env v (restrictBits (v*v) mask (TourPlan.data env))

variable {b : ℕ} {w msk : Store b→List Bool}
noncomputable def normCode (W : Routine w) : Routine (fun s=>norm (w s)) := by
  apply (whenTrue (eqTest (MatrixTape.first W) (constant 0)) (literal (HamExternal.ctx 1 (emptyMask 1))) (HamExternal.externalCode W)).convert
  intro s;by_cases eq : MatrixTape.field (w s)=0 <;> simp [norm,eq]
def envCode (C : Routine w) : Routine (fun s=>environment (w s)) := triple (HamMasks.nCode C) (arg (arg C 2) 2) (literal [])
noncomputable def cfgCode (C : Routine w) : Routine (fun s=>cfg (w s)) :=
  let n := HamMasks.nCode C
  let cur := framedWord C (HamStream.ellCode n)
  framedWord cur (framedWord (framedWord cur (HamStream.limitCode n (HamMasks.mCode C))) (envCode C))
noncomputable def openCode : Columns opening :=
  let ctx := normCode (argument (0:Fin 3))
  arguments (cfgCode ctx) (noneSelected (HamMasks.mCode ctx)) (literal [false])
def closeCode : Columns closing := arguments (argument 2) (literal []) (literal [])
noncomputable def childCode (X : Routine w) (S : Routine msk) : Routine (fun s=>child (w s) (msk s)) := by
  let n := size (arg X 0)
  let j := headIndex b
  let e := conj (get (lift S) j) (get (lift (arg X 1)) j)
  let mat := (tab e (times n n)).convert (g:=fun s=>restrictBits ((TourPlan.nodes (w s))*(TourPlan.nodes (w s))) (msk s) (TourPlan.data (w s))) (by
    intro s;simp only [restrictBits,TourPlan.nodes,TourPlan.data,Fin.cons_zero,Fin.tail_cons,lengthNat])
  exact triple n mat (literal [])

def restricted {n : ℕ} (E : Arcs n) (C : Finset (Fin (n*n))) := graphOf (HamExternal.src n) (HamExternal.dst n) (C∩HamExternal.labels E)
def parts {n : ℕ} (E : Arcs n) := HamStream.parts (HamExternal.src n) (HamExternal.dst n) (HamExternal.labels E) (HamStream.ell n) (HamStream.limit n (n*n))
def config {n : ℕ} (E : Arcs n) := cfg (HamMasks.context (HamExternal.src n) (HamExternal.dst n) (HamExternal.labels E))
def env {n : ℕ} (E : Arcs n) := TourPlan.env n (TourReach.word E)
def localAnswer {n : ℕ} (E : Arcs n) (C : Finset (Fin (n*n))) := TourSearch.result (env (restricted E C))
def result {n : ℕ} (E : Arcs n) := (parts E).any (localAnswer E)
def update {n : ℕ} (E : Arcs n) (a : List Bool) (C : Finset (Fin (n*n))) := [BinaryMagnitude.top a || localAnswer E C]

theorem labelsBack {n : ℕ} (C : Finset (Fin (n*n))) :
    HamExternal.labels (graphOf (HamExternal.src n) (HamExternal.dst n) C)=C := by
  ext t
  simp only [HamExternal.labels,graphOf,Finset.mem_map,Finset.mem_image]
  constructor
  · rintro ⟨e,⟨j,hj,rfl⟩,eq⟩
    have same : j=t := by simpa only [HamExternal.src,HamExternal.dst,Prod.mk.eta,Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using eq
    exact same ▸ hj
  · intro ht
    exact ⟨finProdFinEquiv.symm t,⟨t,ht,rfl⟩,finProdFinEquiv.apply_symm_apply _⟩

theorem restrictEq {n : ℕ} (E : Arcs n) (C : Finset (Fin (n*n))) :
    child (env E) (write C)=env (restricted E C) := by
  have eq : restrictBits (n*n) (write C) (TourReach.word E)=write (C∩HamExternal.labels E) := by
    apply same;intro j;apply Bool.eq_iff_iff.mpr
    simp only [TourReach.word,written,Finset.mem_inter,decide_eq_true_eq,Bool.and_eq_true]
  simp only [child,env,TourPlan.env,TourPlan.nodes,TourPlan.data,atZero,atOne,lengthNat,eq]
  rw [TourReach.word,restricted,labelsBack]

theorem cfgEq {n : ℕ} (E : Arcs n) : config E=HamStream.config (HamExternal.src n) (HamExternal.dst n) (HamExternal.labels E)
    (HamStream.ell n) (HamStream.limit n (n*n)) (env E) := by
  simp only [config,cfg,HamMasks.context,HamMasks.nSize,HamMasks.mSize,environment,HamMasks.ground,atZero,atOne,atTwo,lengthNat,
    HamStream.config,FamilyFold.layout,SparseFold.shared,CursorTask.config,ShrinkTask.cfg,env,TourPlan.env,TourReach.word]

theorem configFits {n : ℕ} (E : Arcs n) :
    (HamMasks.context (HamExternal.src n) (HamExternal.dst n) (HamExternal.labels E)).length≤(config E).length ∧ (env E).length≤(config E).length := by
  rw [cfgEq]
  simp only [HamStream.config,FamilyFold.layout,SparseFold.shared,ShrinkTask.cfg,CursorTask.config,DirectoryBudget.frameLength,lengthNat]
  omega

theorem normPos {n : ℕ} (E : Arcs (n+1)) : norm ((encodeDigraph E).flatMap symbolBits)=HamMasks.context (HamExternal.src _) (HamExternal.dst _) (HamExternal.labels E) := by
  rw [norm,show MatrixTape.field ((encodeDigraph E).flatMap symbolBits)=n+1 by simp [MatrixTape.headerArcs],if_neg (Nat.succ_ne_zero _),HamExternal.tape]

def emptyOne : Arcs 1 := ∅
theorem normEmpty (E : Arcs 0) : norm ((encodeDigraph E).flatMap symbolBits)=HamMasks.context (HamExternal.src 1) (HamExternal.dst 1) (HamExternal.labels emptyOne) := by
  rw [norm,show MatrixTape.field ((encodeDigraph E).flatMap symbolBits)=0 by simp [MatrixTape.headerArcs],if_pos rfl]
  simp only [HamExternal.ctx,HamExternal.matrices,emptyEq,emptyOne,HamExternal.labels,Finset.map_empty,HamMasks.context,Bool.false_eq_true,if_false,ite_true]
theorem begins {n : ℕ} (w : List Symbol) (E : Arcs n)
    (eq : norm (w.flatMap symbolBits)=HamMasks.context (HamExternal.src n) (HamExternal.dst n) (HamExternal.labels E)) :
    opening (threeWords (w.flatMap symbolBits) [] [])=threeWords (config E) (write (∅:Finset (Fin (n*n)))) [false] := by
  change threeWords (cfg (norm (w.flatMap symbolBits))) (emptyMask (HamMasks.mSize (norm (w.flatMap symbolBits)))) [false]=_
  rw [eq]
  have ms : HamMasks.mSize (HamMasks.context (HamExternal.src n) (HamExternal.dst n) (HamExternal.labels E))=n*n := by
    simp only [HamMasks.mSize,HamMasks.context,atOne,lengthNat]
  rw [ms,emptyEq];rfl

theorem dimensions {n : ℕ} (E : Arcs n) : (encodeDigraph E).length=n+1+n*n ∧ Symbol.blank∉encodeDigraph E := by
  have clean (b : Bool) : bit b≠Symbol.blank := by cases b <;> decide
  constructor
  · simp [encodeDigraph,unary,List.length_flatMap];omega
  · simp [encodeDigraph,unary,clean]

theorem fold {n : ℕ} (E : Arcs n) (xs : List (Finset (Fin (n*n)))) (a : Bool) :
    xs.foldl (update E) [a]=[a || xs.any (localAnswer E)] := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    change xs.foldl (update E) [a || localAnswer E x]=_
    rw [ih];simp [Bool.or_assoc]

noncomputable def fee (c : ℕ) (k : List Bool) := 2^⌈(c:ℝ)*cspExponent (TourNative.chosen k).s⌉₊
def contextKey {n : ℕ} (E : Arcs n) (C : Finset (Fin (n*n))) (j t : ℕ) :=
  let ctx := env (restricted E C)
  TourNative.changeGuess (TourPlan.child ctx (TourSearch.outerWord ctx j)) (TourSearch.quotaWord n t)
def high {n : ℕ} (E : Arcs n) := (parts E).toFinset.sup (fun C=>TourPlan.guessWidth (env (restricted E C)))
noncomputable def price {n : ℕ} (E : Arcs n) (c : ℕ) :=
  max 1 ((parts E).toFinset.sup (fun C=>(Finset.range (2^TourPlan.guessWidth (env (restricted E C)))).sup (fun j=>
    (Finset.range (2^TourSearch.quotaBits n)).sup (fun t=>fee c (contextKey E C j t)))))
noncomputable def totalCost {n : ℕ} (E : Arcs n) (c : ℕ) :=
  let g := (HamStream.d n (n*n))^(HamStream.ell n)
  g^2*2^HamStream.costBits n (n*n) (HamStream.ell n)+g*(2^high E*(2^TourSearch.quotaBits n*price E c))

theorem highBound {n : ℕ} (E : Arcs n) (C : Finset (Fin (n*n))) (hC : C∈parts E) : TourPlan.guessWidth (env (restricted E C))≤high E :=
  Finset.le_sup (s:=(parts E).toFinset) (f:=fun C=>TourPlan.guessWidth (env (restricted E C))) (List.mem_toFinset.mpr hC)
theorem pricePos {n : ℕ} (E : Arcs n) (c : ℕ) : 0<price E c := Nat.zero_lt_one.trans_le (le_max_left ..)

attribute [local irreducible] fee parts TourPlan.guessWidth TourSearch.quotaBits contextKey

theorem priceBound {n : ℕ} (E : Arcs n) (c : ℕ) (C : Finset (Fin (n*n))) (hC : C∈parts E) {j t : ℕ}
    (hj : j<2^TourPlan.guessWidth (env (restricted E C))) (ht : t<2^TourSearch.quotaBits n) : fee c (contextKey E C j t)≤price E c := by
  unfold price
  let Q (C : Finset (Fin (n*n))) (j : ℕ) := (Finset.range (2^TourSearch.quotaBits n)).sup (fun t=>fee c (contextKey E C j t))
  let V (C : Finset (Fin (n*n))) := (Finset.range (2^TourPlan.guessWidth (env (restricted E C)))).sup (Q C)
  have atT : fee c (contextKey E C j t)≤Q C j := Finset.le_sup (f:=fun i=>fee c (contextKey E C j i)) (Finset.mem_range.mpr ht)
  have atJ : Q C j≤V C := Finset.le_sup (f:=Q C) (Finset.mem_range.mpr hj)
  exact atT.trans (atJ.trans ((Finset.le_sup (f:=V) (List.mem_toFinset.mpr hC)).trans (le_max_right ..)))

end Ssc.HamOriginal


