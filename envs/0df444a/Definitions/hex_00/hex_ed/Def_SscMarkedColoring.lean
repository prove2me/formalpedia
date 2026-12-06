-- Prove2me | Definitions.hex_00.hex_ed.Def_SscMarkedColoring
-- name    : SscMarkedColoring
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:30.953825+00:00
-- url     : https://prove2.me/theorems/00ed2933-25b0-5987-afab-ca6b30aac76a
-- title:
--   Edge table after the two coloring passes
-- statement:
--   Identifies the final stored color of every endpoint with its color in the deterministic greedy coloring.

import Definitions.hex_09.hex_7c.Def_SscColorMachine
import Definitions.hex_bb.hex_69.Def_SscWordArguments

namespace Ssc.D1.MarkedColoring

open WordCode WordCode.WordFunction WordCode.WordProcedure PackingChoice GreedyWords ColorSweep

theorem filled {α : Type} [DecidableEq α] {k} (hk : 0<k) (cost : (α→Option (Fin k))→ℕ)
    (vs : List α) (f : α→Option (Fin k)) (i : α) (h : i∈vs ∨ (f i).isSome=true) :
    ((trace hk cost vs f).1 i).isSome=true := by
  induction vs generalizing f with
  | nil => simpa [trace] using h
  | cons v vs ih =>
    let c := bestLabel (fun c=>cost (Function.update f v (some c))) ⟨0,hk⟩ (List.finRange k)
    let next := Function.update f v (some c)
    change ((trace hk cost vs next).1 i).isSome=true
    apply ih next
    by_cases eq : i=v
    · subst i; exact Or.inr (by simp [next])
    · rcases h with mem|was
      · exact Or.inl ((List.mem_cons.mp mem).resolve_left eq)
      · exact Or.inr (by simpa [next,eq,Function.update_of_ne] using was)

private theorem total {t k : ℕ} (hk : 0<k) (cost : (Fin t→Option (Fin k))→ℕ)
    (v : Fin t) :
    let f := (trace hk cost (List.finRange t) (fun _=>none)).1 v
    f=some (f.getD ⟨0,hk⟩) := by
  have eq := filled hk cost (List.finRange t) (fun _=>none) v (Or.inl (List.mem_finRange v))
  generalize (trace hk cost (List.finRange t) (fun _=>none)).1 v=p at eq ⊢
  cases p <;> simp_all

theorem finalMarks {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) :
    let first := sweep hk ends ((List.finRange l).map Sum.inl) (initial l r k)
    let last := sweep hk ends ((List.finRange r).map Sum.inr) first.1
    let c := greedyColoring ends k hk
    last.1=(some ∘ c.1,some ∘ c.2) := by
  let L (f : Fin l→Option (Fin k)) := score ends f (fun _=>none)
  let lt_ := (trace hk L (List.finRange l) (fun _=>none)).1
  let R (g : Fin r→Option (Fin k)) := score ends lt_ g
  let rt_ := (trace hk R (List.finRange r) (fun _=>none)).1
  have leftEq := (equivalent hk L (List.finRange l) (fun _=>none) (List.nodup_finRange l) (fun _ _=>rfl)).1
  have rightEq := (equivalent hk R (List.finRange r) (fun _=>none) (List.nodup_finRange r) (fun _ _=>rfl)).1
  have a : lt_=fillLabels hk L (List.finRange l) (fun _=>none) := leftEq
  have b : rt_=fillLabels hk (fun g=>score ends (fillLabels hk L (List.finRange l) (fun _=>none)) g) (List.finRange r) (fun _=>none) := by
    rw [show rt_=_ from rightEq]; unfold R; rw [a]
  dsimp only
  rw [show initial l r k=(fun _=>none,fun _=>none) from rfl,ColorSweep.left,ColorSweep.right]
  change (lt_,rt_)=(some ∘ (greedyColoring ends k hk).1,some ∘ (greedyColoring ends k hk).2)
  apply Prod.ext
  · funext i
    exact (total hk L i).trans (congrArg (fun p=>some (Option.getD p ⟨0,hk⟩)) (congrFun a i))
  · funext i
    exact (total hk R i).trans (congrArg (fun p=>some (Option.getD p ⟨0,hk⟩)) (congrFun b i))

def markings (graph lc rc : List Bool) :=
  GreedyTape.marked.eval ![GreedyTape.marked.eval ![graph,lc,[false]],rc,[true]]

attribute [local irreducible] GreedyTape.marked

def compute : Routine (fun s : Store 3=>markings (s 0) (s 1) (s 2)) :=
  three (checked GreedyTape.marked)
    (three (checked GreedyTape.marked) (argument 0) (argument 1) (literal [false])) (argument 2) (literal [true])

theorem sweepGraph {l r e k v} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (m : Marks l r k)
    (tag : Fin v→Fin l⊕Fin r) (side : Bool)
    (idx : ∀i,GreedyTape.placeWord [side] (List.replicate i.val true)=site (tag i))
    (clock : List Bool) (len : clock.length=v) :
    GreedyTape.marked.eval ![graph ends m,clock,[side]]=graph ends (sweep hk ends ((List.finRange v).map tag) m).1 := by
  let s := WordProcedure.initial 9 (![graph ends m,clock,[side]] : Store 3)
  have run := GreedyTape.result hk ends m tag side idx s rfl len rfl
  simpa only [GreedyTape.marked,exportWord,operation] using run.1

theorem colored {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (lc rc : List Bool) (left : lc.length=l) (right : rc.length=r) :
    let c := greedyColoring ends k hk
    markings (graph ends (initial l r k)) lc rc=graph ends (some ∘ c.1,some ∘ c.2) := by
  unfold markings
  rw [sweepGraph hk ends (initial l r k) Sum.inl false (fun _=>rfl) lc left,
    sweepGraph hk ends _ Sum.inr true (fun _=>rfl) rc right,finalMarks]

end Ssc.D1.MarkedColoring


