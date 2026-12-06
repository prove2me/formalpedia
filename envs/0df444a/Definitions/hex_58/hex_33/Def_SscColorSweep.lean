-- Prove2me | Definitions.hex_58.hex_33.Def_SscColorSweep
-- name    : SscColorSweep
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:11.991582+00:00
-- url     : https://prove2.me/theorems/5833a44f-05ac-5dc9-964c-ddb8eb2b3392
-- title:
--   Greedy sweeps in the input order
-- statement:
--   Identifies the two lists of emitted labels with the deterministic greedy coloring, also for isolated vertices.

import Definitions.hex_ae.hex_a6.Def_SscGreedyWords

namespace Ssc.D1.ColorSweep

open PackingChoice GreedyWords

def trace {α : Type} [DecidableEq α] {k} (hk : 0<k) (cost : (α→Option (Fin k))→ℕ) :
    List α→(α→Option (Fin k))→(α→Option (Fin k))×List (Fin k)
  | [],f => (f,[])
  | v::vs,f =>
    let c := bestLabel (fun c=>cost (Function.update f v (some c))) ⟨0,hk⟩ (List.finRange k)
    let t := trace hk cost vs (Function.update f v (some c))
    (t.1,c::t.2)

private theorem away {α : Type} [DecidableEq α] {k} (hk : 0<k) (cost : (α→Option (Fin k))→ℕ) (vs : List α)
    (f : α→Option (Fin k)) (a : α) (h : a∉vs) : (trace hk cost vs f).1 a=f a := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    have apart : a≠v := fun eq=>h (List.mem_cons.mpr (Or.inl eq))
    have rest : a∉vs := fun hit=>h (List.mem_cons.mpr (Or.inr hit))
    exact (ih _ rest).trans (Function.update_of_ne apart ..)

theorem equivalent {α : Type} [DecidableEq α] {k} (hk : 0<k) (cost : (α→Option (Fin k))→ℕ)
    (vs : List α) (f : α→Option (Fin k)) (order : vs.Nodup) (fresh : ∀i∈vs,f i=none) :
    let t := trace hk cost vs f
    t.1=fillLabels hk cost vs f ∧ t.2=vs.map (fun i=>(t.1 i).getD ⟨0,hk⟩) := by
  induction vs generalizing f with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    let c := bestLabel (fun c=>cost (Function.update f v (some c))) ⟨0,hk⟩ (List.finRange k)
    let next := Function.update f v (some c)
    let t := trace hk cost vs next
    have nd := List.nodup_cons.mp order
    have more (i) (hit : i∈vs) : next i=none := by
      have apart : i≠v := fun e=>nd.1 (e ▸ hit)
      exact (Function.update_of_ne apart ..).trans (fresh i (by simp [hit]))
    have h := ih next nd.2 more
    have previous : t.1 v=some c := (away hk cost vs next v nd.1).trans (Function.update_self ..)
    have start := fresh v (List.mem_cons_self)
    change t.1=fillLabels hk cost (v::vs) f ∧ c::t.2=(v::vs).map (fun i=>(t.1 i).getD ⟨0,hk⟩)
    constructor
    · simpa only [fillLabels,start,Option.isSome_none,Bool.false_eq_true,if_false] using h.1
    · rw [List.map_cons,previous,Option.getD_some]; exact congrArg (c::·) h.2

theorem left {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (vs : List (Fin l))
    (f : Fin l→Option (Fin k)) (g : Fin r→Option (Fin k)) :
    let t := trace hk (fun h=>score ends h g) vs f
    sweep hk ends (vs.map Sum.inl) (f,g)=((t.1,g),t.2) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    let c := choose hk ends (f,g) (.inl v)
    let next := Function.update f v (some c)
    let rest := sweep hk ends (vs.map Sum.inl) (next,g)
    let t := trace hk (fun h=>score ends h g) vs next
    change (rest.1,c::rest.2)=((t.1,g),c::t.2)
    dsimp only [rest]; rw [ih next]

theorem right {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (vs : List (Fin r))
    (f : Fin l→Option (Fin k)) (g : Fin r→Option (Fin k)) :
    let t := trace hk (fun h=>score ends f h) vs g
    sweep hk ends (vs.map Sum.inr) (f,g)=((f,t.1),t.2) := by
  induction vs generalizing g with
  | nil => rfl
  | cons v vs ih =>
    let c := choose hk ends (f,g) (.inr v)
    let next := Function.update g v (some c)
    let rest := sweep hk ends (vs.map Sum.inr) (f,next)
    let t := trace hk (fun h=>score ends f h) vs next
    change (rest.1,c::rest.2)=((f,t.1),c::t.2)
    dsimp only [rest]; rw [ih next]

def initial (l r k : ℕ) : Marks l r k := (fun _=>none, fun _=>none)
def words {v k} (f : Fin v→Fin k) := (List.finRange v).flatMap (fun i=>label (f i))

theorem both {l r e k} (hk : 0<k) (ends : Fin e→Fin l×Fin r) :
    let first := sweep hk ends ((List.finRange l).map Sum.inl) (initial l r k)
    let last := sweep hk ends ((List.finRange r).map Sum.inr) first.1
    let coloring := greedyColoring ends k hk
    first.2.flatMap label=words coloring.1 ∧ last.2.flatMap label=words coloring.2 := by
  let leftCost (f : Fin l→Option (Fin k)) := score ends f (fun _=>none)
  let left_ := trace hk leftCost (List.finRange l) (fun _=>none)
  have h := equivalent hk leftCost (List.finRange l) (fun _=>none) (List.nodup_finRange l) (fun _ _=>rfl)
  let rightCost (g : Fin r→Option (Fin k)) := score ends left_.1 g
  have t := equivalent hk rightCost (List.finRange r) (fun _=>none) (List.nodup_finRange r) (fun _ _=>rfl)
  dsimp only
  rw [show initial l r k=(fun _=>none,fun _=>none) from rfl,left,right]
  change left_.2.flatMap label=words (greedyColoring ends k hk).1 ∧
    (trace hk rightCost (List.finRange r) (fun _=>none)).2.flatMap label=words (greedyColoring ends k hk).2
  rw [h.2,t.2]
  simp only [List.flatMap_map,words,Function.comp_def,greedyColoring]
  constructor
  · congr 1; funext i; exact congrArg (fun z=>label (z.getD ⟨0,hk⟩)) (congrFun h.1 i)
  · apply List.flatMap_congr; intro i _
    congr 1
    have eq : (trace hk rightCost (List.finRange r) (fun _=>none)).1=
        fillLabels hk (fun g=>score ends (fillLabels hk leftCost (List.finRange l) (fun _=>none)) g) (List.finRange r) (fun _=>none) := by
      rw [t.1]; unfold rightCost; rw [show left_.1=_ from h.1]
    exact congrArg (fun y=>y.getD ⟨0,hk⟩) (congrFun eq i)

end Ssc.D1.ColorSweep


