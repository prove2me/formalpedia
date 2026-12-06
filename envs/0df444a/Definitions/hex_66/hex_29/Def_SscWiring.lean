-- Prove2me | Definitions.hex_66.hex_29.Def_SscWiring
-- name    : SscWiring
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:34.745506+00:00
-- url     : https://prove2.me/theorems/6629b5a0-548e-57a9-9cc1-de2714b48434
-- title:
--   Static register connections
-- statement:
--   Copy words across disjoint register banks with a precise output lookup.

import Definitions.hex_2b.hex_f0.Def_SscLoopResources

namespace Ssc.WordCode.Wiring

open Block Resources

/-- Each wire copies a source register into a destination register. The first occurrence
of a destination takes precedence. The source bank is disjoint from the destination bank. -/
def program {v w n} (dst : Fin v ↪ Fin n) (src : Fin w→Fin n) : List (Fin v×Fin w)→Block n
  | [] => skip
  | (i,j)::rest => seq (program dst src rest) (assign (dst i) (src j))

def lookup {v w} (i : Fin v) : List (Fin v×Fin w)→Option (Fin w)
  | [] => none
  | (a,b)::rest => if i=a then some b else lookup i rest

def embed {v w V W} (dst : Fin v ↪ Fin V) (src : Fin w→Fin W) (xs : List (Fin v×Fin w)) :=
  xs.map (fun p=>(dst p.1,src p.2))

theorem found {v w V W} (dst : Fin v ↪ Fin V) (src : Fin w→Fin W) (xs : List (Fin v×Fin w)) (rest : List (Fin V×Fin W))
    {i j} (h : lookup i xs=some j) : lookup (dst i) (embed dst src xs++rest)=some (src j) := by
  induction xs with
  | nil => simp [lookup] at h
  | cons a xs ih =>
    by_cases eq : i=a.1
    · have same : a.2=j := by simpa only [lookup,if_pos eq,Option.some.injEq] using h
      simp [embed,lookup,eq,same]
    · have rem : lookup i xs=some j := by simpa only [lookup,if_neg eq] using h
      simpa only [embed,List.map_cons,List.cons_append,lookup,if_neg (dst.injective.ne eq)] using ih rem

theorem poly {v w n} (dst : Fin v ↪ Fin n) (src : Fin w→Fin n) (ls : List (Fin v×Fin w)) :
    Poly (program dst src ls) := by
  induction ls with
  | nil => exact poly_skip
  | cons p ps ih => exact poly_seq ih (assign_poly _ _)

theorem away {v w n} (dst : Fin v ↪ Fin n) (src : Fin w→Fin n) (ls : List (Fin v×Fin w))
    (j : Fin n) (ne : ∀ i,dst i≠j) (s : Store n) : (program dst src ls).proc.result s j=s j := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    change Function.update _ (dst p.1) _ j=_
    rw [Function.update_of_ne (ne p.1).symm]; exact ih

theorem read {v w n} (dst : Fin v ↪ Fin n) (src : Fin w→Fin n) (disjoint : ∀i j,dst i≠src j)
    (ls : List (Fin v×Fin w)) (s : Store n) (i : Fin v) :
    (program dst src ls).proc.result s (dst i)=(lookup i ls).elim (s (dst i)) (fun j=>s (src j)) := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    let t := (program dst src ps).proc.result s
    change Function.update t (dst p.1) (t (src p.2)) (dst i)=(if i=p.1 then some p.2 else lookup i ps).elim _ _
    by_cases h : i=p.1
    · rw [h,if_pos rfl,Function.update_self]
      exact away dst src ps _ (fun a=>disjoint a p.2) s
    · rw [if_neg h,Function.update_of_ne (dst.injective.ne h)]
      exact ih

theorem routed {v w n} (dst : Fin v ↪ Fin n) (src : Fin w→Fin n) (disjoint : ∀i j,dst i≠src j)
    (ls : List (Fin v×Fin w)) (s : Store n) {i j} (part : lookup i ls=some j) :
    (program dst src ls).proc.result s (dst i)=s (src j) := by
  rw [read dst src disjoint ls s i,part]; rfl

end Ssc.WordCode.Wiring


