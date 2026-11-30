-- Prove2me | Definitions.hex_03.hex_a6.Def_CB_129
-- name    : CB_129
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:19.171277+00:00
-- url     : https://prove2.me/theorems/03a6b4b6-8318-50c2-bf08-70a2431c7024
-- title:
--   Coordinating Boundaries library, part 129
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.SLP.Build`, `Solutions.SLP.Subs`, `Solutions.SLP.Canon`, `Solutions.SLP.Keys`, `Solutions.SLP.Gen`, `Solutions.SLP.Rows`, `Solutions.SLP.Flow`, `Solutions.SLP.Pi` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Theorems.hex_a4.hex_c3.Thm_OAI_Optimization_LinearProgramming_Compression_exists_small_rat_feasible
import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_ab.hex_19.Def_CB_60

section
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
abbrev SIn := (ℕ × ℕ × ℕ × ℕ) × PartL × List (List ℕ) × List (List (List ℕ)) × LInst
abbrev Key := ℕ × List ℕ × List (List ℕ)
abbrev DagF := (ℕ × ℕ) × PartL × List (List ℕ) × ℕ × List ℕ × List ℕ × LInst → List Arc
section Data
variable (x : SIn)
def qX : ℕ := x.1.1
def ΔX : ℕ := x.1.2.1
def KX : ℕ := x.1.2.2.1
def fuelX : ℕ := x.1.2.2.2
def plX : PartL := x.2.1
def ρX : List (List ℕ) := x.2.2.1
def HsX : List (List (List ℕ)) := x.2.2.2.1
def LX : LInst := x.2.2.2.2
def lenX : ℕ := x.2.1.2.length
def nX : ℕ := x.2.2.2.2.2.length
def mX : ℕ := x.2.2.2.2.1
def nsX : ℕ := (x.2.1.2.eraseDupsBy (fun a b => decide (a = b))).length
def cps : List (List (List ℕ)) := if x.2.2.2.1.length = 0 then [List.replicate (lenX x) []] else x.2.2.2.1
def ncX : ℕ := (cps x).length
def hAt (c k : ℕ) : List ℕ := ((cps x).getD c []).getD k []
def canon (c k : ℕ) : List ℕ := (List.range (nX x)).filter (fun j => decide (j ∈ hAt x c k))
end Data
def subsC (fuel : ℕ) (l : List ℕ) : List (List ℕ) :=
  l.foldl (fun acc a => (acc ++ acc.map (· ++ [a])).take fuel) [[]]
def subsL (l : List ℕ) : List (List ℕ) :=
  l.foldl (fun acc a => acc ++ acc.map (· ++ [a])) [[]]
section Data2
variable (x : SIn)
def stl (c k : ℕ) : List (List ℕ) := subsC (fuelX x) (canon x c k)
variable (dg : DagF)
def dagOf (c k : ℕ) (A : List ℕ) : List Arc :=
  dg ((KX x, fuelX x), plX x, ρX x, k, canon x c k, A, LX x)
end Data2
def labC (o : Option ℕ) : ℕ := o.elim 0 (· + 1)
def Us (len : ℕ) : List (List ℕ) :=
  (List.range len).map (fun a => [a]) ++
  (List.range len).flatMap (fun b => (List.range b).map (fun a => [a, b])) ++
  (List.range len).flatMap (fun c => (List.range c).flatMap (fun b => (List.range b).map (fun a => [a, b, c])))
def disjL (a b : List ℕ) : Bool := a.all (fun j => decide (j ∉ b))
def djT (As : List (List ℕ)) : Bool :=
  (List.range As.length).all (fun p => (List.range As.length).all (fun p' => decide (p = p') ||
    disjL (As.getD p []) (As.getD p' [])))
def tupsRaw (S : ℕ → List (List ℕ)) (U : List ℕ) : List (List (List ℕ)) :=
  if U.length = 1 then (S (U.getD 0 0)).map (fun A => [A])
  else if U.length = 2 then (S (U.getD 0 0)).flatMap (fun A => (S (U.getD 1 0)).map (fun B => [A, B]))
  else if U.length = 3 then (S (U.getD 0 0)).flatMap (fun A => (S (U.getD 1 0)).flatMap
    (fun B => (S (U.getD 2 0)).map (fun C => [A, B, C])))
  else []
def restr (U V : List ℕ) (As : List (List ℕ)) : List (List ℕ) := V.map (fun B => As.getD (U.idxOf B) [])
def subs (len : ℕ) (U : List ℕ) : List (List ℕ) :=
  (Us len).filter (fun V => decide (V ≠ U) && V.all (fun B => decide (B ∈ U)))
section Keys
variable (x : SIn) (dg : DagF)
def tupS (c : ℕ) (U : List ℕ) : List (List (List ℕ)) := (tupsRaw (stl x c) U).filter djT
def yK (j k : ℕ) : Key := (0, [j, k], [])
def tK (j k : ℕ) : Key := (1, [j, k], [])
def pK (c k : ℕ) (A : List ℕ) : Key := (2, [c, k], [A])
def fK (c k : ℕ) (A : List ℕ) (e : ℕ) (a : Arc) : Key := (3, [c, k, e, a.1, a.2.1, labC a.2.2], [A])
def πK (c : ℕ) (U : List ℕ) (As : List (List ℕ)) : Key := (4, c :: U, As)
def keysY : List Key := (List.range (nX x)).flatMap (fun j => (List.range (lenX x)).map (fun k => yK j k))
def keysT : List Key := (List.range (nX x)).flatMap (fun j => (List.range (lenX x)).map (fun k => tK j k))
def keysP : List Key := (List.range (ncX x)).flatMap (fun c => (List.range (lenX x)).flatMap
  (fun k => (stl x c k).map (fun A => pK c k A)))
def arcsK (c k : ℕ) (A : List ℕ) : List Key :=
  (List.range (dagOf x dg c k A).length).map (fun e => fK c k A e ((dagOf x dg c k A).getD e (0, 0, none)))
def keysF : List Key := (List.range (ncX x)).flatMap (fun c => (List.range (lenX x)).flatMap
  (fun k => (stl x c k).flatMap (fun A => arcsK x dg c k A)))
def keysPi : List Key := (List.range (ncX x)).flatMap (fun c => (Us (lenX x)).flatMap
  (fun U => (tupS x c U).map (fun As => πK c U As)))
def keys : List Key := keysY x ++ keysT x ++ keysP x ++ keysF x dg ++ keysPi x
end Keys
section Rows
def hX (x : SIn) : ℕ := 400 * qX x * nX x * lenX x
def cJob (j : ℕ) (key : Key) : ℤ := if key.1 = 0 ∧ key.2.1.getD 0 0 = j then 1 else 0
def cDen (key : Key) : ℤ := if key.1 = 0 then -1 else 0
def cEpi (d : ℕ × ℕ × ℕ × ℕ) (key : Key) : ℤ :=
  if key = yK d.1 d.2.1 then 2 * (d.2.2.1 : ℤ) * d.2.2.2 else if key = tK d.1 d.2.1 then -((d.2.2.2 : ℤ) ^ 2) else 0
def cNorm (d : ℤ × ℕ × ℕ) (key : Key) : ℤ :=
  d.1 * (if key.1 = 2 ∧ key.2.1 = [d.2.1, d.2.2] then 1 else 0)
def isArc (c k : ℕ) (key : Key) : Bool := decide (key.1 = 3) && decide (key.2.1.take 2 = [c, k])
def cLab (d : ℤ × ℕ × ℕ × ℕ) (key : Key) : ℤ :=
  d.1 * ((if isArc d.2.1 d.2.2.2 key = true ∧ key.2.1.getD 5 0 = d.2.2.1 + 1 then 1 else 0) -
    (if key = yK d.2.2.1 d.2.2.2 then 1 else 0))
def cRoot (d : ℤ × ℕ × ℕ × List ℕ) (key : Key) : ℤ :=
  d.1 * ((if key = pK d.2.1 d.2.2.1 d.2.2.2 then 1 else 0) -
    (if isArc d.2.1 d.2.2.1 key = true ∧ key.2.2 = [d.2.2.2] ∧ key.2.1.getD 3 0 = 0 then 1 else 0))
def cCons (d : ℤ × ℕ × ℕ × List ℕ × ℕ) (key : Key) : ℤ :=
  d.1 * (if isArc d.2.1 d.2.2.1 key = true ∧ key.2.2 = [d.2.2.2.1] then
    (if key.2.1.getD 4 0 = d.2.2.2.2 then 1 else 0) - (if key.2.1.getD 3 0 = d.2.2.2.2 then 1 else 0) else 0)
def cPN (d : ℤ × ℕ × List ℕ) (key : Key) : ℤ :=
  d.1 * (if key.1 = 4 ∧ key.2.1 = d.2.1 :: d.2.2 then 1 else 0)
def cPM (d : ℤ × ℕ × List ℕ × List ℕ × List (List ℕ)) (key : Key) : ℤ :=
  d.1 * ((if key.1 = 4 ∧ key.2.1 = d.2.1 :: d.2.2.1 ∧ restr d.2.2.1 d.2.2.2.1 key.2.2 = d.2.2.2.2 then 1 else 0) -
    (if key = πK d.2.1 d.2.2.2.1 d.2.2.2.2 then 1 else 0))
def cPS (d : ℤ × ℕ × ℕ × List ℕ) (key : Key) : ℤ :=
  d.1 * ((if key = πK d.2.1 [d.2.2.1] [d.2.2.2] then 1 else 0) - (if key = pK d.2.1 d.2.2.1 d.2.2.2 then 1 else 0))
variable (x : SIn) (dg : DagF)
def sgns : List ℤ := [1, -1]
def nodes (G : List Arc) : List ℕ :=
  ((G.map (·.1) ++ G.map (·.2.1)).eraseDupsBy (fun a b => decide (a = b))).filter
    (fun v => decide (v ≠ 0) && decide (v ≠ (G.map fun a => a.2.1).foldr max 0))
def dJob : List ℕ := List.range (nX x)
def dDen : List ℤ := [-((mX x * ΔX x * lenX x * qX x : ℕ) : ℤ), -((KX x * nsX x * qX x ^ 8 : ℕ) : ℤ)]
def dEpi : List (ℕ × ℕ × ℕ × ℕ) := (List.range (nX x)).flatMap (fun j => (List.range (lenX x)).flatMap
  (fun k => (List.range (min (hX x + 1) (fuelX x))).map (fun l => (j, k, l, hX x))))
def dNorm : List (ℤ × ℕ × ℕ) := sgns.flatMap (fun s => (List.range (ncX x)).flatMap
  (fun c => (List.range (lenX x)).map (fun k => (s, c, k))))
def dLab : List (ℤ × ℕ × ℕ × ℕ) := sgns.flatMap (fun s => (List.range (ncX x)).flatMap
  (fun c => (List.range (nX x)).flatMap (fun j => (List.range (lenX x)).map (fun k => (s, c, j, k)))))
def dRoot : List (ℤ × ℕ × ℕ × List ℕ) := sgns.flatMap (fun s => (List.range (ncX x)).flatMap
  (fun c => (List.range (lenX x)).flatMap (fun k => (stl x c k).map (fun A => (s, c, k, A)))))
def dCons : List (ℤ × ℕ × ℕ × List ℕ × ℕ) := sgns.flatMap (fun s => (List.range (ncX x)).flatMap
  (fun c => (List.range (lenX x)).flatMap (fun k => (stl x c k).flatMap
    (fun A => (nodes (dagOf x dg c k A)).map (fun v => (s, c, k, A, v))))))
def dPN : List (ℤ × ℕ × List ℕ) := sgns.flatMap (fun s => (List.range (ncX x)).flatMap
  (fun c => (Us (lenX x)).map (fun U => (s, c, U))))
def dPM : List (ℤ × ℕ × List ℕ × List ℕ × List (List ℕ)) := sgns.flatMap (fun s => (List.range (ncX x)).flatMap
  (fun c => (Us (lenX x)).flatMap (fun U => (subs (lenX x) U).flatMap
    (fun V => (tupS x c V).map (fun Ds => (s, c, U, V, Ds))))))
def dPS : List (ℤ × ℕ × ℕ × List ℕ) := sgns.flatMap (fun s => (List.range (ncX x)).flatMap
  (fun c => (List.range (lenX x)).flatMap (fun k => (stl x c k).map (fun A => (s, c, k, A)))))
def rowsOf {D : Type} (ks : List Key) (ds : List D) (cf : D → Key → ℤ) (bd : D → ℤ) : List (List ℤ × ℤ) :=
  ds.map (fun d => (ks.map (cf d), bd d))
def rows : List (List ℤ × ℤ) :=
  rowsOf (keys x dg) (dJob x) cJob (fun _ => 1) ++
  rowsOf (keys x dg) (dDen x) (fun _ => cDen) id ++
  rowsOf (keys x dg) (dEpi x) cEpi (fun d => ((d.2.2.1 ^ 2 : ℕ) : ℤ)) ++
  rowsOf (keys x dg) (dNorm x) cNorm (fun d => d.1) ++
  rowsOf (keys x dg) (dLab x) cLab (fun _ => 0) ++
  rowsOf (keys x dg) (dRoot x) cRoot (fun _ => 0) ++
  rowsOf (keys x dg) (dCons x dg) cCons (fun _ => 0) ++
  rowsOf (keys x dg) (dPN x) cPN (fun d => d.1) ++
  rowsOf (keys x dg) (dPM x) cPM (fun _ => 0) ++
  rowsOf (keys x dg) (dPS x) cPS (fun _ => 0)
def cObj (q : ℕ) (key : Key) : ℤ := if key.1 = 0 then (q : ℤ) else if key.1 = 1 then -1 else 0
def lpData : List (List ℤ) × List ℤ × List ℤ :=
  ((rows x dg).map Prod.fst, (rows x dg).map Prod.snd, (keys x dg).map (cObj (qX x)))
end Rows
section Decode
variable (x : SIn) (dg : DagF)
def solV (ks : List Key) (sol : List (ℕ × ℕ)) (k : Key) : ℕ × ℕ := ((ks.zip sol).lookup k).getD (0, 1)
def decodeC (sol : List (ℕ × ℕ)) (c : ℕ) : OutL :=
  ((List.range (nX x)).map (fun j => (List.range (lenX x)).map (fun k => solV (keys x dg) sol (yK j k))),
   (cps x).getD c [],
   (List.range (lenX x)).map (fun k => (stl x c k).map (fun A =>
      (A, solV (keys x dg) sol (pK c k A),
        withW (dagOf x dg c k A) ((arcsK x dg c k A).map (solV (keys x dg) sol))))),
   (Us (lenX x)).flatMap (fun U => (tupS x c U).map (fun As => ((U, As), solV (keys x dg) sol (πK c U As)))))
def decode (sol : List (ℕ × ℕ)) : OutL := decodeC x dg sol (ncX x - 1)
def slpF (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ))) : Option OutL :=
  (f (lpData x dg)).map (decode x dg)
end Decode
end CoordBoundaries.Throughput.SLP
end
section
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem subs_step_mem (acc : List (List ℕ)) (l : List ℕ) (A : List ℕ) :
    A ∈ l.foldl (fun acc a => acc ++ acc.map (· ++ [a])) acc ↔ ∃ B ∈ acc, ∃ C, C.Sublist l ∧ A = B ++ C := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨B, hB, C, hC, rfl⟩
      rcases List.mem_append.1 hB with hB | hB
      · exact ⟨B, hB, C, hC.cons a, rfl⟩
      · obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
        exact ⟨B', hB', a :: C, hC.cons_cons a, by simp⟩
    · rintro ⟨B, hB, C, hC, rfl⟩
      cases hC with
      | cons _ hC => exact ⟨B, List.mem_append_left _ hB, _, hC, rfl⟩
      | cons_cons _ hC => exact ⟨B ++ [a], List.mem_append_right _ (List.mem_map_of_mem hB), _, hC, by simp⟩
theorem mem_subsL (l A : List ℕ) : A ∈ subsL l ↔ A.Sublist l := by
  unfold subsL
  rw [subs_step_mem]
  constructor
  · rintro ⟨B, hB, C, hC, rfl⟩
    simp at hB; subst hB; simpa using hC
  · intro h; exact ⟨[], by simp, A, h, by simp⟩
theorem length_subs_step (acc : List (List ℕ)) (l : List ℕ) :
    (l.foldl (fun acc a => acc ++ acc.map (· ++ [a])) acc).length = acc.length * 2 ^ l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih]; simp [pow_succ]; ring
theorem subsC_step_eq (fuel : ℕ) (acc : List (List ℕ)) (l : List ℕ) (h : acc.length * 2 ^ l.length ≤ fuel) :
    l.foldl (fun acc a => (acc ++ acc.map (· ++ [a])).take fuel) acc =
      l.foldl (fun acc a => acc ++ acc.map (· ++ [a])) acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    have h1 : (acc ++ acc.map (· ++ [a])).length ≤ fuel := by
      simp only [List.length_append, List.length_map, List.length_cons, pow_succ] at h ⊢
      have : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
      nlinarith
    rw [List.take_of_length_le h1]
    exact ih _ (by simp only [List.length_append, List.length_map, List.length_cons, pow_succ] at h ⊢; linarith)
theorem subsC_eq (fuel : ℕ) (l : List ℕ) (h : 2 ^ l.length ≤ fuel) : subsC fuel l = subsL l := by
  unfold subsC subsL
  exact subsC_step_eq fuel _ l (by simpa using h)
theorem nodup_subs_step (fuel : ℕ) (acc : List (List ℕ)) (l : List ℕ) (S : Finset ℕ) (hacc : acc.Nodup)
    (hS : ∀ B ∈ acc, ∀ b ∈ B, b ∈ S) (hl : l.Nodup) (hlS : ∀ a ∈ l, a ∉ S) :
    (l.foldl (fun acc a => (acc ++ acc.map (· ++ [a])).take fuel) acc).Nodup := by
  induction l generalizing acc S with
  | nil => simpa using hacc
  | cons a l ih =>
    rw [List.foldl_cons]
    have ha : a ∉ S := hlS a List.mem_cons_self
    refine ih _ (insert a S) ?_ ?_ (List.nodup_cons.1 hl).2 ?_
    · apply List.Nodup.sublist (List.take_sublist _ _)
      rw [List.nodup_append]
      refine ⟨hacc, hacc.map (fun B B' h => by simpa using h), ?_⟩
      intro B hB B' hB' hBB
      obtain ⟨B'', _, rfl⟩ := List.mem_map.1 hB'
      subst hBB
      exact ha (hS _ hB a (by simp))
    · intro B hB b hb
      rcases List.mem_append.1 ((List.take_sublist _ _).subset hB) with hB | hB
      · exact Finset.mem_insert_of_mem (hS B hB b hb)
      · obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
        rcases List.mem_append.1 hb with hb | hb
        · exact Finset.mem_insert_of_mem (hS B' hB' b hb)
        · simp at hb; subst hb; exact Finset.mem_insert_self _ _
    · intro b hb hb'
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact (List.nodup_cons.1 hl).1 hb
      · exact hlS b (List.mem_cons_of_mem _ hb) hb'
theorem nodup_subsC (fuel : ℕ) (l : List ℕ) (hl : l.Nodup) : (subsC fuel l).Nodup := by
  unfold subsC
  cases fuel with
  | zero =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.foldl_cons]
      simp only [List.take_zero]
      have : ∀ l : List ℕ, l.foldl (fun (_ : List (List ℕ)) (_ : ℕ) => ([] : List (List ℕ))) [] = [] := by
        intro l; induction l <;> simp_all
      rw [this]; simp
  | succ f =>
    exact nodup_subs_step _ _ l ∅ (by simp) (by simp) hl (by simp)
theorem subs_step_sub (fuel : ℕ) (acc : List (List ℕ)) (l : List ℕ) (A : List ℕ)
    (hA : A ∈ l.foldl (fun acc a => (acc ++ acc.map (· ++ [a])).take fuel) acc) :
    ∃ B ∈ acc, ∃ C, C.Sublist l ∧ A = B ++ C := by
  induction l generalizing acc with
  | nil => exact ⟨A, by simpa using hA, [], List.Sublist.slnil, by simp⟩
  | cons a l ih =>
    rw [List.foldl_cons] at hA
    obtain ⟨B, hB, C, hC, rfl⟩ := ih _ hA
    rcases List.mem_append.1 ((List.take_sublist _ _).subset hB) with hB | hB
    · exact ⟨B, hB, C, hC.cons a, rfl⟩
    · obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hB
      exact ⟨B', hB', a :: C, hC.cons_cons a, by simp⟩
theorem sub_of_mem_subsC (fuel : ℕ) (l A : List ℕ) (hA : A ∈ subsC fuel l) : A.Sublist l := by
  obtain ⟨B, hB, C, hC, rfl⟩ := subs_step_sub fuel _ l A hA
  simp at hB; subst hB; simpa using hC
end CoordBoundaries.Throughput.SLP
end
section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem mem_jobsF (n : ℕ) (l : List ℕ) (j : Fin n) : j ∈ jobsF n l ↔ (j : ℕ) ∈ l := by
  simp only [jobsF, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with hh
    · simp only [Option.some.injEq] at h; subst h; exact ha
  · intro h; exact ⟨j, h, by simp⟩
def Canon (n : ℕ) (A : List ℕ) : Prop := A.Pairwise (· < ·) ∧ ∀ j ∈ A, j < n
theorem mem_jl {n : ℕ} (C : Finset (Fin n)) (j : ℕ) : j ∈ jl C ↔ ∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ C := by
  simp only [jl, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨h, hj⟩; exact ⟨_, hj, rfl⟩
theorem jl_canon {n : ℕ} (C : Finset (Fin n)) : Canon n (jl C) := by
  refine ⟨?_, fun j hj => ((mem_jl C j).1 hj).1⟩
  have h1 := Finset.pairwise_sort C (· ≤ ·)
  have h2 := Finset.sort_nodup C (· ≤ ·)
  unfold jl
  rw [List.pairwise_map]
  have h3 : (C.sort (· ≤ ·)).Pairwise (fun a b => a ≤ b ∧ a ≠ b) := List.Pairwise.and h1 h2
  exact h3.imp fun h => lt_of_le_of_ne h.1 (fun h' => h.2 (Fin.ext h'))
theorem canon_eq {n : ℕ} {A B : List ℕ} (hA : Canon n A) (hB : Canon n B) (h : ∀ j, j ∈ A ↔ j ∈ B) :
    A = B := by
  have hpA : A.Pairwise (· ≤ ·) := hA.1.imp le_of_lt
  have hpB : B.Pairwise (· ≤ ·) := hB.1.imp le_of_lt
  have hnA : A.Nodup := hA.1.imp ne_of_lt
  have hnB : B.Nodup := hB.1.imp ne_of_lt
  have hperm : A.Perm B := (List.perm_ext_iff_of_nodup hnA hnB).2 h
  exact hperm.eq_of_pairwise' hpA hpB
theorem jl_jobsF {n : ℕ} {A : List ℕ} (hA : Canon n A) : jl (jobsF n A) = A := by
  refine canon_eq (jl_canon _) hA fun j => ?_
  rw [mem_jl]
  constructor
  · rintro ⟨h, hj⟩; exact (mem_jobsF n A ⟨j, h⟩).1 hj
  · intro hj; exact ⟨hA.2 j hj, (mem_jobsF n A ⟨j, hA.2 j hj⟩).2 hj⟩
theorem jobsF_jl {n : ℕ} (C : Finset (Fin n)) : jobsF n (jl C) = C := by
  ext j; rw [mem_jobsF, mem_jl]; simp
theorem jobsF_inj {n : ℕ} {A B : List ℕ} (hA : Canon n A) (hB : Canon n B) (h : jobsF n A = jobsF n B) :
    A = B := by
  rw [← jl_jobsF hA, ← jl_jobsF hB, h]
theorem canon_sublist {n : ℕ} {A B : List ℕ} (hB : Canon n B) (h : A.Sublist B) : Canon n A :=
  ⟨hB.1.sublist h, fun j hj => hB.2 j (h.subset hj)⟩
theorem canon_nodup {n : ℕ} {A : List ℕ} (hA : Canon n A) : A.Nodup := hA.1.imp ne_of_lt
section X
variable (x : SIn)
theorem canon_canon (c k : ℕ) : Canon (nX x) (canon x c k) :=
  ⟨(List.pairwise_lt_range).filter _, fun j hj => List.mem_range.1 (List.mem_filter.1 hj).1⟩
theorem mem_canon (c k j : ℕ) : j ∈ canon x c k ↔ j < nX x ∧ j ∈ hAt x c k := by
  simp [canon]
theorem jobsF_canon (c k : ℕ) : jobsF (nX x) (canon x c k) = jobsF (nX x) (hAt x c k) := by
  ext j; rw [mem_jobsF, mem_jobsF, mem_canon]; simp [j.2]
theorem canon_length_le (c k : ℕ) (h : (hAt x c k).Nodup) : (canon x c k).length ≤ (hAt x c k).length := by
  apply List.Subperm.length_le
  exact (List.subperm_ext_iff).2 fun j hj => by
    rw [List.count_eq_one_of_mem (canon_nodup (canon_canon x c k)) hj]
    exact List.count_pos_iff.2 ((mem_canon x c k j).1 hj).2
theorem stl_nodup (c k : ℕ) : (stl x c k).Nodup := nodup_subsC _ _ (canon_nodup (canon_canon x c k))
theorem stl_canon (c k : ℕ) (A : List ℕ) (hA : A ∈ stl x c k) : Canon (nX x) A :=
  canon_sublist (canon_canon x c k) (sub_of_mem_subsC _ _ _ hA)
theorem stl_sub (c k : ℕ) (A : List ℕ) (hA : A ∈ stl x c k) : jobsF (nX x) A ⊆ jobsF (nX x) (hAt x c k) := by
  intro j hj
  rw [← jobsF_canon, mem_jobsF]
  exact (sub_of_mem_subsC _ _ _ hA).subset ((mem_jobsF _ _ _).1 hj)
theorem stl_complete (c k : ℕ) (hf : 2 ^ (canon x c k).length ≤ fuelX x) (S : Finset (Fin (nX x)))
    (hS : S ⊆ jobsF (nX x) (hAt x c k)) : ∃ A ∈ stl x c k, jobsF (nX x) A = S := by
  refine ⟨jl S, ?_, jobsF_jl S⟩
  unfold stl
  rw [subsC_eq _ _ hf, mem_subsL]
  have : jl S = (canon x c k).filter (fun j => decide (j ∈ jl S)) := by
    refine canon_eq (jl_canon S) (canon_sublist (canon_canon x c k) (List.filter_sublist)) fun j => ?_
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hj
      refine ⟨?_, hj⟩
      obtain ⟨h, hjS⟩ := (mem_jl S j).1 hj
      have := hS hjS
      rw [← jobsF_canon, mem_jobsF] at this
      exact this
    · exact fun h => h.2
  rw [this]; exact List.filter_sublist
end X
theorem mem_Us (len : ℕ) (l : List ℕ) :
    l ∈ Us len ↔ l.Pairwise (· < ·) ∧ (∀ x ∈ l, x < len) ∧ 1 ≤ l.length ∧ l.length ≤ 3 := by
  constructor
  · intro h
    simp only [Us, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at h
    rcases h with (⟨a, ha, rfl⟩ | ⟨b, hb, a, ha, rfl⟩) | ⟨c, hc, b, hb, a, ha, rfl⟩
    · simp [ha]
    · refine ⟨by simp [ha], ?_, by simp, by simp⟩
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · refine ⟨by simp; omega, ?_, by simp, by simp⟩
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · rintro ⟨hs, hx, h1, h3⟩
    simp only [Us, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
    match l, hs, hx, h1, h3 with
    | [a], _, hx, _, _ => exact Or.inl (Or.inl ⟨a, hx a (by simp), rfl⟩)
    | [a, b], hs, hx, _, _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true] at hs
      exact Or.inl (Or.inr ⟨b, hx b (by simp), a, hs.1, rfl⟩)
    | [a, b, c], hs, hx, _, _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true] at hs
      exact Or.inr ⟨c, hx c (by simp), b, hs.2.1, a, hs.1.1, rfl⟩
    | [], _, _, h1, _ => simp at h1
    | _ :: _ :: _ :: _ :: _, _, _, _, h3 => simp at h3; omega
theorem Us_nodup (len : ℕ) : (Us len).Nodup := by
  have h1 : ((List.range len).map (fun a => [a])).Nodup :=
    (List.nodup_range).map (fun a b h => by simpa using h)
  have h2 : ((List.range len).flatMap (fun b => (List.range b).map (fun a => [a, b]))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => (List.nodup_range).map (fun a a' h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro b b' _ _ hne l hl hl'
    simp only [List.mem_map] at hl hl'
    obtain ⟨a, _, rfl⟩ := hl; obtain ⟨a', _, h⟩ := hl'
    simp only [List.cons.injEq, and_true] at h
    exact hne (by omega)
  have h3 : ((List.range len).flatMap (fun c => (List.range c).flatMap
      (fun b => (List.range b).map (fun a => [a, b, c])))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun b _ => (List.nodup_range).map (fun a a' h => by simpa using h), ?_⟩
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro b b' _ _ hne l hl hl'
      simp only [List.mem_map] at hl hl'
      obtain ⟨a, _, rfl⟩ := hl; obtain ⟨a', _, h⟩ := hl'
      simp only [List.cons.injEq, and_true] at h
      exact hne (by omega)
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro c c' _ _ hne l hl hl'
      simp only [List.mem_map, List.mem_flatMap] at hl hl'
      obtain ⟨b, _, a, _, rfl⟩ := hl; obtain ⟨b', _, a', _, h⟩ := hl'
      simp only [List.cons.injEq, and_true] at h
      exact hne (by omega)
  unfold Us
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
  · intro x hx y hy hxy; subst hxy
    simp only [List.mem_map, List.mem_flatMap] at hx hy
    obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, a', _, h⟩ := hy
    simp at h
  · intro x hx y hy hxy; subst hxy
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
    obtain ⟨c, _, b, _, a, _, rfl⟩ := hy
    rcases hx with ⟨a', _, h⟩ | ⟨b', _, a', _, h⟩ <;> simp at h
theorem mem_tupsRaw (S : ℕ → List (List ℕ)) (U : List ℕ) (As : List (List ℕ)) :
    As ∈ tupsRaw S U ↔ 1 ≤ U.length ∧ U.length ≤ 3 ∧ As.length = U.length ∧
      ∀ p < U.length, As.getD p [] ∈ S (U.getD p 0) := by
  unfold tupsRaw
  by_cases h1 : U.length = 1
  · simp only [h1, if_true, List.mem_map]
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨by omega, by omega, by simp [h1], fun p hp => ?_⟩
      have : p = 0 := by omega
      subst this; simpa using hA
    · rintro ⟨-, -, hl, hp⟩
      match As, hl with
      | [A], _ => exact ⟨A, by simpa using hp 0 (by norm_num), rfl⟩
  by_cases h2 : U.length = 2
  · rw [if_neg h1, if_pos h2, h2]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨A, hA, B, hB, rfl⟩
      refine ⟨by omega, by omega, rfl, fun p hp => ?_⟩
      interval_cases p <;> simpa
    · rintro ⟨-, -, hl, hp⟩
      match As, hl with
      | [A, B], _ => exact ⟨A, by simpa using hp 0 (by norm_num), B, by simpa using hp 1 (by norm_num), rfl⟩
  by_cases h3 : U.length = 3
  · rw [if_neg h1, if_neg h2, if_pos h3, h3]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨A, hA, B, hB, C, hC, rfl⟩
      refine ⟨by omega, by omega, rfl, fun p hp => ?_⟩
      interval_cases p <;> simpa
    · rintro ⟨-, -, hl, hp⟩
      match As, hl with
      | [A, B, C], _ => exact ⟨A, by simpa using hp 0 (by norm_num), B, by simpa using hp 1 (by norm_num),
          C, by simpa using hp 2 (by norm_num), rfl⟩
  · simp only [h1, h2, h3, if_false, List.not_mem_nil, false_iff]
    omega
theorem tupsRaw_nodup (S : ℕ → List (List ℕ)) (hS : ∀ b, (S b).Nodup) (U : List ℕ) :
    (tupsRaw S U).Nodup := by
  unfold tupsRaw
  split_ifs
  · exact (hS _).map (fun a b h => by simpa using h)
  · rw [List.nodup_flatMap]
    refine ⟨fun A _ => (hS _).map (fun a b h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (hS _)
    intro A A' _ _ hne l hl hl'
    simp only [List.mem_map] at hl hl'
    obtain ⟨B, _, rfl⟩ := hl; obtain ⟨B', _, h⟩ := hl'
    simp only [List.cons.injEq] at h
    exact hne h.1.symm
  · rw [List.nodup_flatMap]
    refine ⟨fun A _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun B _ => (hS _).map (fun a b h => by simpa using h), ?_⟩
      refine List.Pairwise.imp_of_mem ?_ (hS _)
      intro B B' _ _ hne l hl hl'
      simp only [List.mem_map] at hl hl'
      obtain ⟨C, _, rfl⟩ := hl; obtain ⟨C', _, h⟩ := hl'
      simp only [List.cons.injEq] at h
      exact hne h.2.1.symm
    · refine List.Pairwise.imp_of_mem ?_ (hS _)
      intro A A' _ _ hne l hl hl'
      simp only [List.mem_map, List.mem_flatMap] at hl hl'
      obtain ⟨B, _, C, _, rfl⟩ := hl; obtain ⟨B', _, C', _, h⟩ := hl'
      simp only [List.cons.injEq] at h
      exact hne h.1.symm
  · exact List.nodup_nil
theorem disjL_iff (a b : List ℕ) : disjL a b = true ↔ ∀ j ∈ a, j ∉ b := by
  simp [disjL]
theorem djT_iff (As : List (List ℕ)) :
    djT As = true ↔ ∀ p < As.length, ∀ p' < As.length, p ≠ p' → ∀ j ∈ As.getD p [], j ∉ As.getD p' [] := by
  simp only [djT, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, disjL_iff]
  constructor
  · intro h p hp p' hp' hne; exact (h p hp p' hp').resolve_left hne
  · intro h p hp p' hp'
    by_cases hpp : p = p'
    · exact Or.inl hpp
    · exact Or.inr (h p hp p' hp' hpp)
end CoordBoundaries.Throughput.SLP
end
section
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β} (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup) (hd : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, List.Pairwise.imp_of_mem ?_ hl⟩
  intro a b ha hb hab y hya hyb
  exact hd a ha b hb hab y hya hyb
variable (x : SIn) (dg : DagF)
theorem mem_keysY (key : Key) : key ∈ keysY x ↔ ∃ j < nX x, ∃ k < lenX x, key = yK j k := by
  simp only [keysY, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, k, hk, rfl⟩; exact ⟨j, hj, k, hk, rfl⟩
  · rintro ⟨j, hj, k, hk, rfl⟩; exact ⟨j, hj, k, hk, rfl⟩
theorem mem_keysT (key : Key) : key ∈ keysT x ↔ ∃ j < nX x, ∃ k < lenX x, key = tK j k := by
  simp only [keysT, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, k, hk, rfl⟩; exact ⟨j, hj, k, hk, rfl⟩
  · rintro ⟨j, hj, k, hk, rfl⟩; exact ⟨j, hj, k, hk, rfl⟩
theorem mem_keysP (key : Key) :
    key ∈ keysP x ↔ ∃ c < ncX x, ∃ k < lenX x, ∃ A ∈ stl x c k, key = pK c k A := by
  simp only [keysP, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, hc, k, hk, A, hA, rfl⟩; exact ⟨c, hc, k, hk, A, hA, rfl⟩
  · rintro ⟨c, hc, k, hk, A, hA, rfl⟩; exact ⟨c, hc, k, hk, A, hA, rfl⟩
theorem mem_arcsK (c k : ℕ) (A : List ℕ) (key : Key) :
    key ∈ arcsK x dg c k A ↔ ∃ e < (dagOf x dg c k A).length,
      key = fK c k A e ((dagOf x dg c k A).getD e (0, 0, none)) := by
  simp only [arcsK, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
theorem mem_keysF (key : Key) :
    key ∈ keysF x dg ↔ ∃ c < ncX x, ∃ k < lenX x, ∃ A ∈ stl x c k, key ∈ arcsK x dg c k A := by
  simp only [keysF, List.mem_flatMap, List.mem_range]
theorem mem_keysPi (key : Key) :
    key ∈ keysPi x ↔ ∃ c < ncX x, ∃ U ∈ Us (lenX x), ∃ As ∈ tupS x c U, key = πK c U As := by
  simp only [keysPi, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, hc, U, hU, As, hAs, rfl⟩; exact ⟨c, hc, U, hU, As, hAs, rfl⟩
  · rintro ⟨c, hc, U, hU, As, hAs, rfl⟩; exact ⟨c, hc, U, hU, As, hAs, rfl⟩
theorem mem_keys (key : Key) : key ∈ keys x dg ↔
    key ∈ keysY x ∨ key ∈ keysT x ∨ key ∈ keysP x ∨ key ∈ keysF x dg ∨ key ∈ keysPi x := by
  simp only [keys, List.mem_append]; tauto
theorem tag_Y (key : Key) (h : key ∈ keysY x) : key.1 = 0 := by
  obtain ⟨j, -, k, -, rfl⟩ := (mem_keysY x key).1 h; rfl
theorem tag_T (key : Key) (h : key ∈ keysT x) : key.1 = 1 := by
  obtain ⟨j, -, k, -, rfl⟩ := (mem_keysT x key).1 h; rfl
theorem tag_P (key : Key) (h : key ∈ keysP x) : key.1 = 2 := by
  obtain ⟨c, -, k, -, A, -, rfl⟩ := (mem_keysP x key).1 h; rfl
theorem tag_F (key : Key) (h : key ∈ keysF x dg) : key.1 = 3 := by
  obtain ⟨c, -, k, -, A, -, h⟩ := (mem_keysF x dg key).1 h
  obtain ⟨e, -, rfl⟩ := (mem_arcsK x dg c k A key).1 h; rfl
theorem tag_Pi (key : Key) (h : key ∈ keysPi x) : key.1 = 4 := by
  obtain ⟨c, -, U, -, As, -, rfl⟩ := (mem_keysPi x key).1 h; rfl
theorem tupS_nodup (c : ℕ) (U : List ℕ) : (tupS x c U).Nodup :=
  (tupsRaw_nodup _ (fun b => stl_nodup x c b) U).filter _
theorem keys_nodup : (keys x dg).Nodup := by
  have hY : (keysY x).Nodup := by
    unfold keysY
    refine nodup_flatMap_of List.nodup_range (fun j _ => List.nodup_range.map (fun a b h => by
      simp [yK] at h; exact h)) ?_
    intro j _ j' _ hne y hy hy'
    simp only [List.mem_map] at hy hy'
    obtain ⟨k, _, rfl⟩ := hy; obtain ⟨k', _, h⟩ := hy'
    simp [yK] at h; exact hne h.1.symm
  have hT : (keysT x).Nodup := by
    unfold keysT
    refine nodup_flatMap_of List.nodup_range (fun j _ => List.nodup_range.map (fun a b h => by
      simp [tK] at h; exact h)) ?_
    intro j _ j' _ hne y hy hy'
    simp only [List.mem_map] at hy hy'
    obtain ⟨k, _, rfl⟩ := hy; obtain ⟨k', _, h⟩ := hy'
    simp [tK] at h; exact hne h.1.symm
  have hP : (keysP x).Nodup := by
    unfold keysP
    refine nodup_flatMap_of List.nodup_range (fun c _ => ?_) ?_
    · refine nodup_flatMap_of List.nodup_range (fun k _ => (stl_nodup x c k).map (fun a b h => by
        simp [pK] at h; exact h)) ?_
      intro k _ k' _ hne y hy hy'
      simp only [List.mem_map] at hy hy'
      obtain ⟨A, _, rfl⟩ := hy; obtain ⟨A', _, h⟩ := hy'
      simp [pK] at h; exact hne h.1.symm
    · intro c _ c' _ hne y hy hy'
      simp only [List.mem_flatMap, List.mem_map] at hy hy'
      obtain ⟨k, _, A, _, rfl⟩ := hy; obtain ⟨k', _, A', _, h⟩ := hy'
      simp [pK] at h; exact hne h.1.1.symm
  have hA : ∀ c k A, (arcsK x dg c k A).Nodup := by
    intro c k A
    unfold arcsK
    exact List.nodup_range.map (fun a b h => by simp [fK] at h; exact h.1)
  have hF : (keysF x dg).Nodup := by
    unfold keysF
    refine nodup_flatMap_of List.nodup_range (fun c _ => ?_) ?_
    · refine nodup_flatMap_of List.nodup_range (fun k _ => ?_) ?_
      · refine nodup_flatMap_of (stl_nodup x c k) (fun A _ => hA c k A) ?_
        intro A _ A' _ hne y hy hy'
        obtain ⟨e, _, rfl⟩ := (mem_arcsK x dg c k A y).1 hy
        obtain ⟨e', _, h⟩ := (mem_arcsK x dg c k A' _).1 hy'
        simp [fK] at h; exact hne h.2
      · intro k _ k' _ hne y hy hy'
        simp only [List.mem_flatMap] at hy hy'
        obtain ⟨A, _, hy⟩ := hy; obtain ⟨A', _, hy'⟩ := hy'
        obtain ⟨e, _, rfl⟩ := (mem_arcsK x dg c k A y).1 hy
        obtain ⟨e', _, h⟩ := (mem_arcsK x dg c k' A' _).1 hy'
        exact hne (by simp [fK] at h; omega)
    · intro c _ c' _ hne y hy hy'
      simp only [List.mem_flatMap] at hy hy'
      obtain ⟨k, _, A, _, hy⟩ := hy; obtain ⟨k', _, A', _, hy'⟩ := hy'
      obtain ⟨e, _, rfl⟩ := (mem_arcsK x dg c k A y).1 hy
      obtain ⟨e', _, h⟩ := (mem_arcsK x dg c' k' A' _).1 hy'
      exact hne (by simp [fK] at h; omega)
  have hPi : (keysPi x).Nodup := by
    unfold keysPi
    refine nodup_flatMap_of List.nodup_range (fun c _ => ?_) ?_
    · refine nodup_flatMap_of (Us_nodup _) (fun U _ => (tupS_nodup x c U).map (fun a b h => by
        simp [πK] at h; exact h)) ?_
      intro U _ U' _ hne y hy hy'
      simp only [List.mem_map] at hy hy'
      obtain ⟨As, _, rfl⟩ := hy; obtain ⟨As', _, h⟩ := hy'
      simp [πK] at h; exact hne h.1.symm
    · intro c _ c' _ hne y hy hy'
      simp only [List.mem_flatMap, List.mem_map] at hy hy'
      obtain ⟨U, _, As, _, rfl⟩ := hy; obtain ⟨U', _, As', _, h⟩ := hy'
      simp [πK] at h; exact hne h.1.1.symm
  unfold keys
  have dj : ∀ (l1 l2 : List Key) (t1 t2 : ℕ), t1 ≠ t2 → (∀ k ∈ l1, k.1 = t1) → (∀ k ∈ l2, k.1 = t2) →
      ∀ a ∈ l1, ∀ b ∈ l2, a ≠ b := by
    intro l1 l2 t1 t2 ht h1 h2 a ha b hb hab
    subst hab; exact ht ((h1 a ha).symm.trans (h2 a hb))
  have tY := tag_Y x; have tT := tag_T x; have tP := tag_P x; have tF := tag_F x dg; have tPi := tag_Pi x
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2
    ⟨hY, hT, dj _ _ 0 1 (by norm_num) tY tT⟩, hP, ?_⟩, hF, ?_⟩, hPi, ?_⟩
  · intro a ha b hb
    rcases List.mem_append.1 ha with ha | ha
    · exact dj _ _ 0 2 (by norm_num) tY tP a ha b hb
    · exact dj _ _ 1 2 (by norm_num) tT tP a ha b hb
  · intro a ha b hb
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact dj _ _ 0 3 (by norm_num) tY tF a ha b hb
      · exact dj _ _ 1 3 (by norm_num) tT tF a ha b hb
    · exact dj _ _ 2 3 (by norm_num) tP tF a ha b hb
  · intro a ha b hb
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · rcases List.mem_append.1 ha with ha | ha
        · exact dj _ _ 0 4 (by norm_num) tY tPi a ha b hb
        · exact dj _ _ 1 4 (by norm_num) tT tPi a ha b hb
      · exact dj _ _ 2 4 (by norm_num) tP tPi a ha b hb
    · exact dj _ _ 3 4 (by norm_num) tF tPi a ha b hb
end CoordBoundaries.Throughput.SLP
end
section
open Classical Matrix
namespace CoordBoundaries.Throughput.SLP
section Rat
theorem rat_of_real {m nv : ℕ} (M : Fin m → Fin nv → ℚ) (r : Fin m → ℚ) (z : Fin nv → ℝ)
    (hz0 : ∀ j, 0 ≤ z j) (hz : ∀ i, ∑ j, (M i j : ℝ) * z j ≤ (r i : ℝ)) :
    ∃ q : Fin nv → ℚ, (∀ j, 0 ≤ q j) ∧ ∀ i, ∑ j, M i j * q j ≤ r i := by
  let A : Matrix (Fin m ⊕ Fin nv) (Fin nv) ℚ := fun i j =>
    match i with
    | Sum.inl i => M i j
    | Sum.inr i => if j = i then -1 else 0
  let b : Fin m ⊕ Fin nv → ℚ := fun i =>
    match i with
    | Sum.inl i => r i
    | Sum.inr _ => 0
  let B : ℕ := 1 + ∑ i, ∑ j, ((A i j).num.natAbs + (A i j).den) + ∑ i, ((b i).num.natAbs + (b i).den)
  have hB : 1 ≤ B := by omega
  have hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B := by
    intro i j
    have h1 : (A i j).num.natAbs + (A i j).den ≤ ∑ j, ((A i j).num.natAbs + (A i j).den) :=
      Finset.single_le_sum (f := fun j => (A i j).num.natAbs + (A i j).den) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j, ((A i j).num.natAbs + (A i j).den) ≤ ∑ i, ∑ j, ((A i j).num.natAbs + (A i j).den) :=
      Finset.single_le_sum (f := fun i => ∑ j, ((A i j).num.natAbs + (A i j).den))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    constructor <;> omega
  have hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B := by
    intro i
    have h1 : (b i).num.natAbs + (b i).den ≤ ∑ i, ((b i).num.natAbs + (b i).den) :=
      Finset.single_le_sum (f := fun i => (b i).num.natAbs + (b i).den) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    constructor <;> omega
  have hne : ∃ x : Fin nv → ℝ, (A.map (fun z : ℚ => (z : ℝ))) *ᵥ x ≤ fun i => (b i : ℝ) := by
    refine ⟨z, fun i => ?_⟩
    rcases i with i | i
    · show ∑ j, ((A (Sum.inl i) j : ℚ) : ℝ) * z j ≤ ((b (Sum.inl i) : ℚ) : ℝ)
      exact hz i
    · show ∑ j, ((A (Sum.inr i) j : ℚ) : ℝ) * z j ≤ ((b (Sum.inr i) : ℚ) : ℝ)
      have : ∑ x : Fin nv, ((A (Sum.inr i) x : ℚ) : ℝ) * z x = - z i := by
        rw [Finset.sum_eq_single i]
        · simp [A]
        · intro j _ hj; simp [A, hj]
        · simp
      rw [this]; simpa [b] using hz0 i
  obtain ⟨q, hq, -⟩ := OAI.Optimization.LinearProgramming.Compression.exists_small_rat_feasible
    (K := ℝ) A b hB hA hb hne
  refine ⟨q, fun j => ?_, fun i => ?_⟩
  · have := hq (Sum.inr j)
    simp only [Matrix.mulVec, dotProduct, A, b] at this
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)] at this
    simpa using this
  · have := hq (Sum.inl i)
    simpa [Matrix.mulVec, dotProduct, A, b] using this
end Rat
section Lists
theorem getD_cast (l : List ℤ) (j : ℕ) :
    (l.map (fun z : ℤ => (z : ℚ))).getD j 0 = ((l.getD j 0 : ℤ) : ℚ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp
theorem dot_ofFn {nv : ℕ} (l : List ℚ) (hl : l.length = nv) (q : Fin nv → ℚ) :
    LPS.dot l (List.ofFn q) = ∑ j : Fin nv, l.getD j 0 * q j := by
  subst hl
  unfold LPS.dot
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, ih (fun j => q j.succ)]
    rw [show ∑ j : Fin (a :: l).length, (a :: l).getD ↑j 0 * q j =
      ∑ j : Fin (l.length + 1), (a :: l).getD ↑j 0 * q j from rfl, Fin.sum_univ_succ]
    simp
theorem dot_eq_sum {nv : ℕ} (l x : List ℚ) (hl : l.length = nv) (hx : x.length = nv) :
    LPS.dot l x = ∑ j : Fin nv, l.getD j 0 * x.getD j 0 := by
  have : x = List.ofFn (fun j : Fin nv => x.getD j 0) := by
    apply List.ext_getElem (by simp [hx])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  rw [this, dot_ofFn l hl]
  simp
def RFeas (A : List (List ℤ)) (b : List ℤ) (nv : ℕ) (z : Fin nv → ℝ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ ∀ i (hi : i < A.length),
    ∑ j : Fin nv, (((A[i]).getD j 0 : ℤ) : ℝ) * z j ≤ ((b.getD i 0 : ℤ) : ℝ)
theorem feas_of_rfeas (A : List (List ℤ)) (b : List ℤ) (nv : ℕ) (hA : ∀ row ∈ A, row.length = nv)
    (z : Fin nv → ℝ) (hz : RFeas A b nv z) : ∃ x, LPS.Feas A b nv x := by
  obtain ⟨q, hq0, hq⟩ := rat_of_real (m := A.length) (fun i j => (((A[i]).getD j 0 : ℤ) : ℚ))
    (fun i => ((b.getD i 0 : ℤ) : ℚ)) z hz.1 (fun i => by
      have := hz.2 i i.2
      simpa using this)
  refine ⟨List.ofFn q, by simp, fun v hv => ?_, fun i hi => ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
    exact hq0 j
  · rw [dot_ofFn _ (by simpa using hA _ (List.getElem_mem hi))]
    have := hq ⟨i, hi⟩
    simp only [getD_cast]
    simpa using this
theorem opt_real (A : List (List ℤ)) (b c : List ℤ) (hA : ∀ row ∈ A, row.length = c.length)
    (x : List ℚ) (hx : LPS.Feas A b c.length x)
    (hopt : ∀ x', LPS.Feas A b c.length x' →
      LPS.dot (c.map (fun z : ℤ => (z : ℚ))) x' ≤ LPS.dot (c.map (fun z : ℤ => (z : ℚ))) x)
    (z : Fin c.length → ℝ) (hz : RFeas A b c.length z) :
    ∑ j : Fin c.length, ((c.getD j 0 : ℤ) : ℝ) * z j ≤ ((LPS.dot (c.map (fun z : ℤ => (z : ℚ))) x : ℚ) : ℝ) := by
  by_contra hcon
  push Not at hcon
  set v : ℚ := LPS.dot (c.map (fun z : ℤ => (z : ℚ))) x
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn hcon
  let M : Fin (A.length + 1) → Fin c.length → ℚ := fun i j =>
    if h : (i : ℕ) < A.length then (((A[i]'h).getD j 0 : ℤ) : ℚ) else -((c.getD j 0 : ℤ) : ℚ)
  let r : Fin (A.length + 1) → ℚ := fun i =>
    if (i : ℕ) < A.length then ((b.getD i 0 : ℤ) : ℚ) else -ε
  obtain ⟨q, hq0, hq⟩ := rat_of_real M r z hz.1 (fun i => by
    by_cases h : (i : ℕ) < A.length
    · have := hz.2 i h
      simpa [M, r, h] using this
    · simp only [M, r, h, dif_neg, if_neg, not_false_eq_true]
      push_cast
      simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      exact hε2.le)
  have hfe : LPS.Feas A b c.length (List.ofFn q) := by
    refine ⟨by simp, fun v hv => ?_, fun i hi => ?_⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv; exact hq0 j
    · rw [dot_ofFn _ (by simpa using hA _ (List.getElem_mem hi))]
      have := hq ⟨i, by omega⟩
      simp only [getD_cast]
      simpa [M, r, hi] using this
  have h1 := hopt _ hfe
  rw [dot_ofFn _ (by simp)] at h1
  have h2 := hq ⟨A.length, by omega⟩
  simp only [M, r, lt_irrefl, dif_neg, if_neg, not_false_eq_true, neg_mul, Finset.sum_neg_distrib,
    neg_le_neg_iff] at h2
  have h3 : ε ≤ v := by
    refine le_trans h2 (le_trans (le_of_eq ?_) h1)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [getD_cast]
  have : (ε : ℝ) ≤ (v : ℝ) := by exact_mod_cast h3
  linarith
end Lists
section Keys
variable {κ : Type} [DecidableEq κ]
def valQ (ks : List κ) (x : List ℚ) (k : κ) : ℚ := ((ks.zip x).lookup k).getD 0
theorem lookup_cons_self {β : Type} (k : κ) (b : β) (l : List (κ × β)) :
    ((k, b) :: l).lookup k = some b := by
  simp [List.lookup]
theorem lookup_cons_ne {β : Type} {k k' : κ} (b : β) (l : List (κ × β)) (h : k ≠ k') :
    ((k', b) :: l).lookup k = l.lookup k := by
  have : (k == k') = false := by simpa using h
  simp [List.lookup, this]
theorem lookup_zip_notMem {β : Type} (ks : List κ) (x : List β) (k : κ) (h : k ∉ ks) :
    (ks.zip x).lookup k = none := by
  induction ks generalizing x with
  | nil => simp
  | cons k0 ks ih =>
    cases x with
    | nil => simp
    | cons x0 xs =>
      simp only [List.zip_cons_cons]
      rw [lookup_cons_ne _ _ (fun h' => h (by rw [h']; exact List.mem_cons_self))]
      exact ih xs (fun h' => h (List.mem_cons_of_mem _ h'))
theorem lookup_zip_getElem {β : Type} (ks : List κ) (hks : ks.Nodup) (x : List β)
    (hx : x.length = ks.length) (i : ℕ) (hi : i < ks.length) :
    (ks.zip x).lookup ks[i] = x[i]? := by
  induction ks generalizing x i with
  | nil => simp at hi
  | cons k0 ks ih =>
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      simp only [List.zip_cons_cons]
      cases i with
      | zero => simp [lookup_cons_self]
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
        have hi' : i < ks.length := by simpa using hi
        have hne : ks[i] ≠ k0 := by
          intro h; rw [List.nodup_cons] at hks; exact hks.1 (h ▸ List.getElem_mem _)
        rw [lookup_cons_ne _ _ hne]
        exact ih (List.nodup_cons.1 hks).2 xs (by simpa using hx) i (by simpa using hi)
theorem dot_keys (ks : List κ) (hks : ks.Nodup) (x : List ℚ) (hx : x.length = ks.length)
    (coef : κ → ℤ) :
    LPS.dot ((ks.map coef).map (fun z : ℤ => (z : ℚ))) x =
      ∑ k ∈ ks.toFinset, (coef k : ℚ) * valQ ks x k := by
  induction ks generalizing x with
  | nil => simp [LPS.dot]
  | cons k0 ks ih =>
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      have hk0 : k0 ∉ ks := (List.nodup_cons.1 hks).1
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hk0)]
      have h1 : LPS.dot ((List.map coef (k0 :: ks)).map (fun z : ℤ => (z : ℚ))) (x0 :: xs) =
          (coef k0 : ℚ) * x0 + LPS.dot ((ks.map coef).map (fun z : ℤ => (z : ℚ))) xs := by
        simp [LPS.dot]
      rw [h1, ih (List.nodup_cons.1 hks).2 xs (by simpa using hx)]
      congr 1
      · simp [valQ, lookup_cons_self]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hne : k ≠ k0 := fun h => hk0 (h ▸ List.mem_toFinset.1 hk)
        simp only [valQ, List.zip_cons_cons, lookup_cons_ne _ _ hne]
theorem lookup_snd_mem {β : Type} : ∀ (l : List (κ × β)) (k : κ) (b : β), l.lookup k = some b →
    ∃ a, (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a, c) :: l, k, b, h => by
    by_cases hk : k = a
    · subst hk; rw [lookup_cons_self] at h; cases h; exact ⟨k, by simp⟩
    · rw [lookup_cons_ne _ _ hk] at h
      obtain ⟨a', ha'⟩ := lookup_snd_mem l k b h
      exact ⟨a', List.mem_cons_of_mem _ ha'⟩
theorem valQ_nonneg (ks : List κ) (x : List ℚ) (hx : ∀ v ∈ x, 0 ≤ v) (k : κ) : 0 ≤ valQ ks x k := by
  unfold valQ
  cases h : (ks.zip x).lookup k with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    obtain ⟨a, ha⟩ := lookup_snd_mem _ _ _ h
    exact hx v (List.of_mem_zip ha).2
theorem sum_supp {R : Type} [AddCommMonoid R] (ks S : List κ) (hS : ∀ s ∈ S, s ∈ ks) (hSn : S.Nodup)
    (g : κ → R) (hg : ∀ k ∈ ks, k ∉ S → g k = 0) :
    ∑ k ∈ ks.toFinset, g k = (S.map g).sum := by
  rw [← List.sum_toFinset g hSn]
  symm
  apply Finset.sum_subset
  · intro s hs; exact List.mem_toFinset.2 (hS s (List.mem_toFinset.1 hs))
  · intro k hk hk'
    exact hg k (List.mem_toFinset.1 hk) (fun h => hk' (List.mem_toFinset.2 h))
end Keys
end CoordBoundaries.Throughput.SLP
end
section
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem lsum_supp {R : Type} [AddCommMonoid R] (ks S : List Key) (hks : ks.Nodup) (hS : ∀ s ∈ S, s ∈ ks)
    (hSn : S.Nodup) (g : Key → R) (hg : ∀ k ∈ ks, k ∉ S → g k = 0) : (ks.map g).sum = (S.map g).sum := by
  rw [← List.sum_toFinset g hks]
  exact sum_supp ks S hS hSn g hg
theorem lsum_flatMap {α β : Type} {M : Type} [AddCommMonoid M] (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem lsum_neg {α : Type} {M : Type} [AddCommGroup M] (l : List α) (f : α → M) :
    (l.map fun a => -f a).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; abel
variable (x : SIn) (dg : DagF) {R : Type} [CommRing R] (V : Key → R)
def RS (cf : Key → ℤ) : R := ((keys x dg).map (fun key => (cf key : R) * V key)).sum
theorem keys_cases (key : Key) (h : key ∈ keys x dg) :
    (∃ j < nX x, ∃ k < lenX x, key = yK j k) ∨ (∃ j < nX x, ∃ k < lenX x, key = tK j k) ∨
    (∃ c < ncX x, ∃ k < lenX x, ∃ A ∈ stl x c k, key = pK c k A) ∨
    (∃ c < ncX x, ∃ k < lenX x, ∃ A ∈ stl x c k, ∃ e < (dagOf x dg c k A).length,
      key = fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) ∨
    (∃ c < ncX x, ∃ U ∈ Us (lenX x), ∃ As ∈ tupS x c U, key = πK c U As) := by
  rcases (mem_keys x dg key).1 h with h | h | h | h | h
  · exact Or.inl ((mem_keysY x key).1 h)
  · exact Or.inr (Or.inl ((mem_keysT x key).1 h))
  · exact Or.inr (Or.inr (Or.inl ((mem_keysP x key).1 h)))
  · obtain ⟨c, hc, k, hk, A, hA, h⟩ := (mem_keysF x dg key).1 h
    obtain ⟨e, he, rfl⟩ := (mem_arcsK x dg c k A key).1 h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, k, hk, A, hA, e, he, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((mem_keysPi x key).1 h))))
theorem yK_mem {j k : ℕ} (hj : j < nX x) (hk : k < lenX x) : yK j k ∈ keys x dg :=
  (mem_keys x dg _).2 (Or.inl ((mem_keysY x _).2 ⟨j, hj, k, hk, rfl⟩))
theorem tK_mem {j k : ℕ} (hj : j < nX x) (hk : k < lenX x) : tK j k ∈ keys x dg :=
  (mem_keys x dg _).2 (Or.inr (Or.inl ((mem_keysT x _).2 ⟨j, hj, k, hk, rfl⟩)))
theorem pK_mem {c k : ℕ} {A : List ℕ} (hc : c < ncX x) (hk : k < lenX x) (hA : A ∈ stl x c k) :
    pK c k A ∈ keys x dg :=
  (mem_keys x dg _).2 (Or.inr (Or.inr (Or.inl ((mem_keysP x _).2 ⟨c, hc, k, hk, A, hA, rfl⟩))))
theorem arc_mem {c k : ℕ} {A : List ℕ} (hc : c < ncX x) (hk : k < lenX x) (hA : A ∈ stl x c k)
    (key : Key) (h : key ∈ arcsK x dg c k A) : key ∈ keys x dg :=
  (mem_keys x dg _).2 (Or.inr (Or.inr (Or.inr (Or.inl ((mem_keysF x dg _).2 ⟨c, hc, k, hk, A, hA, h⟩)))))
theorem πK_mem {c : ℕ} {U : List ℕ} {As : List (List ℕ)} (hc : c < ncX x) (hU : U ∈ Us (lenX x))
    (hAs : As ∈ tupS x c U) : πK c U As ∈ keys x dg :=
  (mem_keys x dg _).2 (Or.inr (Or.inr (Or.inr (Or.inr ((mem_keysPi x _).2 ⟨c, hc, U, hU, As, hAs, rfl⟩)))))
theorem arcsK_nodup (c k : ℕ) (A : List ℕ) : (arcsK x dg c k A).Nodup := by
  unfold arcsK
  exact List.nodup_range.map (fun a b h => by simp [fK] at h; exact h.1)
theorem RS_job {j : ℕ} (hj : j < nX x) :
    RS x dg V (cJob j) = ((List.range (lenX x)).map (fun k => V (yK j k))).sum := by
  unfold RS
  rw [lsum_supp _ ((List.range (lenX x)).map (yK j)) (keys_nodup x dg)
    (fun s hs => by obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs; exact yK_mem x dg hj (List.mem_range.1 hk))
    (List.nodup_range.map (fun a b h => by simp [yK] at h; exact h))]
  · rw [List.map_map]; congr 1; apply List.map_congr_left; intro k _; simp [cJob, yK]
  · intro key hkey hS
    rcases keys_cases x dg key hkey with ⟨j', _, k, hk, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · by_cases hjj : j' = j
      · subst hjj; exact absurd (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩) hS
      · simp [cJob, yK, hjj]
    all_goals simp [cJob, tK, pK, fK, πK]
theorem RS_den : RS x dg V cDen =
    -((List.range (nX x)).map (fun j => ((List.range (lenX x)).map (fun k => V (yK j k))).sum)).sum := by
  unfold RS
  rw [lsum_supp _ (keysY x) (keys_nodup x dg)
    (fun s hs => (mem_keys x dg s).2 (Or.inl hs))
    ((List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1
      (keys_nodup x dg)).1).1).1).1)]
  · unfold keysY
    rw [lsum_flatMap, ← lsum_neg]
    congr 1; apply List.map_congr_left; intro j _
    rw [List.map_map, ← lsum_neg]; congr 1; apply List.map_congr_left; intro k _
    simp [cDen, yK]
  · intro key hkey hS
    rcases keys_cases x dg key hkey with ⟨j', hj, k, hk, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact absurd ((mem_keysY x _).2 ⟨j', hj, k, hk, rfl⟩) hS
    all_goals simp [cDen, tK, pK, fK, πK]
theorem RS_epi {j k : ℕ} (hj : j < nX x) (hk : k < lenX x) (l h : ℕ) :
    RS x dg V (cEpi (j, k, l, h)) = 2 * (l : R) * h * V (yK j k) - (h : R) ^ 2 * V (tK j k) := by
  unfold RS
  rw [lsum_supp _ [yK j k, tK j k] (keys_nodup x dg)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact yK_mem x dg hj hk
      · exact tK_mem x dg hj hk)
    (by simp [yK, tK])]
  · simp [cEpi, yK, tK]; ring
  · intro key _ hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    simp [cEpi, hS.1, hS.2]
theorem RS_norm {c k : ℕ} (hc : c < ncX x) (hk : k < lenX x) (s : ℤ) :
    RS x dg V (cNorm (s, c, k)) = (s : R) * ((stl x c k).map (fun A => V (pK c k A))).sum := by
  unfold RS
  rw [lsum_supp _ ((stl x c k).map (pK c k)) (keys_nodup x dg)
    (fun t ht => by obtain ⟨A, hA, rfl⟩ := List.mem_map.1 ht; exact pK_mem x dg hc hk hA)
    ((stl_nodup x c k).map (fun a b h => by simp [pK] at h; exact h))]
  · rw [List.map_map, ← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro A _
    simp [cNorm, pK]
  · intro key hkey hS
    rcases keys_cases x dg key hkey with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨c', _, k', _, A, hA, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [cNorm, yK]
    · simp [cNorm, tK]
    · by_cases hck : c' = c ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := hck; exact absurd (List.mem_map.2 ⟨A, hA, rfl⟩) hS
      · simp only [cNorm, pK, List.cons.injEq, and_true, true_and]
        rw [if_neg hck]; simp
    · simp [cNorm, fK]
    · simp [cNorm, πK]
def arcsCK (c k : ℕ) : List Key := (stl x c k).flatMap (arcsK x dg c k)
theorem arcsCK_nodup (c k : ℕ) : (arcsCK x dg c k).Nodup := by
  unfold arcsCK
  refine nodup_flatMap_of (stl_nodup x c k) (fun A _ => arcsK_nodup x dg c k A) ?_
  intro A _ A' _ hne y hy hy'
  obtain ⟨e, _, rfl⟩ := (mem_arcsK x dg c k A y).1 hy
  obtain ⟨e', _, h⟩ := (mem_arcsK x dg c k A' _).1 hy'
  simp [fK] at h; exact hne h.2
theorem isArc_fK (c k c' k' e : ℕ) (A : List ℕ) (a : Arc) :
    isArc c k (fK c' k' A e a) = true ↔ c' = c ∧ k' = k := by
  simp [isArc, fK]
theorem RS_lab {c j k : ℕ} (hc : c < ncX x) (hj : j < nX x) (hk : k < lenX x) (s : ℤ) :
    RS x dg V (cLab (s, c, j, k)) = (s : R) * (((arcsCK x dg c k).map (fun key =>
      (if key.2.1.getD 5 0 = j + 1 then (1 : R) else 0) * V key)).sum - V (yK j k)) := by
  unfold RS
  rw [lsum_supp _ (arcsCK x dg c k ++ [yK j k]) (keys_nodup x dg)
    (fun t ht => by
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨A, hA, ht⟩ := List.mem_flatMap.1 ht
        exact arc_mem x dg hc hk hA t ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; exact yK_mem x dg hj hk)
    (by
      refine List.nodup_append.2 ⟨arcsCK_nodup x dg c k, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; subst hab
      obtain ⟨A, _, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨e, _, h⟩ := (mem_arcsK x dg c k A _).1 ha
      simp [fK, yK] at h)]
  · have e1 : ((arcsCK x dg c k).map (fun key => (cLab (s, c, j, k) key : R) * V key)).sum =
        (s : R) * ((arcsCK x dg c k).map (fun key =>
          (if key.2.1.getD 5 0 = j + 1 then (1 : R) else 0) * V key)).sum := by
      rw [← List.sum_map_mul_left]; congr 1
      apply List.map_congr_left; intro key hkey
      obtain ⟨A, _, hkey⟩ := List.mem_flatMap.1 hkey
      obtain ⟨e, _, rfl⟩ := (mem_arcsK x dg c k A _).1 hkey
      have h1 : fK c k A e ((dagOf x dg c k A).getD e (0, 0, none)) ≠ yK j k := by simp [fK, yK]
      simp only [cLab, isArc_fK, true_and, h1, if_false, sub_zero]
      push_cast; ring
    have e2 : (cLab (s, c, j, k) (yK j k) : R) * V (yK j k) = -(s : R) * V (yK j k) := by
      simp [cLab, isArc, yK]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, e1, e2]; ring
  · intro key hkey hS
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    rcases keys_cases x dg key hkey with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨c', _, k', _, A, hA, e, he, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp only [cLab, hS.2, if_false]; simp [isArc, yK]
    · simp [cLab, isArc, tK, yK]
    · simp [cLab, isArc, pK, yK]
    · have hck : ¬ (c' = c ∧ k' = k) := by
        rintro ⟨rfl, rfl⟩
        exact hS.1 (List.mem_flatMap.2 ⟨A, hA, (mem_arcsK x dg c' k' A _).2 ⟨e, he, rfl⟩⟩)
      have h1 : fK c' k' A e ((dagOf x dg c' k' A).getD e (0, 0, none)) ≠ yK j k := by simp [fK, yK]
      simp only [cLab, h1, if_false, sub_zero]
      rw [if_neg (by rw [isArc_fK]; tauto)]; simp
    · simp [cLab, isArc, πK, yK]
theorem RS_root {c k : ℕ} (hc : c < ncX x) (hk : k < lenX x) {A : List ℕ} (hA : A ∈ stl x c k) (s : ℤ) :
    RS x dg V (cRoot (s, c, k, A)) = (s : R) * (V (pK c k A) - ((arcsK x dg c k A).map (fun key =>
      (if key.2.1.getD 3 0 = 0 then (1 : R) else 0) * V key)).sum) := by
  unfold RS
  rw [lsum_supp _ (pK c k A :: arcsK x dg c k A) (keys_nodup x dg)
    (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact pK_mem x dg hc hk hA
      · exact arc_mem x dg hc hk hA t ht)
    (by
      refine List.nodup_cons.2 ⟨fun h => ?_, arcsK_nodup x dg c k A⟩
      obtain ⟨e, _, h⟩ := (mem_arcsK x dg c k A _).1 h
      simp [fK, pK] at h)]
  · have e1 : ((arcsK x dg c k A).map (fun key => (cRoot (s, c, k, A) key : R) * V key)).sum =
        -((s : R) * ((arcsK x dg c k A).map (fun key =>
          (if key.2.1.getD 3 0 = 0 then (1 : R) else 0) * V key)).sum) := by
      rw [← List.sum_map_mul_left, ← lsum_neg]; congr 1
      apply List.map_congr_left; intro key hkey
      obtain ⟨e, _, rfl⟩ := (mem_arcsK x dg c k A _).1 hkey
      have h1 : fK c k A e ((dagOf x dg c k A).getD e (0, 0, none)) ≠ pK c k A := by simp [fK, pK]
      have h2 : (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))).2.2 = [A] := rfl
      simp only [cRoot, h1, if_false, isArc_fK, true_and, h2, and_true, zero_sub]
      push_cast; ring
    have e2 : (cRoot (s, c, k, A) (pK c k A) : R) * V (pK c k A) = (s : R) * V (pK c k A) := by
      simp [cRoot, pK, isArc]
    rw [List.map_cons, List.sum_cons, e1, e2]; ring
  · intro key hkey hS
    simp only [List.mem_cons, not_or] at hS
    rcases keys_cases x dg key hkey with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨c', _, k', _, A', hA', e, he, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [cRoot, isArc, yK, pK]
    · simp [cRoot, isArc, tK, pK]
    · simp only [cRoot, hS.1, if_false]; simp [isArc, pK]
    · have hn : ¬ (c' = c ∧ k' = k ∧ A' = A) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact hS.2 ((mem_arcsK x dg c' k' A' _).2 ⟨e, he, rfl⟩)
      have h1 : fK c' k' A' e ((dagOf x dg c' k' A').getD e (0, 0, none)) ≠ pK c k A := by simp [fK, pK]
      simp only [cRoot, h1, if_false, zero_sub]
      rw [if_neg]
      · simp
      · rw [isArc_fK]; simp only [fK, List.cons.injEq, and_true]; tauto
    · simp [cRoot, isArc, πK, pK]
theorem RS_cons {c k : ℕ} (hc : c < ncX x) (hk : k < lenX x) {A : List ℕ} (hA : A ∈ stl x c k) (v : ℕ)
    (s : ℤ) :
    RS x dg V (cCons (s, c, k, A, v)) = (s : R) * ((arcsK x dg c k A).map (fun key =>
      ((if key.2.1.getD 4 0 = v then (1 : R) else 0) - (if key.2.1.getD 3 0 = v then 1 else 0)) * V key)).sum := by
  unfold RS
  rw [lsum_supp _ (arcsK x dg c k A) (keys_nodup x dg) (fun t ht => arc_mem x dg hc hk hA t ht)
    (arcsK_nodup x dg c k A)]
  · rw [← List.sum_map_mul_left]; congr 1
    apply List.map_congr_left; intro key hkey
    obtain ⟨e, _, rfl⟩ := (mem_arcsK x dg c k A _).1 hkey
    have h2 : (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))).2.2 = [A] := rfl
    simp only [cCons, isArc_fK, true_and, h2, and_self, if_true]
    push_cast; ring
  · intro key hkey hS
    rcases keys_cases x dg key hkey with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨c', _, k', _, A', hA', e, he, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [cCons, isArc, yK]
    · simp [cCons, isArc, tK]
    · simp [cCons, isArc, pK]
    · have hn : ¬ (c' = c ∧ k' = k ∧ A' = A) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact hS ((mem_arcsK x dg c' k' A' _).2 ⟨e, he, rfl⟩)
      simp only [cCons]
      rw [if_neg]
      · simp
      · rw [isArc_fK]; simp only [fK, List.cons.injEq, and_true]; tauto
    · simp [cCons, isArc, πK]
theorem RS_PN {c : ℕ} (hc : c < ncX x) {U : List ℕ} (hU : U ∈ Us (lenX x)) (s : ℤ) :
    RS x dg V (cPN (s, c, U)) = (s : R) * ((tupS x c U).map (fun As => V (πK c U As))).sum := by
  unfold RS
  rw [lsum_supp _ ((tupS x c U).map (πK c U)) (keys_nodup x dg)
    (fun t ht => by obtain ⟨As, hAs, rfl⟩ := List.mem_map.1 ht; exact πK_mem x dg hc hU hAs)
    ((tupS_nodup x c U).map (fun a b h => by simp [πK] at h; exact h))]
  · rw [List.map_map, ← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro As _
    simp [cPN, πK]
  · intro key hkey hS
    rcases keys_cases x dg key hkey with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨c', _, U', _, As, hAs, rfl⟩
    · simp [cPN, yK]
    · simp [cPN, tK]
    · simp [cPN, pK]
    · simp [cPN, fK]
    · by_cases hcu : c' = c ∧ U' = U
      · obtain ⟨rfl, rfl⟩ := hcu; exact absurd (List.mem_map.2 ⟨As, hAs, rfl⟩) hS
      · simp only [cPN, πK, List.cons.injEq, true_and]
        rw [if_neg hcu]; simp
theorem RS_PM {c : ℕ} (hc : c < ncX x) {U V' : List ℕ} (hU : U ∈ Us (lenX x)) (hV : V' ∈ Us (lenX x))
    (hUV : V' ≠ U) {Ds : List (List ℕ)} (hDs : Ds ∈ tupS x c V') (s : ℤ) :
    RS x dg V (cPM (s, c, U, V', Ds)) = (s : R) * (((tupS x c U).map (fun As =>
      (if restr U V' As = Ds then (1 : R) else 0) * V (πK c U As))).sum - V (πK c V' Ds)) := by
  unfold RS
  rw [lsum_supp _ ((tupS x c U).map (πK c U) ++ [πK c V' Ds]) (keys_nodup x dg)
    (fun t ht => by
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨As, hAs, rfl⟩ := List.mem_map.1 ht; exact πK_mem x dg hc hU hAs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; exact πK_mem x dg hc hV hDs)
    (by
      refine List.nodup_append.2 ⟨(tupS_nodup x c U).map (fun a b h => by simp [πK] at h; exact h),
        by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; subst hab
      obtain ⟨As, _, h⟩ := List.mem_map.1 ha
      simp [πK] at h; exact hUV h.1.symm)]
  · have e1 : (((tupS x c U).map (πK c U)).map (fun key => (cPM (s, c, U, V', Ds) key : R) * V key)).sum =
        (s : R) * ((tupS x c U).map (fun As =>
          (if restr U V' As = Ds then (1 : R) else 0) * V (πK c U As))).sum := by
      rw [List.map_map, ← List.sum_map_mul_left]; congr 1
      apply List.map_congr_left; intro As _
      have h1 : πK c U As ≠ πK c V' Ds := by simp [πK]; intro h; exact absurd h.symm hUV
      have h2 : (πK c U As).2.2 = As := rfl
      have h3 : (πK c U As).2.1 = c :: U := rfl
      have h4 : (πK c U As).1 = 4 := rfl
      simp only [Function.comp, cPM, h1, if_false, sub_zero, h2, h3, h4, true_and]
      push_cast; ring
    have e2 : (cPM (s, c, U, V', Ds) (πK c V' Ds) : R) * V (πK c V' Ds) = -(s : R) * V (πK c V' Ds) := by
      have h1 : ¬ (V' = U) := hUV
      simp [cPM, πK, h1]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, e1, e2]; ring
  · intro key hkey hS
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    rcases keys_cases x dg key hkey with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨c', _, U', _, As, hAs, rfl⟩
    · simp [cPM, yK, πK]
    · simp [cPM, tK, πK]
    · simp [cPM, pK, πK]
    · simp [cPM, fK, πK]
    · have hcu : ¬ (c' = c ∧ U' = U) := by
        rintro ⟨rfl, rfl⟩; exact hS.1 (List.mem_map.2 ⟨As, hAs, rfl⟩)
      simp only [cPM, hS.2, if_false, sub_zero]
      rw [if_neg]
      · simp
      · simp only [πK, List.cons.injEq, true_and]; tauto
theorem single_mem_Us {B : ℕ} (hB : B < lenX x) : [B] ∈ Us (lenX x) := by
  rw [mem_Us]; simp [hB]
theorem single_mem_tupS {c B : ℕ} {A : List ℕ} (hA : A ∈ stl x c B) : [[A]].head! ∈ [[A]] ∧ [A] ∈ tupS x c [B] := by
  refine ⟨by simp, ?_⟩
  unfold tupS
  rw [List.mem_filter, mem_tupsRaw]
  refine ⟨⟨by simp, by simp, by simp, fun p hp => ?_⟩, ?_⟩
  · simp at hp; subst hp; simpa using hA
  · rw [djT_iff]; intro p hp p' hp' hne; simp at hp hp'; omega
theorem RS_PS {c B : ℕ} (hc : c < ncX x) (hB : B < lenX x) {A : List ℕ} (hA : A ∈ stl x c B) (s : ℤ) :
    RS x dg V (cPS (s, c, B, A)) = (s : R) * (V (πK c [B] [A]) - V (pK c B A)) := by
  unfold RS
  rw [lsum_supp _ [πK c [B] [A], pK c B A] (keys_nodup x dg)
    (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact πK_mem x dg hc (single_mem_Us x hB) (single_mem_tupS x hA).2
      · exact pK_mem x dg hc hB hA)
    (by simp [πK, pK])]
  · have h1 : πK c [B] [A] ≠ pK c B A := by simp [πK, pK]
    simp [cPS, h1, h1.symm]; ring
  · intro key _ hS
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hS
    simp [cPS, hS.1, hS.2]
theorem RS_obj (q : ℕ) : RS x dg V (cObj q) =
    (q : R) * ((List.range (nX x)).map (fun j => ((List.range (lenX x)).map (fun k => V (yK j k))).sum)).sum -
      ((List.range (nX x)).map (fun j => ((List.range (lenX x)).map (fun k => V (tK j k))).sum)).sum := by
  unfold RS keys
  have hP : ∀ key ∈ keysP x, cObj q key = 0 := fun key h => by simp [cObj, tag_P x key h]
  have hF : ∀ key ∈ keysF x dg, cObj q key = 0 := fun key h => by simp [cObj, tag_F x dg key h]
  have hPi : ∀ key ∈ keysPi x, cObj q key = 0 := fun key h => by simp [cObj, tag_Pi x key h]
  have z : ∀ (l : List Key), (∀ key ∈ l, cObj q key = 0) →
      (l.map (fun key => (cObj q key : R) * V key)).sum = 0 := by
    intro l hl; refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨key, hk, rfl⟩ := List.mem_map.1 hy; simp [hl key hk]
  simp only [List.map_append, List.sum_append, z _ hP, z _ hF, z _ hPi, add_zero]
  unfold keysY keysT
  rw [lsum_flatMap, lsum_flatMap, sub_eq_add_neg,
    ← lsum_neg, ← List.sum_map_mul_left]
  congr 1
  · congr 1; apply List.map_congr_left; intro j _
    rw [List.map_map, ← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro k _
    simp [cObj, yK]
  · congr 1; apply List.map_congr_left; intro j _
    rw [List.map_map, ← lsum_neg]; congr 1; apply List.map_congr_left; intro k _
    simp [cObj, tK]
end CoordBoundaries.Throughput.SLP
end
section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem qOf_nonneg (e : ℕ × ℕ) : 0 ≤ qOf e := by
  unfold qOf; positivity
theorem wOf_nonneg (a : WArc) : 0 ≤ wOf a := qOf_nonneg _
theorem sum_filter_nonneg (l : List WArc) (p : WArc → Bool) :
    0 ≤ ((l.filter p).map wOf).sum :=
  List.sum_nonneg (fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact wOf_nonneg a)
theorem outW_nonneg (G : WDag) (v : ℕ) : 0 ≤ outW G v := sum_filter_nonneg _ _
theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem walks_sum (G : WDag) : ∀ f v, ((walks G f v).map (·.2)).sum = 1
  | 0, v => by simp [walks]
  | f + 1, v => by
    unfold walks
    split_ifs with h
    · simp
    · rw [sum_map_flatMap]
      have : ∀ a ∈ G.filter (fun a => a.1 == v),
          (((walks G f a.2.1).map fun w => (a.2.2.1.toList ++ w.1, wOf a / outW G v * w.2)).map
            (·.2)).sum = wOf a / outW G v := by
        intro a _
        rw [List.map_map]
        have h2 : ((walks G f a.2.1).map ((·.2) ∘ fun w : List ℕ × ℝ =>
            (a.2.2.1.toList ++ w.1, wOf a / outW G v * w.2))) =
            (walks G f a.2.1).map (fun w => wOf a / outW G v * w.2) := by
          rfl
        rw [h2, List.sum_map_mul_left]
        have h3 : (List.map Prod.snd (walks G f a.2.1)).sum = 1 := walks_sum G f a.2.1
        rw [h3, mul_one]
      rw [List.map_congr_left this]
      simp only [div_eq_mul_inv]
      rw [List.sum_map_mul_right]
      unfold outW at h ⊢
      exact mul_inv_cancel₀ h
theorem walks_nonneg (G : WDag) : ∀ f v, ∀ w ∈ walks G f v, 0 ≤ w.2
  | 0, v, w, hw => by simp [walks] at hw; rw [hw]; norm_num
  | f + 1, v, w, hw => by
    unfold walks at hw
    split_ifs at hw with h
    · simp at hw; rw [hw]; norm_num
    · simp only [List.mem_flatMap, List.mem_map] at hw
      obtain ⟨a, _, w', hw', rfl⟩ := hw
      have := walks_nonneg G f a.2.1 w' hw'
      have h1 := wOf_nonneg a
      have h2 := outW_nonneg G v
      positivity
theorem walkLaw_nonneg (n : ℕ) (G : WDag) (C : Finset (Fin n)) : 0 ≤ walkLaw n G C := by
  unfold walkLaw
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  exact walks_nonneg G _ _ w (List.mem_filter.1 hw).1
theorem sum_classes {α : Type} (n : ℕ) (W : List α) (key : α → Finset (Fin n)) (g : α → ℝ) :
    ∑ C : Finset (Fin n), ((W.filter fun w => key w = C).map g).sum = (W.map g).sum := by
  induction W with
  | nil => simp
  | cons a W ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    have : ∀ C : Finset (Fin n), (((if decide (key a = C) = true then a :: W.filter (fun w => key w = C)
        else W.filter (fun w => key w = C)).map g).sum) =
        (if key a = C then g a else 0) + ((W.filter fun w => key w = C).map g).sum := by
      intro C; by_cases h : key a = C <;> simp [h]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem walkLaw_sum (n : ℕ) (G : WDag) : ∑ C : Finset (Fin n), walkLaw n G C = 1 := by
  unfold walkLaw
  exact (sum_classes n _ (fun w : List ℕ × ℝ => jobsF n w.1) (fun w : List ℕ × ℝ => w.2)).trans (walks_sum G _ _)
theorem walkLaw_sum_on (n : ℕ) (G : WDag) (S : Finset (Finset (Fin n)))
    (hS : ∀ C, walkLaw n G C ≠ 0 → C ∈ S) : ∑ C ∈ S, walkLaw n G C = 1 := by
  rw [← walkLaw_sum n G]
  exact Finset.sum_subset (Finset.subset_univ S) (fun C _ hC => by
    by_contra h; exact hC (hS C h))
theorem list_sum_zero : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → l.sum = 0 → ∀ x ∈ l, x = 0
  | [], _, _, x, hx => by simp at hx
  | a :: l, h0, hs, x, hx => by
    simp only [List.sum_cons] at hs
    have ha := h0 a List.mem_cons_self
    have hl : 0 ≤ l.sum := List.sum_nonneg (fun y hy => h0 y (List.mem_cons_of_mem _ hy))
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · exact list_sum_zero l (fun y hy => h0 y (List.mem_cons_of_mem _ hy)) (by linarith) x hx
theorem filter_sum_zero (l : List WArc) (p : WArc → Bool) (h : ((l.filter p).map wOf).sum = 0) :
    ∀ a ∈ l, p a = true → wOf a = 0 := by
  intro a ha hp
  have hnn : ∀ x ∈ (l.filter p).map wOf, 0 ≤ x := fun x hx => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; exact wOf_nonneg b
  exact list_sum_zero _ hnn h _ (List.mem_map_of_mem (List.mem_filter.2 ⟨ha, hp⟩))
theorem head_le_top (G : WDag) (a : WArc) (ha : a ∈ G) : a.2.1 ≤ topNode G := by
  unfold topNode
  induction G with
  | nil => simp at ha
  | cons b G ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
theorem flow_zero (G : WDag) (hG : FlowOK G) (h0 : outW G 0 = 0) : ∀ a ∈ G, wOf a = 0 := by
  have key : ∀ t, ∀ a ∈ G, a.1 = t → wOf a = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro a ha hat
      by_cases ht0 : t = 0
      · subst ht0
        exact filter_sum_zero G _ h0 a ha (by simp [hat])
      · by_cases htop : t = topNode G
        · exfalso
          have h1 := hG.1 a ha
          have h2 := head_le_top G a ha
          omega
        · have hin : inW G t = 0 := by
            unfold inW
            refine List.sum_eq_zero fun x hx => ?_
            obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
            have hb' := List.mem_filter.1 hb
            have hbt : b.2.1 = t := by simpa using hb'.2
            exact ih b.1 (by have := hG.1 b hb'.1; omega) b hb'.1 rfl
          have hout : outW G t = 0 := by rw [← hG.2 t ht0 htop, hin]
          exact filter_sum_zero G _ hout a ha (by simp [hat])
  exact fun a ha => key a.1 a ha rfl
theorem labW_zero (G : WDag) (hG : FlowOK G) (h0 : outW G 0 = 0) (j : ℕ) : labW G j = 0 := by
  unfold labW
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact flow_zero G hG h0 b (List.mem_filter.1 hb).1
theorem sumW_withW (G : List Arc) (ws : List (ℕ × ℕ)) (hws : ws.length = G.length) (p : Arc → Bool) :
    (((withW G ws).filter fun a => p (a.1, a.2.1, a.2.2.1)).map wOf).sum =
      ∑ e ∈ Finset.range G.length, if p (G.getD e (0, 0, none)) then qOf (ws.getD e (0, 1)) else 0 := by
  induction G generalizing ws with
  | nil => simp [withW]
  | cons g G ih =>
    cases ws with
    | nil => simp at hws
    | cons w ws =>
      simp only [List.length_cons] at hws ⊢
      rw [Finset.sum_range_succ']
      simp only [withW, List.zipWith_cons_cons, List.filter_cons, List.getD_cons_succ,
        List.getD_cons_zero]
      have ih' := ih ws (by omega)
      simp only [withW] at ih'
      by_cases hp : p (g.1, g.2.1, g.2.2) = true
      · simp only [hp, if_true, List.map_cons, List.sum_cons, ih', wOf]
        ring
      · simp only [hp, Bool.false_eq_true, if_false, ih']
        simp
theorem outW_withW (G : List Arc) (ws : List (ℕ × ℕ)) (hws : ws.length = G.length) (v : ℕ) :
    outW (withW G ws) v =
      ∑ e ∈ Finset.range G.length, if (G.getD e (0, 0, none)).1 = v then qOf (ws.getD e (0, 1)) else 0 := by
  have := sumW_withW G ws hws (fun a => a.1 == v)
  simp only [beq_iff_eq] at this
  unfold outW
  rw [← this]
theorem inW_withW (G : List Arc) (ws : List (ℕ × ℕ)) (hws : ws.length = G.length) (v : ℕ) :
    inW (withW G ws) v =
      ∑ e ∈ Finset.range G.length, if (G.getD e (0, 0, none)).2.1 = v then qOf (ws.getD e (0, 1)) else 0 := by
  have := sumW_withW G ws hws (fun a => a.2.1 == v)
  simp only [beq_iff_eq] at this
  unfold inW
  rw [← this]
theorem labW_withW (G : List Arc) (ws : List (ℕ × ℕ)) (hws : ws.length = G.length) (j : ℕ) :
    labW (withW G ws) j =
      ∑ e ∈ Finset.range G.length,
        if (G.getD e (0, 0, none)).2.2 = some j then qOf (ws.getD e (0, 1)) else 0 := by
  have := sumW_withW G ws hws (fun a => a.2.2 == some j)
  simp only [beq_iff_eq] at this
  unfold labW
  rw [← this]
theorem topNode_withW (G : List Arc) (ws : List (ℕ × ℕ)) (hws : ws.length = G.length) :
    topNode (withW G ws) = (G.map fun a => a.2.1).foldr max 0 := by
  unfold topNode withW
  induction G generalizing ws with
  | nil => simp
  | cons g G ih =>
    cases ws with
    | nil => simp at hws
    | cons w ws =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.foldr_cons]
      rw [ih ws (by simpa using hws)]
theorem mem_withW (G : List Arc) (ws : List (ℕ × ℕ)) (a : WArc) (ha : a ∈ withW G ws) :
    (a.1, a.2.1, a.2.2.1) ∈ G := by
  unfold withW at ha
  induction G generalizing ws with
  | nil => simp at ha
  | cons g G ih =>
    cases ws with
    | nil => simp at ha
    | cons w ws =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at ha
      rcases ha with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih ws h)
end CoordBoundaries.Throughput.SLP
end
section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
variable {I : Instance} {P : Partition I.T}
def sl (U : Finset (Fin P.len)) : List ℕ := (U.sort (· ≤ ·)).map Fin.val
def atB (C : Tuple I P) (b : ℕ) : Finset (Fin I.n) := if h : b < P.len then C ⟨b, h⟩ else ∅
def tl (U : Finset (Fin P.len)) (C : Tuple I P) : List (List ℕ) := (sl U).map (fun b => jl (atB C b))
def tupOf (Ul : List ℕ) (As : List (List ℕ)) : Tuple I P :=
  fun B => if (B : ℕ) ∈ Ul then jobsF I.n (As.getD (Ul.idxOf (B : ℕ)) []) else ∅
def finU (Ul : List ℕ) : Finset (Fin P.len) := Finset.univ.filter fun B => (B : ℕ) ∈ Ul
def tupT (S : ℕ → List (List ℕ)) (U : List ℕ) : List (List (List ℕ)) := (tupsRaw S U).filter djT
theorem sl_nodup (U : Finset (Fin P.len)) : (sl U).Nodup :=
  (Finset.sort_nodup _ _).map Fin.val_injective
theorem sl_length (U : Finset (Fin P.len)) : (sl U).length = U.card := by
  simp [sl, Finset.length_sort]
theorem mem_sl (U : Finset (Fin P.len)) (b : ℕ) : b ∈ sl U ↔ ∃ h : b < P.len, (⟨b, h⟩ : Fin P.len) ∈ U := by
  simp only [sl, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨B, hB, rfl⟩; exact ⟨B.2, hB⟩
  · rintro ⟨h, hb⟩; exact ⟨_, hb, rfl⟩
theorem mem_sl_fin (U : Finset (Fin P.len)) (B : Fin P.len) : (B : ℕ) ∈ sl U ↔ B ∈ U := by
  rw [mem_sl]; simp
theorem sl_pairwise (U : Finset (Fin P.len)) : (sl U).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort U (· ≤ ·)
  have h2 := Finset.sort_nodup U (· ≤ ·)
  unfold sl
  rw [List.pairwise_map]
  have h3 : (U.sort (· ≤ ·)).Pairwise (fun a b => a ≤ b ∧ a ≠ b) := List.Pairwise.and h1 h2
  exact h3.imp fun h => lt_of_le_of_ne h.1 (fun h' => h.2 (Fin.ext h'))
theorem sl_mem_Us (U : Finset (Fin P.len)) (h1 : 1 ≤ U.card) (h3 : U.card ≤ 3) : sl U ∈ Us P.len := by
  rw [mem_Us]
  refine ⟨sl_pairwise U, fun b hb => ((mem_sl U b).1 hb).1, ?_, ?_⟩ <;> rw [sl_length] <;> omega
theorem sl_finU (Ul : List ℕ) (hU : Ul ∈ Us P.len) : sl (finU (P := P) Ul) = Ul := by
  rw [mem_Us] at hU
  have hc1 : Canon P.len (sl (finU (P := P) Ul)) := ⟨sl_pairwise _, fun b hb => ((mem_sl _ b).1 hb).1⟩
  have hc2 : Canon P.len Ul := ⟨hU.1, hU.2.1⟩
  refine canon_eq hc1 hc2 fun b => ?_
  rw [mem_sl]
  constructor
  · rintro ⟨h, hb⟩; simpa [finU] using hb
  · intro hb; exact ⟨hU.2.1 b hb, by simpa [finU] using hb⟩
theorem finU_sl (U : Finset (Fin P.len)) : finU (P := P) (sl U) = U := by
  ext B; simp [finU, mem_sl_fin]
theorem tl_getD (U : Finset (Fin P.len)) (C : Tuple I P) (B : Fin P.len) (hB : B ∈ U) :
    (tl U C).getD ((sl U).idxOf (B : ℕ)) [] = jl (C B) := by
  have hm : (B : ℕ) ∈ sl U := (mem_sl_fin U B).2 hB
  have hlt : (sl U).idxOf (B : ℕ) < (sl U).length := List.idxOf_lt_length_of_mem hm
  unfold tl
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf hlt]
  simp [atB]
theorem map_idxOf_getD (L : List ℕ) (hL : L.Nodup) (As : List (List ℕ)) (h : As.length = L.length) :
    L.map (fun b => As.getD (L.idxOf b) []) = As := by
  apply List.ext_getElem (by simp [h])
  intro p h1 h2
  simp only [List.getElem_map]
  rw [hL.idxOf_getElem p (by simpa using h1), List.getD_eq_getElem _ _ h2]
section Bij
variable (S : ℕ → List (List ℕ)) (St : Fin P.len → Finset (Finset (Fin I.n)))
  (hS : ∀ b, ∀ A ∈ S b, Canon I.n A)
  (hSt : ∀ (B : Fin P.len) (A : Finset (Fin I.n)), A ∈ St B ↔ jl A ∈ S B)
include hS hSt
theorem tl_mem (U : Finset (Fin P.len)) (h1 : 1 ≤ U.card) (h3 : U.card ≤ 3) (C : Tuple I P)
    (hC : C ∈ Omega St U) : tl U C ∈ tupT S (sl U) := by
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at hC
  unfold tupT
  rw [List.mem_filter, mem_tupsRaw, djT_iff]
  have hlen : (tl U C).length = (sl U).length := by simp [tl]
  refine ⟨⟨by rw [sl_length]; omega, by rw [sl_length]; omega, hlen, fun p hp => ?_⟩, ?_⟩
  · have hb := (mem_sl U _).1 (List.getElem_mem hp)
    obtain ⟨hb, hbU⟩ := hb
    rw [List.getD_eq_getElem (tl U C) [] (by omega), List.getD_eq_getElem (sl U) 0 hp]
    simp only [tl, List.getElem_map]
    rw [atB, dif_pos hb]
    exact (hSt _ _).1 (hC.2.1 _ hbU)
  · intro p hp p' hp' hne j hj hj'
    rw [hlen] at hp hp'
    obtain ⟨hb, hbU⟩ := (mem_sl U _).1 (List.getElem_mem hp)
    obtain ⟨hb', hbU'⟩ := (mem_sl U _).1 (List.getElem_mem hp')
    rw [List.getD_eq_getElem _ _ (by omega)] at hj hj'
    simp only [tl, List.getElem_map, atB, dif_pos hb, dif_pos hb'] at hj hj'
    have hne' : (⟨(sl U)[p], hb⟩ : Fin P.len) ≠ ⟨(sl U)[p'], hb'⟩ := by
      intro h
      have := (sl_nodup U).getElem_inj_iff.1 (Fin.mk.inj_iff.1 h)
      exact hne this
    have hd := hC.2.2 _ hbU _ hbU' hne'
    obtain ⟨hjn, hj1⟩ := (mem_jl _ j).1 hj
    obtain ⟨_, hj2⟩ := (mem_jl _ j).1 hj'
    exact Finset.disjoint_left.1 hd hj1 hj2
theorem tupOf_mem (U : Finset (Fin P.len)) (As : List (List ℕ)) (hAs : As ∈ tupT S (sl U)) :
    tupOf (sl U) As ∈ Omega St U := by
  unfold tupT at hAs
  rw [List.mem_filter, mem_tupsRaw, djT_iff] at hAs
  obtain ⟨⟨-, -, hlen, hp⟩, hd⟩ := hAs
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun B hB => ?_, fun B hB => ?_, fun B hB B' hB' hne => ?_⟩
  · simp [tupOf, mem_sl_fin, hB]
  · have hm : (B : ℕ) ∈ sl U := (mem_sl_fin U B).2 hB
    have hlt := List.idxOf_lt_length_of_mem hm
    have h1 := hp _ hlt
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt] at h1
    simp only [tupOf, hm, if_true]
    rw [hSt, jl_jobsF (hS _ _ h1)]; exact h1
  · have hm : (B : ℕ) ∈ sl U := (mem_sl_fin U B).2 hB
    have hm' : (B' : ℕ) ∈ sl U := (mem_sl_fin U B').2 hB'
    have hlt := List.idxOf_lt_length_of_mem hm
    have hlt' := List.idxOf_lt_length_of_mem hm'
    simp only [tupOf, hm, hm', if_true]
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [mem_jobsF] at hj hj'
    have hne' : (sl U).idxOf (B : ℕ) ≠ (sl U).idxOf (B' : ℕ) := by
      intro h
      have := congrArg (fun i => (sl U).getD i 0) h
      simp only [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt', List.getElem_idxOf] at this
      exact hne (Fin.ext this)
    exact hd _ (by omega) _ (by omega) hne' _ hj hj'
theorem tupOf_tl (U : Finset (Fin P.len)) (C : Tuple I P) (hC : C ∈ Omega St U) : tupOf (sl U) (tl U C) = C := by
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at hC
  funext B
  by_cases hB : B ∈ U
  · have hm : (B : ℕ) ∈ sl U := (mem_sl_fin U B).2 hB
    simp only [tupOf, hm, if_true]
    rw [tl_getD U C B hB, jobsF_jl]
  · have hm : (B : ℕ) ∉ sl U := fun h => hB ((mem_sl_fin U B).1 h)
    simp only [tupOf, hm, if_false]
    exact (hC.1 B hB).symm
theorem tl_tupOf (U : Finset (Fin P.len)) (As : List (List ℕ)) (hAs : As ∈ tupT S (sl U)) :
    tl U (tupOf (sl U) As) = As := by
  have hAs' := hAs
  unfold tupT at hAs
  rw [List.mem_filter, mem_tupsRaw] at hAs
  obtain ⟨⟨-, -, hlen, hp⟩, -⟩ := hAs
  conv_rhs => rw [← map_idxOf_getD (sl U) (sl_nodup U) As hlen]
  unfold tl
  apply List.map_congr_left
  intro b hb
  obtain ⟨hb', hbU⟩ := (mem_sl U b).1 hb
  have hlt := List.idxOf_lt_length_of_mem hb
  have h1 := hp _ hlt
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt] at h1
  simp only [atB, dif_pos hb', tupOf, hb, if_true]
  exact jl_jobsF (hS _ _ h1)
theorem sum_Omega (hSn : ∀ b, (S b).Nodup) (U : Finset (Fin P.len)) (h1 : 1 ≤ U.card) (h3 : U.card ≤ 3)
    (g : List (List ℕ) → ℝ) :
    ∑ C ∈ Omega St U, g (tl U C) = ((tupT S (sl U)).map g).sum := by
  have hnd : (tupT S (sl U)).Nodup := (tupsRaw_nodup S hSn _).filter _
  · rw [← List.sum_toFinset g hnd]
    refine Finset.sum_nbij' (fun C => tl U C) (fun As => tupOf (sl U) As) ?_ ?_ ?_ ?_ ?_
    · intro C hC; exact List.mem_toFinset.2 (tl_mem S St hS hSt U h1 h3 C hC)
    · intro As hAs; exact tupOf_mem S St hS hSt U As (List.mem_toFinset.1 hAs)
    · intro C hC; exact tupOf_tl S St hS hSt U C hC
    · intro As hAs; exact tl_tupOf S St hS hSt U As (List.mem_toFinset.1 hAs)
    · intro C _; rfl
end Bij
theorem tupOf_tl' (U : Finset (Fin P.len)) (C : Tuple I P) (hC : ∀ B, B ∉ U → C B = ∅) :
    tupOf (sl U) (tl U C) = C := by
  funext B
  by_cases hB : B ∈ U
  · have hm : (B : ℕ) ∈ sl U := (mem_sl_fin U B).2 hB
    simp only [tupOf, hm, if_true]
    rw [tl_getD U C B hB, jobsF_jl]
  · have hm : (B : ℕ) ∉ sl U := fun h => hB ((mem_sl_fin U B).1 h)
    simp only [tupOf, hm, if_false]
    exact (hC B hB).symm
theorem tl_inj (V : Finset (Fin P.len)) (C D : Tuple I P) (hC : ∀ B, B ∉ V → C B = ∅)
    (hD : ∀ B, B ∉ V → D B = ∅) (h : tl V C = tl V D) : C = D := by
  rw [← tupOf_tl' V C hC, ← tupOf_tl' V D hD, h]
theorem restr_tl (U V : Finset (Fin P.len)) (hVU : V ⊆ U) (C : Tuple I P) :
    restr (sl U) (sl V) (tl U C) = tl V C := by
  unfold restr
  conv_rhs => unfold tl
  apply List.map_congr_left
  intro b hb
  obtain ⟨hb', hbV⟩ := (mem_sl V b).1 hb
  have := tl_getD U C ⟨b, hb'⟩ (hVU hbV)
  simp only at this
  rw [this, atB, dif_pos hb']
theorem tl_restrictT (V : Finset (Fin P.len)) (C : Tuple I P) : tl V (restrictT V C) = tl V C := by
  unfold tl
  apply List.map_congr_left
  intro b hb
  obtain ⟨hb', hbV⟩ := (mem_sl V b).1 hb
  simp only [atB, dif_pos hb', restrictT, if_pos hbV]
theorem restrictT_van (V : Finset (Fin P.len)) (C : Tuple I P) : ∀ B, B ∉ V → restrictT V C B = ∅ := by
  intro B hB; simp [restrictT, hB]
theorem restr_iff (U V : Finset (Fin P.len)) (hVU : V ⊆ U) (C D : Tuple I P)
    (hD : ∀ B, B ∉ V → D B = ∅) :
    restr (sl U) (sl V) (tl U C) = tl V D ↔ restrictT V C = D := by
  rw [restr_tl U V hVU, ← tl_restrictT V C]
  exact ⟨tl_inj V _ _ (restrictT_van V C) hD, fun h => h ▸ rfl⟩
theorem sl_single (B : Fin P.len) : sl ({B} : Finset (Fin P.len)) = [(B : ℕ)] := by
  simp [sl]
theorem tl_single (B : Fin P.len) (A : Finset (Fin I.n)) : tl {B} (singleT (P := P) B A) = [jl A] := by
  simp [tl, sl_single, atB, singleT]
theorem finU_single (B : Fin P.len) : finU (P := P) [(B : ℕ)] = {B} := by
  ext B'; simp [finU, Fin.ext_iff]
theorem tupOf_single (B : Fin P.len) (A : Finset (Fin I.n)) :
    tupOf (P := P) [(B : ℕ)] [jl A] = singleT B A := by
  funext B'
  by_cases h : B' = B
  · subst h; simp [tupOf, singleT, jobsF_jl]
  · have : (B' : ℕ) ≠ B := fun h' => h (Fin.ext h')
    simp [tupOf, singleT, h, this]
theorem card_finU (U : List ℕ) (hU : U ∈ Us P.len) : (finU (P := P) U).card = U.length := by
  rw [← sl_length, sl_finU U hU]
theorem single_Omega (St : Fin P.len → Finset (Finset (Fin I.n))) (B : Fin P.len) (A : Finset (Fin I.n))
    (hA : A ∈ St B) : singleT B A ∈ Omega St {B} := by
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun B' hB' => ?_, fun B' hB' => ?_, fun B' hB' B'' hB'' hne => ?_⟩
  · simp only [Finset.mem_singleton] at hB'; simp [singleT, hB']
  · simp only [Finset.mem_singleton] at hB'; subst hB'; simpa [singleT] using hA
  · simp only [Finset.mem_singleton] at hB' hB''; exact absurd (hB'.trans hB''.symm) hne
noncomputable def piF (S : ℕ → List (List ℕ)) (w : List ℕ → List (List ℕ) → ℝ) (U : Finset (Fin P.len))
    (C : Tuple I P) : ℝ :=
  if (∀ B, B ∉ U → C B = ∅) ∧ sl U ∈ Us P.len ∧ tl U C ∈ tupT S (sl U) then w (sl U) (tl U C) else 0
section Cons
variable (S : ℕ → List (List ℕ)) (St : Fin P.len → Finset (Finset (Fin I.n)))
  (hS : ∀ b, ∀ A ∈ S b, Canon I.n A)
  (hSt : ∀ (B : Fin P.len) (A : Finset (Fin I.n)), A ∈ St B ↔ jl A ∈ S B)
  (hSn : ∀ b, (S b).Nodup)
include hS hSt hSn
theorem consistent_of_rows (μ : Fin P.len → Finset (Fin I.n) → ℝ) (w : List ℕ → List (List ℕ) → ℝ)
    (hw0 : ∀ U As, 0 ≤ w U As)
    (hN : ∀ U ∈ Us P.len, ((tupT S U).map (w U)).sum = 1)
    (hM : ∀ U ∈ Us P.len, ∀ V ∈ Us P.len, V ≠ U → (∀ b ∈ V, b ∈ U) → ∀ Ds ∈ tupT S V,
      ((tupT S U).map (fun As => if restr U V As = Ds then w U As else 0)).sum = w V Ds)
    (hSg : ∀ (B : Fin P.len), ∀ A ∈ St B, w [(B : ℕ)] [jl A] = μ B A) :
    Consistent St μ (piF (P := P) S w) := by
  have hOm : ∀ U : Finset (Fin P.len), 1 ≤ U.card → U.card ≤ 3 → ∀ C ∈ Omega St U,
      piF (P := P) S w U C = w (sl U) (tl U C) := by
    intro U h1 h3 C hC
    have hC' := hC
    simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at hC'
    rw [piF, if_pos ⟨hC'.1, sl_mem_Us U h1 h3, tl_mem S St hS hSt U h1 h3 C hC⟩]
  refine ⟨fun U C => ?_, fun U C hC => ?_, fun U hU h3 => ?_, fun U V hV hVU h3 D hD => ?_,
    fun B A hA => ?_⟩
  · unfold piF; split_ifs
    · exact hw0 _ _
    · exact le_refl _
  · unfold piF
    rw [if_neg]
    rintro ⟨hv, hUs, htl⟩
    apply hC
    have := tupOf_mem S St hS hSt U _ htl
    rwa [tupOf_tl' U C hv] at this
  · have h1 : 1 ≤ U.card := Finset.card_pos.2 hU
    rw [Finset.sum_congr rfl (hOm U h1 h3), sum_Omega S St hS hSt hSn U h1 h3]
    exact hN _ (sl_mem_Us U h1 h3)
  · have hVU' : V ⊆ U := hVU.1
    have h1 : 1 ≤ U.card := le_trans (Finset.card_pos.2 hV) (Finset.card_le_card hVU')
    have hv1 : 1 ≤ V.card := Finset.card_pos.2 hV
    have hv3 : V.card ≤ 3 := le_trans (Finset.card_le_card hVU') h3
    have hDv : ∀ B, B ∉ V → D B = ∅ := by
      have := hD; simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this.1
    rw [Finset.sum_filter]
    have e1 : ∀ C ∈ Omega St U, (if restrictT V C = D then piF (P := P) S w U C else 0) =
        (fun As => if restr (sl U) (sl V) As = tl V D then w (sl U) As else 0) (tl U C) := by
      intro C hC
      simp only
      rw [hOm U h1 h3 C hC]
      by_cases h : restrictT V C = D
      · rw [if_pos h, if_pos ((restr_iff U V hVU' C D hDv).2 h)]
      · rw [if_neg h, if_neg (fun h' => h ((restr_iff U V hVU' C D hDv).1 h'))]
    rw [Finset.sum_congr rfl e1, sum_Omega S St hS hSt hSn U h1 h3
      (fun As => if restr (sl U) (sl V) As = tl V D then w (sl U) As else 0), hOm V hv1 hv3 D hD]
    refine hM _ (sl_mem_Us U h1 h3) _ (sl_mem_Us V hv1 hv3) ?_ ?_ _ (tl_mem S St hS hSt V hv1 hv3 D hD)
    · intro h
      have := congrArg (finU (P := P)) h
      rw [finU_sl, finU_sl] at this
      exact hVU.2 (this ▸ subset_refl _)
    · intro b hb
      obtain ⟨hb', hbV⟩ := (mem_sl V b).1 hb
      exact (mem_sl U b).2 ⟨hb', hVU' hbV⟩
  · have hm := single_Omega St B A hA
    rw [hOm {B} (by simp) (by simp) _ hm, sl_single, tl_single]
    exact hSg B A hA
theorem rows_of_consistent (μ : Fin P.len → Finset (Fin I.n) → ℝ) (π : Finset (Fin P.len) → Tuple I P → ℝ)
    (hπ : Consistent St μ π) :
    (∀ U ∈ Us P.len, ((tupT S U).map (fun As => π (finU U) (tupOf U As))).sum = 1) ∧
    (∀ U ∈ Us P.len, ∀ V ∈ Us P.len, V ≠ U → (∀ b ∈ V, b ∈ U) → ∀ Ds ∈ tupT S V,
      ((tupT S U).map (fun As => if restr U V As = Ds then π (finU U) (tupOf U As) else 0)).sum =
        π (finU V) (tupOf V Ds)) ∧
    (∀ (B : Fin P.len), ∀ A ∈ St B, π (finU [(B : ℕ)]) (tupOf [(B : ℕ)] [jl A]) = μ B A) := by
  have hvan : ∀ U C, C ∈ Omega St U → ∀ B, B ∉ U → C B = ∅ := by
    intro U C hC; simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at hC; exact hC.1
  have hcard : ∀ U ∈ Us P.len, 1 ≤ (finU (P := P) U).card ∧ (finU (P := P) U).card ≤ 3 := by
    intro U hU
    rw [card_finU U hU]
    have := (mem_Us _ _).1 hU
    exact ⟨this.2.2.1, this.2.2.2⟩
  refine ⟨fun U hU => ?_, fun U hU V hV hne hsub Ds hDs => ?_, fun B A hA => ?_⟩
  · obtain ⟨h1, h3⟩ := hcard U hU
    have := sum_Omega S St hS hSt hSn (finU U) h1 h3 (fun As => π (finU U) (tupOf U As))
    rw [sl_finU U hU] at this
    rw [← this, ← hπ.norm _ (Finset.card_pos.1 h1) h3]
    refine Finset.sum_congr rfl fun C hC => ?_
    have := tupOf_tl' (finU (P := P) U) C (hvan _ C hC)
    rw [sl_finU U hU] at this
    simp only [this]
  · obtain ⟨h1, h3⟩ := hcard U hU
    have hVU : finU (P := P) V ⊆ finU U := by
      intro B hB; simp only [finU, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢; exact hsub _ hB
    have hVU' : finU (P := P) V ⊂ finU U := by
      refine ⟨hVU, fun h => hne ?_⟩
      have := Finset.Subset.antisymm hVU h
      rw [← sl_finU (P := P) V hV, ← sl_finU (P := P) U hU, this]
    have hDs' : tupOf V Ds ∈ Omega St (finU V) := by
      have := tupOf_mem S St hS hSt (finU (P := P) V) Ds (by rw [sl_finU V hV]; exact hDs)
      rwa [sl_finU V hV] at this
    have hm := hπ.marg (finU U) (finU V) (Finset.card_pos.1 (hcard V hV).1) hVU' h3 _ hDs'
    rw [← hm, Finset.sum_filter]
    have := sum_Omega S St hS hSt hSn (finU U) h1 h3
      (fun As => if restr U V As = Ds then π (finU U) (tupOf U As) else 0)
    rw [sl_finU U hU] at this
    rw [← this]
    refine Finset.sum_congr rfl fun C hC => ?_
    have e := tupOf_tl' (finU (P := P) U) C (hvan _ C hC)
    rw [sl_finU U hU] at e
    have hiff := restr_iff (finU (P := P) U) (finU V) hVU C (tupOf V Ds) (hvan _ _ hDs')
    rw [sl_finU U hU, sl_finU V hV] at hiff
    have e2 : tl (finU (P := P) V) (tupOf V Ds) = Ds := by
      have := tl_tupOf S St hS hSt (finU (P := P) V) Ds (by rw [sl_finU V hV]; exact hDs)
      rwa [sl_finU V hV] at this
    rw [e2] at hiff
    simp only [e]
    by_cases h : restrictT (finU V) C = tupOf V Ds
    · rw [if_pos h, if_pos (hiff.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]
  · rw [finU_single, tupOf_single]
    exact hπ.single B A hA
end Cons
theorem Omega_empty (U : Finset (Fin P.len)) :
    Omega (fun _ => (∅ : Finset (Fin I.n)).powerset) U = {fun _ => (∅ : Finset (Fin I.n))} := by
  ext C
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Finset.powerset_empty, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, -⟩
    funext B
    by_cases hB : B ∈ U
    · exact h2 B hB
    · exact h1 B hB
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => by simp⟩
theorem consistent_empty (K : ℕ) (y : Marg I P) (x : Fin P.len → Finset (Fin I.n) → ℝ)
    (hx : P.IsCopy K y x) :
    ∃ π, Consistent (fun _ => (∅ : Finset (Fin I.n)).powerset) (P.stateMassOf K x (fun _ => ∅)) π := by
  refine ⟨fun _ C => if C = fun _ => ∅ then 1 else 0, ⟨fun U C => ?_, fun U C hC => ?_, fun U _ _ => ?_,
    fun U V _ _ _ D hD => ?_, fun B A hA => ?_⟩⟩
  · split_ifs <;> norm_num
  · rw [Omega_empty] at hC
    simp only [Finset.mem_singleton] at hC
    simp [hC]
  · rw [Omega_empty]; simp
  · rw [Omega_empty] at hD
    simp only [Finset.mem_singleton] at hD
    subst hD
    rw [Omega_empty]
    have : restrictT V (fun _ => (∅ : Finset (Fin I.n))) = fun _ => (∅ : Finset (Fin I.n)) := by
      funext B; simp [restrictT]
    simp [Finset.filter_singleton, this]
  · simp only [Finset.powerset_empty, Finset.mem_singleton] at hA
    subst hA
    have : singleT (P := P) B (∅ : Finset (Fin I.n)) = fun _ => ∅ := by funext B'; simp [singleT]
    rw [if_pos this]
    unfold Partition.stateMassOf
    rw [← hx.2.2.1 B]
    congr 1
    ext C; simp
end CoordBoundaries.Throughput.SLP
end


