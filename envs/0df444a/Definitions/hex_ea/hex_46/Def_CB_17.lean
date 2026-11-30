-- Prove2me | Definitions.hex_ea.hex_46.Def_CB_17
-- name    : CB_17
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:25:38.251166+00:00
-- url     : https://prove2.me/theorems/ea4647de-6cb5-4dc1-836e-adba63d82854
-- title:
--   Coordinating Boundaries library, part 17
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.Iface.Wrap`, `Solutions.Iface.Alg`, `Solutions.Iface.LP`, `Solutions.Iface.Parse`, `Solutions.Iface.Sample`, `Solutions.Iface.Exact`, `Solutions.Iface.M1`, `Solutions.Iface.M1S`, `Solutions.Iface.Struct`, `Solutions.Iface.Cor`, `Solutions.Iface.LM` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_45.hex_72.Def_CoordBoundaries_Throughput_Problem
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_b2.hex_86.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Option
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_65.hex_ba.Def_CoordBoundaries_Throughput_Rounding
import Mathlib

section
open Classical Turing Turing.MultiTapeTM CongruencyTU
namespace CoordBoundaries.Throughput.Wrap
def vOf (mode : Bool) (I : Instance) : ℕ := if mode then I.n * I.T else I.n
def padIn (mode : Bool) (k c : ℕ) (I : Instance) : List ℤ :=
  if I.n ≤ 1 then enc I else enc I ++ [(k : ℤ)] ++ List.replicate (vOf mode I ^ c) 0
def maxAbs (y : List ℤ) : ℕ := (y.map Int.natAbs).foldr max 0
end CoordBoundaries.Throughput.Wrap
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
abbrev LInst := ℕ × List (ℕ × ℕ × ℕ)
abbrev encL : LInst ↪ List Bool := encPair encNat (encList (encPair encNat (encPair encNat encNat)))
def ofInst (I : Instance) : LInst := (I.m, List.ofFn fun j => (I.p j, I.r j, I.d j))
abbrev LSched := List (ℕ × ℕ × ℕ)
abbrev encS : LSched ↪ List Bool := encList (encPair encNat (encPair encNat encNat))
def toOut (s : LSched) : List ℤ := s.flatMap fun t => [(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]
def job (L : LInst) (j : ℕ) : ℕ × ℕ × ℕ := L.2.getD j (0, 0, 0)
def feasB (L : LInst) (s : LSched) : Bool :=
  decide (s.map (·.1)).Nodup &&
  s.all (fun t => decide (t.1 < L.2.length) && decide (t.2.1 < L.1) &&
      decide ((job L t.1).2.1 ≤ t.2.2) && decide (t.2.2 + (job L t.1).1 ≤ (job L t.1).2.2)) &&
  s.all (fun t => s.all (fun u => decide (t.1 = u.1) || decide (t.2.1 ≠ u.2.1) ||
      decide (t.2.2 + (job L t.1).1 ≤ u.2.2) || decide (u.2.2 + (job L u.1).1 ≤ t.2.2)))
def clean (L : LInst) (s : LSched) : LSched := if feasB L s then s else []
def better (L : LInst) (s t : LSched) : LSched :=
  if (clean L s).length < (clean L t).length then clean L t else clean L s
end CoordBoundaries.Throughput.Alg
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LPS
def dot (a x : List ℚ) : ℚ := (List.zipWith (· * ·) a x).sum
def Feas (A : List (List ℤ)) (b : List ℤ) (nv : ℕ) (x : List ℚ) : Prop :=
  x.length = nv ∧ (∀ v ∈ x, 0 ≤ v) ∧
    ∀ i (hi : i < A.length), dot ((A[i]).map (fun z : ℤ => (z : ℚ))) x ≤ ((b.getD i 0 : ℤ) : ℚ)
def toQ (sol : List (ℕ × ℕ)) : List ℚ := sol.map fun e => (e.1 : ℚ) / e.2
def SolverSpec (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ))) : Prop :=
  ∀ (A : List (List ℤ)) (b c : List ℤ), (∀ row ∈ A, row.length = c.length) → b.length = A.length →
    (∃ x, Feas A b c.length x) →
    (∃ M : ℚ, ∀ x, Feas A b c.length x → dot (c.map (fun z : ℤ => (z : ℚ))) x ≤ M) →
    ∃ sol, f (A, b, c) = some sol ∧ (∀ e ∈ sol, 0 < e.2) ∧ Feas A b c.length (toQ sol) ∧
      ∀ x, Feas A b c.length x →
        dot (c.map (fun z : ℤ => (z : ℚ))) x ≤ dot (c.map (fun z : ℤ => (z : ℚ))) (toQ sol)
end CoordBoundaries.Throughput.LPS
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
def parseIn (y : List ℤ) : LInst × Option (ℕ × ℕ) :=
  let n := min (y.getD 1 0).toNat y.length
  (((y.getD 0 0).toNat, (List.range n).map fun j =>
      ((y.getD (2 + 3 * j) 0).toNat, (y.getD (3 + 3 * j) 0).toNat, (y.getD (4 + 3 * j) 0).toNat)),
    if y.length ≤ 2 + 3 * n then none else some ((y.getD (2 + 3 * n) 0).toNat, y.length - (3 + 3 * n)))
end CoordBoundaries.Throughput.Alg
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Smp
def bitsVal : List Bool → ℕ
  | [] => 0
  | c :: l => (if c then 1 else 0) + 2 * bitsVal l
def pickIdx (w : List ℕ) (b u : ℕ) : ℕ :=
  ((List.range w.length).find? (fun i => decide (u * w.sum < 2 ^ b * (w.take (i + 1)).sum))).getD 0
def runSeq (wt : List ℕ → List ℕ) (b : ℕ) : ℕ → List ℕ → List Bool → List ℕ
  | 0, hist, _ => hist
  | T + 1, hist, cs => runSeq wt b T (hist ++ [pickIdx (wt hist) b (bitsVal (cs.take b))]) (cs.drop b)
noncomputable def idealSeq (wt : List ℕ → List ℕ) (h : List ℕ → ℝ) : ℕ → List ℕ → ℝ
  | 0, hist => h hist
  | T + 1, hist => ∑ i ∈ Finset.range (wt hist).length,
      ((wt hist).getD i 0 : ℝ) / ((wt hist).sum : ℝ) * idealSeq wt h T (hist ++ [i])
noncomputable def avgC (R : ℕ) (f : List Bool → ℝ) : ℝ :=
  (∑ d : Fin R → Bool, f (List.ofFn d)) / 2 ^ R
end CoordBoundaries.Throughput.Smp
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
end CoordBoundaries.Throughput.Alg
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1
open Alg Smp
abbrev PartL := List ℕ × List ℕ
def PartOf {T : ℕ} (pl : PartL) (P : Partition T) : Prop :=
  pl.2.length = P.len ∧ pl.1.length = P.len + 1 ∧
    (∀ i : Fin (P.len + 1), pl.1.getD i 0 = P.pt i) ∧ ∀ k : Fin P.len, pl.2.getD k 0 = P.sb k
def jobsF (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  (l.filterMap fun j => if h : j < n then some ⟨j, h⟩ else none).toFinset
noncomputable def schedOf (I : Instance) (w : LSched) : Sched I :=
  fun j => match w.find? (fun t => t.1 = (j : ℕ)) with
    | none => none
    | some t => if h : t.2.1 < I.m then some (⟨t.2.1, h⟩, (t.2.2 : ℝ)) else none
abbrev CfgEntry := List ℕ × LSched
abbrev CfgL := List (List CfgEntry)
def CfgOK (I : Instance) (P : Partition I.T) (K : ℕ) (cfg : CfgL) : Prop :=
  cfg.length = P.len ∧ ∀ k : Fin P.len,
    ((cfg.getD k []).map fun c => jobsF I.n c.1).Nodup ∧
    (∀ C, C ∈ P.configs K k ↔ ∃ c ∈ cfg.getD k [], jobsF I.n c.1 = C) ∧
    ∀ c ∈ cfg.getD k [], c.1.Nodup ∧ (∀ j ∈ c.1, j < I.n) ∧
      P.WitnessIn k (jobsF I.n c.1) (schedOf I c.2) ∧ (∀ t ∈ c.2, t.1 ∈ c.1)
noncomputable def tupleOf {I : Instance} {P : Partition I.T} (cfg : CfgL) (U t : List ℕ) :
    Tuple I P := fun B =>
  match U.idxOf? (B : ℕ) with
  | none => ∅
  | some p => jobsF I.n ((cfg.getD B []).getD (t.getD p 0) ([], [])).1
noncomputable def qOf (e : ℕ × ℕ) : ℝ := (e.1 : ℝ) / e.2
abbrev PiL := List ((List ℕ × List ℕ) × (ℕ × ℕ))
noncomputable def piAt (πq : PiL) (U t : List ℕ) : ℝ :=
  match πq.lookup (U, t) with
  | none => 0
  | some e => qOf e
def Rep (I : Instance) (P : Partition I.T) (K : ℕ) (cfg : CfgL) (xq : List (List (ℕ × ℕ)))
    (πq : PiL) (s : ConfigSol I P K) (π : Finset (Fin P.len) → Tuple I P → ℝ) : Prop :=
  CfgOK I P K cfg ∧
  (∀ (k : Fin P.len) (i : ℕ) (hi : i < (cfg.getD k []).length),
      s.x k (jobsF I.n ((cfg.getD k [])[i]).1) = qOf ((xq.getD k []).getD i (0, 1)) ∧
      s.store k (jobsF I.n ((cfg.getD k [])[i]).1) = schedOf I ((cfg.getD k [])[i]).2) ∧
  (∀ (U : Finset (Fin P.len)) (t : List ℕ),
      t.length = U.card → (∀ p (hp : p < t.length), t[p] < (cfg.getD (((U.sort (· ≤ ·)).map Fin.val).getD p 0) []).length) →
      π U (tupleOf cfg ((U.sort (· ≤ ·)).map Fin.val) t) =
        piAt πq ((U.sort (· ≤ ·)).map Fin.val) t)
end CoordBoundaries.Throughput.M1
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1
open Alg Smp
abbrev encPL : PartL ↪ List Bool := encPair (encList encNat) (encList encNat)
abbrev encCfg : CfgL ↪ List Bool := encList (encList (encPair (encList encNat) encS))
abbrev encXQ : List (List (ℕ × ℕ)) ↪ List Bool := encList (encList (encPair encNat encNat))
abbrev encPiL : PiL ↪ List Bool :=
  encList (encPair (encPair (encList encNat) (encList encNat)) (encPair encNat encNat))
end CoordBoundaries.Throughput.M1
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace Struct
abbrev LineSched (I : Instance) := Fin I.n → Option ℕ
def LineFeasible (I : Instance) (σ : LineSched I) : Prop :=
  (∀ j s, σ j = some s → ∃ i < I.m, i * I.T + I.r j ≤ s ∧ s + I.p j ≤ i * I.T + I.d j) ∧
  (∀ j k s s', j ≠ k → σ j = some s → σ k = some s' → s + I.p j ≤ s' ∨ s' + I.p k ≤ s)
noncomputable def lineJobs {I : Instance} (σ : LineSched I) : Finset (Fin I.n) :=
  Finset.univ.filter fun j => (σ j).isSome
def InBlock (I : Instance) (j : Fin I.n) (s a b : ℕ) : Prop := a ≤ s ∧ s + I.p j ≤ b
def ValidPts (L : ℕ) (pts : List ℕ) : Prop :=
  pts.Pairwise (· < ·) ∧ pts.head? = some 0 ∧ pts.getLast? = some L
def numBlocks (pts : List ℕ) : ℕ := pts.length - 1
noncomputable def jobsIn {I : Instance} (σ : LineSched I) (a b : ℕ) : Finset (Fin I.n) :=
  Finset.univ.filter fun j => ∃ s, σ j = some s ∧ InBlock I j s a b
def CorSpec (corPts : ℕ → Instance → List ℕ) (K0 : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 12 ≤ k → ∀ I : Instance, I.Valid → k ^ 3 ≤ OPT I →
    ValidPts (I.m * I.T) (corPts k I) ∧
    ∃ σ : LineSched I, LineFeasible I σ ∧
      (1 - 6 / (k : ℝ)) * (OPT I : ℝ) ≤ ((lineJobs σ).card : ℝ) ∧
      (∀ j s, σ j = some s → ∃ a : ℕ, a + 1 < (corPts k I).length ∧
          InBlock I j s ((corPts k I).getD a 0) ((corPts k I).getD (a + 1) 0)) ∧
      (∀ a : ℕ, a + 1 < (corPts k I).length →
          (jobsIn σ ((corPts k I).getD a 0) ((corPts k I).getD (a + 1) 0)).card ≤ K0 k) ∧
      k * numBlocks (corPts k I) ≤ 4 * (lineJobs σ).card
end Struct
end CoordBoundaries.Throughput
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Struct
open Alg
end CoordBoundaries.Throughput.Struct
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LM
open Alg Smp
def loadAt (L : LInst) (E : List (ℕ × ℕ)) (w : ℕ × ℕ → ℚ) (t : ℕ) : ℚ :=
  ((E.filter fun e => decide (e.2 ≤ t ∧ t < e.2 + (job L e.1).1)).map w).sum
def CandOK (L : LInst) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < L.2.length ∧ (job L e.1).2.1 ≤ e.2 ∧ e.2 + (job L e.1).1 ≤ (job L e.1).2.2
def LPFeasLM (L : LInst) (E : List (ℕ × ℕ)) (w : ℕ × ℕ → ℚ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ (∀ j, ((E.filter fun e => e.1 = j).map w).sum ≤ 1) ∧
    ∀ e ∈ E, loadAt L E w e.2 ≤ L.1
def greedyAssign (L : LInst) (c : List (ℕ × ℕ)) : LSched :=
  let M := min L.1 c.length
  ((c.insertionSort (fun a b => a.2 ≤ b.2)).foldl (fun (st : List ℕ × LSched) e =>
      match (List.range M).find? (fun i => decide (st.1.getD i 0 ≤ e.2)) with
      | none => st
      | some i => (st.1.set i (e.2 + (job L e.1).1), st.2 ++ [(e.1, i, e.2)]))
    (List.replicate M 0, [])).2
def opts (E : List (ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ) := E.filter fun e => e.1 = j
def wtLM (E : List (ℕ × ℕ)) (Q D : ℕ) (a : ℕ × ℕ → ℕ) (hist : List ℕ) : List ℕ :=
  ((opts E hist.length).map fun e => (D - 1) * a e) ++
    [D * Q - (D - 1) * ((opts E hist.length).map a).sum]
def chosenLM (L : LInst) (E : List (ℕ × ℕ)) (picks : List ℕ) : List (ℕ × ℕ) :=
  (List.range L.2.length).flatMap fun j =>
    match (opts E j)[picks.getD j 0]? with
    | none => []
    | some e => [e]
end CoordBoundaries.Throughput.LM
end


