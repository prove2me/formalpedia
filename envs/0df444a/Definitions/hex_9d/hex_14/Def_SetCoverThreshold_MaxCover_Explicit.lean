-- Prove2me | Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit
-- name    : SetCoverThreshold_MaxCover_Explicit
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:47:02.933161+00:00
-- url     : https://prove2.me/theorems/9d14d8a7-d521-5c71-b690-cceebabc78ea
-- title:
--   Explicit §5 max k′-cover instance on raw data
-- statement:
--   An explicit, choice-free description of the max $k'$-cover instance of Feige's §5 reduction, written on raw data so that it can be produced by a polynomial-time machine.
--
--   Let $F$ be a 3CNF formula given as a list of $M$ clauses (each a list of literals $(b,v)$ with sign $b$ and variable index $v$), let $\ell,k$ be fixed numbers and let $\mathrm{tab}$ be a $k\times\ell$ table of bits (the code words of the $k$ provers). The definition `mcRaw F ℓ k tab` is the max-cover instance whose
--
--   1. **points** are the pairs $(r,b)$, where $r=((c_1,p_1),\dots,(c_\ell,p_\ell))$ is a random string ($c_j<M$ a clause, $p_j<3$ the position of the distinguished variable) and $b<k^{2^\ell}$ is a number whose base-$k$ digits $b_\lambda$ ($\lambda<2^\ell$) describe a point $x\in\{0,\dots,k-1\}^{2^\ell}$ of the explicit partition system;
--   2. **sets** are indexed by triples $(i,q,a)$ of a prover $i<k$, a question $q$ (on coordinate $j$ a clause if bit $j$ of code word $i$ is $1$, a variable otherwise) and a canonical answer $a$ (a satisfying assignment of each received clause, one bit for each received variable). The set $S_{(q,a,i)}$ contains $(r,b)$ iff prover $i$ receives $q$ on $r$ and $b_\lambda=i$, where $\lambda$ is the $\ell$-bit label that $a$ induces on the distinguished variables of $r$;
--   3. **budget** is $kQ$, the number of distinct (prover, question) pairs that occur.
--
--   The file also contains the letter codes used to move between alphabets on Cook's one-tape machines (Mealy transducers `mealy`, the bit code `encOB` of words over $\{\text{sep},0,1\}$ and its decoder), the encoding `encodeOB` of an instance over $\{\text{sep},0,1\}$, the typed-to-raw point maps `encR`, `bIdx`, `encPt`, and the embedding `ofSC` of the set-cover mission's 3CNF-5 formulas into this mission's `Formula5`.
--
--   **Formalization Note** Up to a relabelling of points and sets (and empty or repeated sets), `mcRaw` is the instance `maxCoverInst` of `Def_SetCoverThreshold_MaxCover_Theorem53`, whose points and sets are numbered through `Fintype.equivFin` and are therefore not determined by the axioms; `mcRaw` fixes an explicit numbering.
-- source:
--   Feige 1998, A threshold of ln n for approximating set cover, J. ACM 45(4), https://doi.org/10.1145/285055.285059, pp. 645 (§4 reduction) and 649 (§5, explicit partition system, proof of Theorem 5.3)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_7a.hex_d4.Def_SetCoverThreshold_MaxCover_Formula
import Definitions.hex_9f.hex_c3.Def_SetCoverThreshold_MaxCover_ProofSystem
import Definitions.hex_d0.hex_fb.Def_SetCoverThreshold_MaxCover_Instance
import Definitions.hex_b4.hex_4c.Def_SetCoverThreshold_MaxCover_Reduction
import Definitions.hex_dd.hex_aa.Def_SetCoverThreshold_MaxCover_Theorem53
import Definitions.hex_84.hex_66.Def_SetCoverThreshold_SetCover_Formula

/-! Explicit (choice-free) version of the §5 max k′-cover instance, on raw data. -/

set_option autoImplicit false

namespace SetCoverThreshold.MaxCover.MCT

open CookPvsNP

/-! ## Cook-machine side -/

/-- A Mealy transducer: finite state, each input symbol emits a list of output symbols. -/
def mealy {A B Q : Type} (δ : Q → A → Q × List B) : Q → List A → List B
  | _, [] => []
  | q, a :: w => (δ q a).2 ++ mealy δ (δ q a).1 w

/-- Two-bit code of the CNF alphabet. -/
def satBits : SatSym → List Bool
  | .pos => [false, false]
  | .neg => [false, true]
  | .one => [true, false]
  | .endClause => [true, true]

/-- Binary code of `Option Bool` words: `none ↦ 0`, `some b ↦ 1 b`. -/
def encOB : List (Option Bool) → List Bool :=
  fun s => s.flatMap fun o => match o with
    | none => [false]
    | some b => [true, b]

/-- Letter map `Option Bool → Sym`. -/
def symOf : Option Bool → Sym
  | none => Sym.sep
  | some true => Sym.one
  | some false => Sym.zero

/-- Decoder of `encOB` followed by `symOf`, as a Mealy transducer (state: a pending `1`). -/
def decδ : Bool → Bool → Bool × List Sym
  | false, false => (false, [Sym.sep])
  | false, true => (true, [])
  | true, b => (false, [if b then Sym.one else Sym.zero])

/-! ## The explicit instance on raw data -/

/-- The literal at position `q` of clause `c` of a raw CNF. -/
def litAt (cl : List (List (Bool × ℕ))) (c q : ℕ) : Bool × ℕ :=
  (cl.getD c []).getD q (false, 0)

/-- The `3M` pairs `(clause, position)`. -/
def cpPairs (M : ℕ) : List (ℕ × ℕ) :=
  (List.range M).flatMap fun c => (List.range 3).map fun q => (c, q)

/-- All random strings of length `ℓ` (coordinate `j` is entry `j`). -/
def rsList (M : ℕ) : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | ℓ + 1 => (rsList M ℓ).flatMap fun r => (cpPairs M).map fun x => r ++ [x]

/-- Options for coordinate `j` of a question to prover `i`: a clause `(true, c)` or a variable
`(false, v)`. -/
def qOpts (M nv : ℕ) (code : ℕ → ℕ → Bool) (i j : ℕ) : List (Bool × ℕ) :=
  if code i j then (List.range M).map fun c => (true, c) else (List.range nv).map fun v => (false, v)

/-- All questions of length `ℓ` to prover `i`. -/
def qList (M nv : ℕ) (code : ℕ → ℕ → Bool) (i : ℕ) : ℕ → List (List (Bool × ℕ))
  | 0 => [[]]
  | j + 1 => (qList M nv code i j).flatMap fun q => (qOpts M nv code i j).map fun x => q ++ [x]

/-- The eight 3-bit vectors. -/
def bits3 : List (List Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => [a, b, c]

/-- Three bits satisfy clause `c`. -/
def satRaw (cl : List (List (Bool × ℕ))) (c : ℕ) (b : List Bool) : Bool :=
  (List.range 3).any fun p => b.getD p false == (litAt cl c p).1

/-- Canonical answers on one coordinate. -/
def aOpts (cl : List (List (Bool × ℕ))) : Bool × ℕ → List (List Bool)
  | (true, c) => bits3.filter (satRaw cl c)
  | (false, _) => [[false, false, false], [true, false, false]]

/-- All canonical answers to a question. -/
def aList (cl : List (List (Bool × ℕ))) : List (Bool × ℕ) → List (List (List Bool))
  | [] => [[]]
  | x :: q => (aOpts cl x).flatMap fun b => (aList cl q).map fun a => b :: a

/-- All set indices `(i, q, a)`. -/
def setList (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (code : ℕ → ℕ → Bool) :
    List (ℕ × List (Bool × ℕ) × List (List Bool)) :=
  (List.range k).flatMap fun i =>
    (qList cl.length (3 * cl.length / 5) code i ℓ).flatMap fun q =>
      (aList cl q).map fun a => (i, q, a)

/-- The question prover `i` receives on random string `r`. -/
def qRaw (cl : List (List (Bool × ℕ))) (code : ℕ → ℕ → Bool) (i : ℕ) (r : List (ℕ × ℕ)) :
    List (Bool × ℕ) :=
  (List.range r.length).map fun j =>
    let x := r.getD j (0, 0)
    if code i j then (true, x.1) else (false, (litAt cl x.1 x.2).2)

/-- The induced assignment to the distinguished variables. -/
def indRaw (code : ℕ → ℕ → Bool) (i : ℕ) (r : List (ℕ × ℕ)) (a : List (List Bool)) : List Bool :=
  (List.range r.length).map fun j =>
    let x := r.getD j (0, 0)
    let b := a.getD j []
    if code i j then b.getD x.2 false else b.getD 0 false

/-- Little-endian value of a bit string. -/
def labelRaw : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * labelRaw bs

/-- The table of the explicit partition system `{0,…,k-1}^L`, `L = 2^ℓ`: row `b` (a number
below `k^L`) lists the base-`k` digits of `b`; digit `λ` is the part of partition `λ`. -/
def cubeTable (k ℓ : ℕ) : List (List ℕ) :=
  (List.range (k ^ 2 ^ ℓ)).map fun b => (List.range (2 ^ ℓ)).map fun t => b / k ^ t % k

/-- Membership of point `(r, b)` in set `(i, q, a)`. -/
def memRaw (cl : List (List (Bool × ℕ))) (code : ℕ → ℕ → Bool) (T : List (List ℕ))
    (pt : List (ℕ × ℕ) × ℕ) (s : ℕ × List (Bool × ℕ) × List (List Bool)) : Bool :=
  decide (qRaw cl code s.1 pt.1 = s.2.1) &&
    decide ((T.getD pt.2 []).getD (labelRaw (indRaw code s.1 pt.1 s.2.2)) 0 = s.1)

/-- All points `(r, b)`. -/
def rawPts (cl : List (List (Bool × ℕ))) (ℓ m' : ℕ) : List (List (ℕ × ℕ) × ℕ) :=
  (rsList cl.length ℓ).flatMap fun r => (List.range m').map fun b => (r, b)

/-- The code word table as a function. -/
def codeOf (tab : List (List Bool)) (i j : ℕ) : Bool := (tab.getD i []).getD j false

/-- The budget `kQ`: the number of distinct (prover, question) pairs. -/
def budgetRaw (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (code : ℕ → ℕ → Bool) : ℕ :=
  ((List.range k).map fun i => ((rsList cl.length ℓ).map (qRaw cl code i)).dedup.length).sum

/-- The explicit max k′-cover instance of §5 on raw data. -/
def mcRaw (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (tab : List (List Bool)) : Instance where
  n := (rawPts cl ℓ (k ^ 2 ^ ℓ)).length
  sets := (setList cl ℓ k (codeOf tab)).map fun s =>
    Finset.univ.filter fun i : Fin (rawPts cl ℓ (k ^ 2 ^ ℓ)).length =>
      memRaw cl (codeOf tab) (cubeTable k ℓ) ((rawPts cl ℓ (k ^ 2 ^ ℓ)).get i) s = true
  k := budgetRaw cl ℓ k (codeOf tab)

/-- Encoding of an instance over `Option Bool` (the letter map `symOf` turns it into `encode`). -/
def encodeOB (I : Instance) : List (Option Bool) :=
  List.replicate I.n (some true) ++ (none :: I.sets.flatMap (fun S =>
    List.ofFn (fun p : Fin I.n => some (decide (p ∈ S))) ++ [none])) ++
    List.replicate I.k (some true)

/-! ## Typed ↔ raw points -/

/-- The `ℓ`-bit string whose bit `j` is bit `j` of `t`. -/
def labBits (ℓ t : ℕ) : Fin ℓ → Bool := fun j => t.testBit j.val

/-- The number of a point `b : (Fin ℓ → Bool) → Fin k` of the explicit partition system: its
base-`k` digit `t` is `b (labBits ℓ t)`. -/
def bIdx {k ℓ : ℕ} (b : (Fin ℓ → Bool) → Fin k) : ℕ :=
  ∑ t : Fin (2 ^ ℓ), (b (labBits ℓ t.val)).val * k ^ t.val

/-- A typed random string as a raw list. -/
def encR {M ℓ : ℕ} (r : Fin ℓ → Fin M × Fin 3) : List (ℕ × ℕ) :=
  List.ofFn fun j => ((r j).1.val, (r j).2.val)

/-- A typed point as a raw point. -/
def encPt {M ℓ k : ℕ} (x : (Fin ℓ → Fin M × Fin 3) × ((Fin ℓ → Bool) → Fin k)) :
    List (ℕ × ℕ) × ℕ :=
  (encR x.1, bIdx x.2)

/-! ## From `SetCover.Formula5` to `MaxCover.Formula5` -/

/-- The 3CNF-5 formula of the set-cover mission as a `MaxCover.Formula5`. -/
def ofSC (φ : SetCoverThreshold.SetCover.Formula5) : Formula5 where
  M := φ.M
  clause c p := ((φ.clause c p).1, ((φ.clause c p).2 : ℕ))
  distinct_vars c p₁ p₂ h := φ.distinct c (Fin.ext h)
  five := by
    classical
    intro v hv
    rcases hv with ⟨c₀, p₀, rfl⟩
    let v' : Fin φ.n := (φ.clause c₀ p₀).2
    have hfilter :
        Finset.univ.filter (fun c : Fin φ.M =>
          ∃ p : Fin 3, ((φ.clause c p).1, ((φ.clause c p).2 : ℕ)).2 =
            ((φ.clause c₀ p₀).1, ((φ.clause c₀ p₀).2 : ℕ)).2) =
        Finset.univ.filter (fun c : Fin φ.M => ∃ p : Fin 3, (φ.clause c p).2 = v') := by
      ext c
      simp [v', Fin.ext_iff]
    rw [hfilter]
    refine (Finset.card_bij
      (fun (c : Fin φ.M) (hc : c ∈ Finset.univ.filter
          (fun c : Fin φ.M => ∃ p : Fin 3, (φ.clause c p).2 = v')) =>
        (c, Classical.choose ((Finset.mem_filter.mp hc).2)))
      (fun c hc => by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Classical.choose_spec ((Finset.mem_filter.mp hc).2)⟩)
      (fun c₁ _ c₂ _ h => Prod.ext_iff.mp h |>.1)
      (fun cp hcp => by
        rcases cp with ⟨c, p⟩
        rw [Finset.mem_filter] at hcp
        have hc : c ∈ Finset.univ.filter
            (fun c : Fin φ.M => ∃ p : Fin 3, (φ.clause c p).2 = v') := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, p, hcp.2⟩
        refine ⟨c, hc, Prod.ext rfl ?_⟩
        exact φ.distinct c ((Classical.choose_spec ((Finset.mem_filter.mp hc).2)).trans
          hcp.2.symm))).trans
      (φ.five v')

end SetCoverThreshold.MaxCover.MCT


