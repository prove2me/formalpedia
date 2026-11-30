-- Prove2me | Definitions.hex_f6.hex_6c.Def_CCT_SPC_U4
-- name    : CCT_SPC_U4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:47:21.530613+00:00
-- url     : https://prove2.me/theorems/f66cef1b-b517-5dca-9353-d0505b60ecf8
-- title:
--   Schedule-and-packing word program, support unit 4
-- statement:
--   Support unit 4 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPRT1`, `SPRT2`, `SPRT3`, `SPRT4`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_7a.hex_bd.Def_CCT_SPC_U3

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def aT : Fin NA := 0
def aH : Fin NA := 1
def aC : Fin NA := 2
def aB : Fin NA := 3
def aOS : Fin NA := 4
def aOA : Fin NA := 5
def aPart : Fin NA := 6
def aCard : Fin NA := 7
def aGP : Fin NA := 8
def aPO : Fin NA := 9
def aEF : Fin NA := 10
def aET : Fin NA := 11
def aEW : Fin NA := 12
def aRU : Fin NA := 13
def aRC : Fin NA := 14
def aRW : Fin NA := 15
def aFlag : Fin NA := 16
def aQS : Fin NA := 17
def aQA : Fin NA := 18
def aRS : Fin NA := 19
def aRA : Fin NA := 20
def aComp : Fin NA := 21
def aCol : Fin NA := 22
def aStk : Fin NA := 23
def aPtr : Fin NA := 24
def aFin : Fin NA := 25
def aAcc : Fin NA := 26
def aTch : Fin NA := 27
def aTmp : Fin NA := 28
def aX1 : Fin NA := 29
def aX2 : Fin NA := 30
def aX3 : Fin NA := 31

def vN : Fin NV := 40
def vM : Fin NV := 41
def vR : Fin NV := 42
def vD : Fin NV := 43
def tvT : Fin NV := 44
def vLN : Fin NV := 45
def vLD : Fin NV := 46
def vTH : Fin NV := 47
def tvONE : Fin NV := 48
def vNS : Fin NV := 49
def vNE : Fin NV := 50
def vNR : Fin NV := 51
def vGO : Fin NV := 52
def vL : Fin NV := 53
def vNP1 : Fin NV := 54

def Fr (vs : List (Fin NV)) (as : List (Fin NA)) (A B : ISt) : Prop :=
  (∀ x, x ∉ vs → B.v x = A.v x) ∧ (∀ t, t ∉ as → B.a t = A.a t) ∧ B.e = A.e

def scratchV (k : ℕ) : List (Fin NV) := (List.finRange NV).filter (fun x => x.val < k)

def Room (K N : ℕ) : Prop := 100 + 32 * N + 64 ≤ K

def CSRSpec (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (key st ord tmp : Fin NA) (vn vk : Fin NV),
    [key, st, ord, tmp].Nodup → 8 ≤ vn.val → 8 ≤ vk.val →
    ∀ (A : ISt) (N Kk : ℕ) (kf : ℕ → ℕ), A.v vn = N → A.v vk = Kk → A.v tvONE = 1 →
      (∀ i < N, A.a key i = kf i ∧ kf i < Kk) → Room K (N + Kk + 2) →
      IRuns K (csr key st ord tmp vn vk) A (500 * (N + Kk + 1))
        (fun B => Fr (scratchV 8) [st, ord, tmp] A B ∧
          (∀ c ≤ Kk, B.a st c = (((List.range N).filter (fun i => kf i < c)).length : ℤ)) ∧
          ∀ c < Kk, (List.range' (B.a st c).toNat ((B.a st (c + 1)).toNat - (B.a st c).toNat)).map
            (fun j => (B.a ord j).toNat) = (List.range N).filter (fun i => kf i = c))

section Math

variable (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop)

def wsum (p : ℕ → ℕ) (u y : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if T j = u ∧ p (H j) = y then Cp j else 0

def RepMap (p : ℕ → ℕ) : Prop := ∀ v < n, p v < n ∧ p (p v) = p v

def IsRep (p : ℕ → ℕ) (x : ℕ) : Prop := x < n ∧ p x = x

def bcard (p : ℕ → ℕ) (x : ℕ) : ℕ := ((Finset.range n).filter (fun v => p v = x)).card

def QE (p : ℕ → ℕ) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ u < n, p u = x ∧ thr (wsum m T H Cp p u y)

def MR (p : ℕ → ℕ) (x y : ℕ) : Prop :=
  Relation.ReflTransGen (QE n m T H Cp thr p) x y ∧ Relation.ReflTransGen (QE n m T H Cp thr p) y x

def Heavy (p : ℕ → ℕ) (x h : ℕ) : Prop :=
  IsRep n p h ∧ MR n m T H Cp thr p x h ∧
    ∀ y, IsRep n p y → MR n m T H Cp thr p x y →
      bcard n p y < bcard n p h ∨ (bcard n p y = bcard n p h ∧ h ≤ y)

def MergeMap (p p' : ℕ → ℕ) : Prop := ∀ v < n, Heavy n m T H Cp thr p (p v) (p' v)

def GenuineAt (p : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ y, IsRep n p y ∧ y ≠ x ∧ MR n m T H Cp thr p x y

def SourceAt (p : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ y z, IsRep n p y → IsRep n p z → MR n m T H Cp thr p x z → QE n m T H Cp thr p y z →
    MR n m T H Cp thr p x y

noncomputable def newSrc (p : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun h => IsRep n p h ∧ Heavy n m T H Cp thr p h h ∧
    GenuineAt n m T H Cp thr p h ∧ SourceAt n m T H Cp thr p h)

def JoinParents (p p' : ℕ → ℕ) (gp : ℕ → ℤ) : Prop :=
  ∃ (par dep : ℕ → ℕ), ∀ x, IsRep n p x → p' x ≠ x →
    ∃ u < n, gp x = u ∧ p u = par x ∧ IsRep n p (par x) ∧ par x ≠ x ∧
      MR n m T H Cp thr p x (par x) ∧ thr (wsum m T H Cp p u x) ∧
      (p' (par x) = par x ∨ dep (par x) < dep x) ∧ (p' (par x) ≠ par x → dep (par x) < dep x)

def RecordsOK (p : ℕ → ℕ) (NR : ℕ) (ru rc rw : ℕ → ℕ) : Prop :=
  ((List.range NR).map (fun i => (ru i, rc i))).Nodup ∧
  (∀ i < NR, rw i = wsum m T H Cp p (ru i) (rc i)) ∧
  ∀ u y, (u < n ∧ IsRep n p y ∧ y ≠ p u ∧ 0 < wsum m T H Cp p u y) ↔ ∃ i < NR, ru i = u ∧ rc i = y

end Math

structure ArcsIn (A : ISt) (n m d LN LD : ℕ) (T H Cp : ℕ → ℕ) : Prop where
  vn : A.v vN = n
  vm : A.v vM = m
  vd : A.v vD = d
  vth : A.v vTH = 4 * d * LD
  vln : A.v vLN = LN
  vone : A.v tvONE = 1
  vnp1 : A.v vNP1 = n + 1
  arcs : ∀ j < m, A.a aT j = T j ∧ A.a aH j = H j ∧ A.a aC j = Cp j ∧ T j < n ∧ H j < n
  csr : (∀ c ≤ n, A.a aOS c = (((List.range m).filter (fun i => T i < c)).length : ℤ)) ∧
    ∀ c < n, (List.range' (A.a aOS c).toNat ((A.a aOS (c + 1)).toNat - (A.a aOS c).toNat)).map
      (fun j => (A.a aOA j).toNat) = (List.range m).filter (fun i => T i = c)

def thrOf (LN LD d : ℕ) (w : ℕ) : Prop := (LN : ℤ) < 4 * d * LD * w

def RoundRoom (K n m d LN LD : ℕ) (Cp : ℕ → ℕ) : Prop :=
  Room K (8 * (n + m) + 16) ∧
    LN + 4 * d * LD * (∑ j ∈ Finset.range m, Cp j) + (n + 1) * (∑ j ∈ Finset.range m, Cp j + 1) +
      8 * (n + m) + 16 ≤ K

def roundArrs : List (Fin NA) :=
  [aPart, aCard, aGP, aPO, aEF, aET, aEW, aRU, aRC, aRW, aFlag, aQS, aQA, aRS, aRA, aComp, aCol,
   aStk, aPtr, aFin, aAcc, aTch, aTmp, aX1, aX2, aX3]

def RoundSpec (round : HS) : Prop :=
  ∀ (K n m d LN LD : ℕ) (T H Cp : ℕ → ℕ) (A : ISt) (p : ℕ → ℕ),
    ArcsIn A n m d LN LD T H Cp → RoundRoom K n m d LN LD Cp → 1 ≤ d → 1 ≤ n → RepMap n p →
    (∀ v < n, A.a aPart v = p v) → (∀ x < n, p x = x → A.a aCard x = bcard n p x) →
    IRuns K round A (20000 * (n + m + 1))
      (fun B => Fr ((scratchV 40) ++ [vNS, vNE, vNR]) roundArrs A B ∧
        ∃ p' : ℕ → ℕ, RepMap n p' ∧ MergeMap n m T H Cp (thrOf LN LD d) p p' ∧
          (∀ v < n, B.a aPart v = p' v) ∧ (∀ v < n, B.a aPO v = p v) ∧
          (∀ x < n, p' x = x → B.a aCard x = bcard n p' x) ∧
          JoinParents n m T H Cp (thrOf LN LD d) p p' (B.a aGP) ∧
          (∀ x < n, ¬ (IsRep n p x ∧ p' x ≠ x) → B.a aGP x = A.a aGP x) ∧
          B.v vNS = ((newSrc n m T H Cp (thrOf LN LD d) p).card : ℤ) ∧
          ((Finset.range n).filter (fun x => p' x = x)).card +
            (newSrc n m T H Cp (thrOf LN LD d) p).card ≤
            ((Finset.range n).filter (fun x => p x = x)).card ∧

          (∃ NR : ℕ, B.v vNR = NR ∧ NR ≤ m ∧
            RecordsOK n m T H Cp p NR (fun i => (B.a aRU i).toNat) (fun i => (B.a aRC i).toNat)
              (fun i => (B.a aRW i).toNat) ∧
            ∀ i < NR, 0 ≤ B.a aRU i ∧ 0 ≤ B.a aRC i ∧ 0 ≤ B.a aRW i) ∧
          (∀ x < n, p' x = x → (B.a aFlag x = 0 ∨ B.a aFlag x = 1) ∧
            (B.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) p x)))

def SCCSpec (scc : HS) : Prop :=
  ∀ (K n NE : ℕ) (A : ISt) (isNode : ℕ → Prop) (ef et : ℕ → ℕ),
    A.v vN = n → A.v vNE = NE → A.v tvONE = 1 → Room K (4 * (n + NE) + 8) →
    (∀ x < n, (A.a aPart x = x ↔ isNode x)) →
    (∀ i < NE, A.a aEF i = ef i ∧ A.a aET i = et i ∧ ef i < n ∧ et i < n ∧ isNode (ef i) ∧
      isNode (et i)) →
    (∀ c ≤ n, A.a aQS c = (((List.range NE).filter (fun i => ef i < c)).length : ℤ)) →
    (∀ c < n, (List.range' (A.a aQS c).toNat ((A.a aQS (c + 1)).toNat - (A.a aQS c).toNat)).map
      (fun j => (A.a aQA j).toNat) = (List.range NE).filter (fun i => ef i = c)) →
    (∀ c ≤ n, A.a aRS c = (((List.range NE).filter (fun i => et i < c)).length : ℤ)) →
    (∀ c < n, (List.range' (A.a aRS c).toNat ((A.a aRS (c + 1)).toNat - (A.a aRS c).toNat)).map
      (fun j => (A.a aRA j).toNat) = (List.range NE).filter (fun i => et i = c)) →
    IRuns K scc A (5000 * (n + NE + 1))
      (fun B => Fr ((scratchV 20).filter (fun x => 8 ≤ x.val)) [aComp, aCol, aStk, aPtr, aFin] A B ∧
        let E : ℕ → ℕ → Prop := fun x y => ∃ i < NE, ef i = x ∧ et i = y
        ∀ x < n, isNode x →
          (∃ c : ℕ, B.a aComp x = c ∧ c < n ∧ isNode c ∧
            Relation.ReflTransGen E x c ∧ Relation.ReflTransGen E c x) ∧
          ∀ y < n, isNode y →
            (B.a aComp x = B.a aComp y ↔ Relation.ReflTransGen E x y ∧ Relation.ReflTransGen E y x))

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def SortSpec (sort : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (kk pm s1 s2 : Fin NA) (vn : Fin NV), [kk, pm, s1, s2].Nodup → 10 ≤ vn.val →
    ∀ (A : ISt) (N Kmax : ℕ) (kf : ℕ → ℕ), A.v vn = N → A.v tvONE = 1 →
      (∀ i < N, A.a kk i = kf i ∧ kf i < Kmax) → Room K (2 * N + Kmax + 4) →
      IRuns K (sort kk pm s1 s2 vn) A (1000 * (N + 1) * (Nat.size N + 1))
        (fun B => Fr (scratchV 10) [pm, s1, s2] A B ∧
          ∃ σ : ℕ → ℕ, (∀ j < N, B.a pm j = σ j ∧ σ j < N) ∧
            ((List.range N).map σ).Nodup ∧
            ∀ j1 j2, j1 < j2 → j2 < N → kf (σ j1) ≤ kf (σ j2))

def GreedySpec (greedy : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA →
    Fin NV → Fin NV → Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (gs gm out s1 s2 s3 s4 : Fin NA) (vm vd vc : Fin NV),
    [gs, gm, out, s1, s2, s3, s4].Nodup → 20 ≤ vm.val → 20 ≤ vd.val → 20 ≤ vc.val →
    vm ≠ vc → vd ≠ vc → vm ≠ vd →
    ∀ (A : ISt) (n M d : ℕ) (start : ℕ → ℕ) (mem : ℕ → ℕ),
      A.v vN = n → A.v vm = M → A.v vd = d → 1 ≤ d → A.v tvONE = 1 →
      (∀ g < M, A.a gs g = start g ∧ start g + d ≤ M * d) →
      (∀ k < M * d, A.a gm k = mem k ∧ mem k < n) →
      (∀ g < M, ∀ k1 < d, ∀ k2 < d, mem (start g + k1) = mem (start g + k2) → k1 = k2) →
      Room K (4 * (n + M * d) + 8) →
      IRuns K (greedy gs gm out s1 s2 s3 s4 vm vd vc) A (5000 * (n + M * d + 1))
        (fun B => Fr (scratchV 20 ++ [vc]) [out, s1, s2, s3, s4] A B ∧
          ∃ gl : List ℕ, B.v vc = gl.length ∧ (∀ k < gl.length, B.a out k = gl.getD k 0) ∧
            Greedy (Finset.range n)
              ((List.range M).map (fun g => ((List.range d).map (fun k => mem (start g + k))).toFinset))
              gl)

def TreeSpec (tree : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA →
    Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (pa bm mk s1 s2 s3 s4 s5 : Fin NA) (vt : Fin NV),
    [pa, bm, mk, s1, s2, s3, s4, s5].Nodup → 30 ≤ vt.val →
    ∀ (A : ISt) (n t : ℕ) (par bb : ℕ → ℕ) (dep : ℕ → ℕ), A.v vN = n → A.v vNP1 = n + 1 →
      A.v vt = t → A.v tvONE = 1 →
      (∀ v < n, A.a pa v = par v ∧ par v ≤ n ∧ (par v < n → dep (par v) < dep v)) →
      (∀ v < n, A.a bm v = bb v) → Room K (4 * n + 8) → 4 * (∑ v ∈ Finset.range n, bb v) + 8 ≤ K →
      IRuns K (tree pa bm mk s1 s2 s3 s4 s5 vt) A (5000 * (n + 1))
        (fun B => Fr (scratchV 30) [mk, s1, s2, s3, s4, s5] A B ∧
          ∃ ret : ℕ → ℕ,
            let s : ℕ → ℕ := fun v =>
              (if v = n then 0 else bb v) + ∑ u ∈ (Finset.range n).filter (fun u => par u = v), ret u
            (∀ v ≤ n, ret v = if t < s v then 0 else s v) ∧
            ∀ v < n, B.a mk v = if t < s v then 1 else 0)

section FinalMath

variable (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop)

def UnchSrc (p p' : ℕ → ℕ) (r x : ℕ) : Prop :=
  IsRep n p x ∧ p' x = x ∧ ¬ GenuineAt n m T H Cp thr p x ∧ SourceAt n m T H Cp thr p x ∧ p r ≠ x

def SortedTl (p : ℕ → ℕ) (x : ℕ) (xs : List ℕ) : Prop :=
  xs.Nodup ∧ (∀ u, u ∈ xs ↔ (u < n ∧ p u ≠ x ∧ 0 < wsum m T H Cp p u x)) ∧
    xs.Pairwise (fun u v => wsum m T H Cp p v x ≤ wsum m T H Cp p u x)

end FinalMath

def aPr : Fin NA := aX3

open Classical in

def FinalSpec (fin : HS) : Prop :=
  ∀ (K n m d LN LD r : ℕ) (T H Cp : ℕ → ℕ) (A : ISt) (p p' : ℕ → ℕ) (NR : ℕ),
    ArcsIn A n m d LN LD T H Cp → RoundRoom K n m d LN LD Cp → 1 ≤ d → 2 ≤ n →
    A.v vR = r → r < n →
    RepMap n p → RepMap n p' → MergeMap n m T H Cp (thrOf LN LD d) p p' →
    (∀ v < n, A.a aPO v = p v) → (∀ v < n, A.a aPart v = p' v) →
    A.v vNR = NR → NR ≤ m →
    RecordsOK n m T H Cp p NR (fun i => (A.a aRU i).toNat) (fun i => (A.a aRC i).toNat)
      (fun i => (A.a aRW i).toNat) → (∀ i < NR, 0 ≤ A.a aRU i ∧ 0 ≤ A.a aRC i ∧ 0 ≤ A.a aRW i) →
    (∀ x < n, p' x = x → (A.a aFlag x = 0 ∨ A.a aFlag x = 1) ∧
      (A.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) p x)) →
    IRuns K fin A (10000 * (n + m + 1) * (Nat.size (n + m) + 1))
      (fun B => Fr (scratchV 40) (roundArrs.filter (fun t => t ≠ aPart ∧ t ≠ aPO)) A B ∧
        (∀ v < n, ¬ (p' v = v) → B.a aGP v = A.a aGP v) ∧
        ∃ (tl : ℕ → List ℕ) (gl : List ℕ),
          let thr := thrOf LN LD d
          let U : List ℕ := (List.range n).filter (fun x => UnchSrc n m T H Cp thr p p' r x)
          (∀ x ∈ U, SortedTl n m T H Cp p x (tl x)) ∧
          Greedy (Finset.range n) (U.flatMap (fun x => fullGroups d (tl x))) gl ∧
          (∀ q < n, p' q = q →
            (SourceAt n m T H Cp thr p q → B.a aGP q = n) ∧
            (¬ SourceAt n m T H Cp thr p q → ∃ u < n, B.a aGP q = u ∧ ∃ a c, IsRep n p a ∧
              IsRep n p c ∧ p u = a ∧ p' a ≠ q ∧ p' c = q ∧ thr (wsum m T H Cp p u c))) ∧
          ∀ v < n, B.a aPr v =
            if (v ∈ newSrc n m T H Cp thr p ∧ p' r ≠ v) ∨ (v ∈ gl ∧ v ≠ r) then 1 else 0)

open Classical in

structure TRunOK (G : IntegerInput) (r d : ℕ) (L : ℚ) (n m : ℕ) (T H Cp : ℕ → ℕ)
    (R : ℕ) (ps : ℕ → ℕ → ℕ) (gp : ℕ → ℤ) (tl : ℕ → List ℕ) (gl : List ℕ) : Prop where
  hn : G.n = n
  hm : G.arcs.length = m
  harcs : ∀ j < m, G.arcs[j]! = ⟨T j, H j, Cp j⟩
  hprep : Prepared G.network r
  hd : 1 ≤ d
  hdn : d ≤ n
  hL : 0 < L
  hR : 1 ≤ R
  ps0 : ∀ v < n, ps 0 v = v
  rep : ∀ i ≤ R, RepMap n (ps i)
  merge : ∀ i < R, MergeMap n m T H Cp (thrOf L.num.toNat L.den d) (ps i) (ps (i + 1))
  cont : ∀ i, 1 ≤ i → i < R → n / d < (newSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (i - 1))).card
  stop : (newSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1))).card ≤ n / d
  joins : ∀ i < R, JoinParents n m T H Cp (thrOf L.num.toNat L.den d) (ps i) (ps (i + 1)) gp
  tails : ∀ x, UnchSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) (ps R) r x →
    SortedTl n m T H Cp (ps (R - 1)) x (tl x)
  greedy : Greedy (Finset.range n)
    (((List.range n).filter (fun x => UnchSrc n m T H Cp (thrOf L.num.toNat L.den d)
      (ps (R - 1)) (ps R) r x)).flatMap (fun x => fullGroups d (tl x))) gl
  finals : ∀ q < n, ps R q = q →
    (SourceAt n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) q → gp q = n) ∧
    (¬ SourceAt n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) q → ∃ u < n, gp q = u ∧
      ∃ a c, IsRep n (ps (R - 1)) a ∧ IsRep n (ps (R - 1)) c ∧ ps (R - 1) u = a ∧ ps R a ≠ q ∧
        ps R c = q ∧ thrOf L.num.toNat L.den d (wsum m T H Cp (ps (R - 1)) u c))

def GuideAcyclic : Prop :=
  ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (n m : ℕ) (T H Cp : ℕ → ℕ) (R : ℕ) (ps : ℕ → ℕ → ℕ)
    (gp : ℕ → ℤ) (tl : ℕ → List ℕ) (gl : List ℕ),
    TRunOK G r d L n m T H Cp R ps gp tl gl →
    ∃ dep : ℕ → ℕ, ∀ v < n, 0 ≤ gp v ∧ (gp v).toNat ≤ n ∧
      ((gp v).toNat < n → dep (gp v).toNat < dep v)

open Classical in

def RunLegal : Prop :=
  ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (n m : ℕ) (T H Cp : ℕ → ℕ) (R : ℕ)
    (ps : ℕ → ℕ → ℕ) (gp : ℕ → ℤ) (tl : ℕ → List ℕ) (gl : List ℕ) (ret : ℕ → ℕ),
    TRunOK G r d L n m T H Cp R ps gp tl gl → 1 ≤ t →
    (let par : ℕ → ℕ := fun v => (gp v).toNat
     let s : ℕ → ℕ := fun v =>
       (if v = n then 0 else b v) + ∑ u ∈ (Finset.range n).filter (fun u => par u = v), ret u
     ∀ v ≤ n, ret v = if t < s v then 0 else s v) →
    ∃ c, LegalConstruction G.network r d L b t c ∧
      c.terminals G.network r ((L : ℝ) / (4 * d)) b t =
        (Finset.range n).filter (fun v =>
          let par : ℕ → ℕ := fun v => (gp v).toNat
          let s : ℕ → ℕ := fun v =>
            (if v = n then 0 else b v) + ∑ u ∈ (Finset.range n).filter (fun u => par u = v), ret u
          (v ∈ newSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) ∧ ps R r ≠ v) ∨
            (v ∈ gl ∧ v ≠ r) ∨ (t < s v ∧ v ≠ r))

def RoundsLe : Prop :=
  ∀ (n m d : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (R : ℕ) (ps : ℕ → ℕ → ℕ),
    1 ≤ d → 1 ≤ n → (∀ v < n, ps 0 v = v) →
    (∀ i < R, ((Finset.range n).filter (fun x => ps (i + 1) x = x)).card +
      (newSrc n m T H Cp thr (ps i)).card ≤ ((Finset.range n).filter (fun x => ps i x = x)).card) →
    (∀ i, 1 ≤ i → i < R → n / d < (newSrc n m T H Cp thr (ps (i - 1))).card) →
    R ≤ d

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def csrProg (key st ord tmp : Fin NA) (vn vk : Fin NV) : HS :=
  seqs [ hfor 0 1 vk tvONE (seqs [.setc 2 0, .aset tmp 0 2]),
         hfor 0 1 vn tvONE (seqs [.aget 2 key 0, .aget 3 tmp 2, .add 3 3 tvONE, .aset tmp 2 3]),
         .setc 2 0, .setc 3 0, .aset st 3 2,
         hfor 0 1 vk tvONE (seqs [.aget 3 tmp 0, .aset tmp 0 2, .add 2 2 3, .add 4 0 tvONE, .aset st 4 2]),
         hfor 0 1 vn tvONE (seqs [.aget 2 key 0, .aget 3 tmp 2, .aset ord 3 0, .add 3 3 tvONE,
           .aset tmp 2 3]) ]

def csr_cnt (kf : ℕ → ℕ) (k c : ℕ) : ℕ := ((List.range k).filter (fun i => kf i = c)).length
def csr_pre (kf : ℕ → ℕ) (N c : ℕ) : ℕ := ((List.range N).filter (fun i => kf i < c)).length

theorem csr_cnt_succ (kf : ℕ → ℕ) (k c : ℕ) :
    csr_cnt kf (k + 1) c = csr_cnt kf k c + if kf k = c then 1 else 0 := by
  unfold csr_cnt; rw [List.range_succ, List.filter_append]
  by_cases h : kf k = c <;> simp [h]

theorem csr_cnt_mono (kf : ℕ → ℕ) (c : ℕ) {k k' : ℕ} (h : k ≤ k') : csr_cnt kf k c ≤ csr_cnt kf k' c := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [csr_cnt_succ]; omega

theorem csr_pre_succ (kf : ℕ → ℕ) (N c : ℕ) : csr_pre kf N (c + 1) = csr_pre kf N c + csr_cnt kf N c := by
  induction N with
  | zero => simp [csr_pre, csr_cnt]
  | succ N ih =>
    have e1 : csr_pre kf (N + 1) (c + 1) = csr_pre kf N (c + 1) + if kf N < c + 1 then 1 else 0 := by
      unfold csr_pre; rw [List.range_succ, List.filter_append]
      by_cases h : kf N < c + 1
      · have h' : kf N ≤ c := by omega
        simp [List.filter_cons, h, h']
      · have h' : ¬ kf N ≤ c := by omega
        simp [List.filter_cons, h, h']
    have e2 : csr_pre kf (N + 1) c = csr_pre kf N c + if kf N < c then 1 else 0 := by
      unfold csr_pre; rw [List.range_succ, List.filter_append]
      by_cases h : kf N < c <;> simp [h]
    rw [e1, e2, csr_cnt_succ, ih]
    split_ifs <;> omega

theorem csr_pre_zero (kf : ℕ → ℕ) (N : ℕ) : csr_pre kf N 0 = 0 := by simp [csr_pre]

theorem csr_pre_mono (kf : ℕ → ℕ) (N : ℕ) {c c' : ℕ} (h : c ≤ c') : csr_pre kf N c ≤ csr_pre kf N c' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [csr_pre_succ]; omega

theorem csr_pre_le (kf : ℕ → ℕ) (N c : ℕ) : csr_pre kf N c ≤ N := by
  unfold csr_pre
  exact (List.length_filter_le _ _).trans (by simp)

theorem csr_iwin (K i : ℕ) (h : 100 + 32 * i + 32 ≤ K) : IWin K (i : ℤ) :=
  ⟨by positivity, by exact_mod_cast h⟩

theorem csr_abs (K a : ℕ) (h : a ≤ K) : |(a : ℤ)| ≤ (K : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast h

theorem csr_one_ne (x : Fin NV) (hx : x.val < 8) : tvONE ≠ x := by
  intro h; subst h; exact absurd hx (by decide)

theorem csr_ph2_step (K : ℕ) (key tmp : Fin NA) (B : ISt) (k c0 v : ℕ)
    (hk : B.v 0 = k) (hone : B.v tvONE = 1) (hkey : B.a key k = c0) (htmp : B.a tmp c0 = v)
    (hw1 : 100 + 32 * k + 32 ≤ K) (hw2 : 100 + 32 * c0 + 32 ≤ K) (hv : v + 1 ≤ K) :
    IRuns K (seqs [.aget 2 key 0, .aget 3 tmp 2, .add 3 3 tvONE, .aset tmp 2 3]) B (30 + (30 + (1 + (30 + 0))))
      (fun B' => B'.a = (B.seta tmp c0 ((v : ℤ) + 1)).a ∧ B'.e = B.e ∧
        ∀ x : Fin NV, x ≠ 2 → x ≠ 3 → B'.v x = B.v x) := by
  have o2 := csr_one_ne 2 (by decide)
  have o3 := csr_one_ne 3 (by decide)
  refine IRuns.seqs_cons (IRuns.aget 2 key 0 B (by rw [hk]; exact csr_iwin K k hw1)) (fun B1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (IRuns.aget 3 tmp 2 _ (by simp [hk, hkey]; exact csr_iwin K c0 hw2))
    (fun B2 e2 => ?_)
  subst e2
  refine IRuns.seqs_cons (IRuns.add 3 3 tvONE _ (by simp [hk, hkey, htmp, o2, o3, hone]; exact csr_abs K (v + 1) hv |>.trans_eq' (by push_cast; ring)))
    (fun B3 e3 => ?_)
  subst e3
  refine IRuns.seqs_cons (IRuns.aset tmp 2 3 _ (by simp [hk, hkey]; exact csr_iwin K c0 hw2))
    (fun B4 e4 => ?_)
  subst e4
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B5 e5 => ?_)
  subst e5
  refine ⟨?_, rfl, fun x h2 h3 => by simp [h2, h3]⟩
  simp [ISt.seta, hk, hkey, htmp, o2, o3, hone]

theorem csr_ph1_step (K : ℕ) (tmp : Fin NA) (B : ISt) (k : ℕ)
    (hk : B.v 0 = k) (hw : 100 + 32 * k + 32 ≤ K) :
    IRuns K (seqs [.setc 2 0, .aset tmp 0 2]) B (cC 0 + (30 + 0))
      (fun B' => B'.a = (B.seta tmp k 0).a ∧ B'.e = B.e ∧ ∀ x : Fin NV, x ≠ 2 → B'.v x = B.v x) := by
  refine IRuns.seqs_cons (IRuns.setc 2 0 B (by simp)) (fun B1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (IRuns.aset tmp 0 2 _ (by simp [hk]; exact csr_iwin K k hw)) (fun B2 e2 => ?_)
  subst e2
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B3 e3 => ?_)
  subst e3
  refine ⟨?_, rfl, fun x h2 => by simp [h2]⟩
  simp [ISt.seta, hk]

theorem csr_ph3_step (K : ℕ) (st tmp : Fin NA) (B : ISt) (k s y : ℕ)
    (hk : B.v 0 = k) (hone : B.v tvONE = 1) (hs : B.v 2 = s) (htmp : B.a tmp k = y)
    (hw : 100 + 32 * (k + 1) + 32 ≤ K) (hsy : s + y ≤ K) :
    IRuns K (seqs [.aget 3 tmp 0, .aset tmp 0 2, .add 2 2 3, .add 4 0 tvONE, .aset st 4 2]) B
      (30 + (30 + (1 + (1 + (30 + 0)))))
      (fun B' => B'.a = ((B.seta tmp k s).seta st (k + 1) ((s : ℤ) + y)).a ∧ B'.e = B.e ∧
        B'.v 2 = (s : ℤ) + y ∧ ∀ x : Fin NV, x ≠ 2 → x ≠ 3 → x ≠ 4 → B'.v x = B.v x) := by
  have o2 := csr_one_ne 2 (by decide)
  have o3 := csr_one_ne 3 (by decide)
  have o4 := csr_one_ne 4 (by decide)
  have hw0 : 100 + 32 * k + 32 ≤ K := by omega
  refine IRuns.seqs_cons (IRuns.aget 3 tmp 0 B (by rw [hk]; exact csr_iwin K k hw0)) (fun B1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (IRuns.aset tmp 0 2 _ (by simp [hk]; exact csr_iwin K k hw0)) (fun B2 e2 => ?_)
  subst e2
  refine IRuns.seqs_cons (IRuns.add 2 2 3 _ (by
    simp [hk, hs, htmp]; exact csr_abs K (s + y) hsy |>.trans_eq' (by push_cast; ring)))
    (fun B3 e3 => ?_)
  subst e3
  refine IRuns.seqs_cons (IRuns.add 4 0 tvONE _ (by
    simp [hk, o2, o3, o4, hone]; exact csr_abs K (k + 1) (by omega) |>.trans_eq' (by push_cast; ring)))
    (fun B4 e4 => ?_)
  subst e4
  refine IRuns.seqs_cons (IRuns.aset st 4 2 _ (by
    simp [hk, o2, o3, o4, hone]
    have := csr_iwin K (k + 1) hw; push_cast at this; exact this)) (fun B5 e5 => ?_)
  subst e5
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B6 e6 => ?_)
  subst e6
  refine ⟨?_, rfl, by simp [hk, hs, htmp], fun x h2 h3 h4 => by simp [h2, h3, h4]⟩
  simp [ISt.seta, hk, hs, htmp, o2, o3, o4, hone]

theorem csr_ph4_step (K : ℕ) (key ord tmp : Fin NA) (B : ISt) (k c0 y : ℕ)
    (hk : B.v 0 = k) (hone : B.v tvONE = 1) (hkey : B.a key k = c0) (htmp : B.a tmp c0 = y)
    (hw1 : 100 + 32 * k + 32 ≤ K) (hw2 : 100 + 32 * c0 + 32 ≤ K) (hw3 : 100 + 32 * y + 32 ≤ K)
    (hv : y + 1 ≤ K) :
    IRuns K (seqs [.aget 2 key 0, .aget 3 tmp 2, .aset ord 3 0, .add 3 3 tvONE, .aset tmp 2 3]) B
      (30 + (30 + (30 + (1 + (30 + 0)))))
      (fun B' => B'.a = ((B.seta ord y k).seta tmp c0 ((y : ℤ) + 1)).a ∧ B'.e = B.e ∧
        ∀ x : Fin NV, x ≠ 2 → x ≠ 3 → B'.v x = B.v x) := by
  have o2 := csr_one_ne 2 (by decide)
  have o3 := csr_one_ne 3 (by decide)
  refine IRuns.seqs_cons (IRuns.aget 2 key 0 B (by rw [hk]; exact csr_iwin K k hw1)) (fun B1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (IRuns.aget 3 tmp 2 _ (by simp [hk, hkey]; exact csr_iwin K c0 hw2))
    (fun B2 e2 => ?_)
  subst e2
  refine IRuns.seqs_cons (IRuns.aset ord 3 0 _ (by simp [hk, hkey, htmp]; exact csr_iwin K y hw3))
    (fun B3 e3 => ?_)
  subst e3
  refine IRuns.seqs_cons (IRuns.add 3 3 tvONE _ (by
    simp [hk, hkey, htmp, o2, o3, hone]; exact csr_abs K (y + 1) hv |>.trans_eq' (by push_cast; ring)))
    (fun B4 e4 => ?_)
  subst e4
  refine IRuns.seqs_cons (IRuns.aset tmp 2 3 _ (by simp [hk, hkey]; exact csr_iwin K c0 hw2))
    (fun B5 e5 => ?_)
  subst e5
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B6 e6 => ?_)
  subst e6
  refine ⟨?_, rfl, fun x h2 h3 => by simp [h2, h3]⟩
  simp [ISt.seta, hk, hkey, htmp, o2, o3, hone]

def csr_fr (st ord tmp : Fin NA) (A B : ISt) : Prop :=
  (∀ x : Fin NV, 8 ≤ x.val → B.v x = A.v x) ∧ (∀ t, t ≠ st → t ≠ ord → t ≠ tmp → B.a t = A.a t) ∧
    B.e = A.e

theorem csr_fr_refl (st ord tmp : Fin NA) (A : ISt) : csr_fr st ord tmp A A :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩

theorem csr_fr_trans {st ord tmp : Fin NA} {A B C : ISt} (h1 : csr_fr st ord tmp A B)
    (h2 : csr_fr st ord tmp B C) : csr_fr st ord tmp A C :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), fun t a b c => (h2.2.1 t a b c).trans (h1.2.1 t a b c),
    h2.2.2.trans h1.2.2⟩

theorem csr_ne_small (x : Fin NV) (hx : 8 ≤ x.val) (y : Fin NV) (hy : y.val < 8) : x ≠ y := by
  intro h; subst h; omega

theorem csr_fr_setv {st ord tmp : Fin NA} {A B : ISt} (h : csr_fr st ord tmp A B) (x : Fin NV)
    (hx : x.val < 8) (w : ℤ) : csr_fr st ord tmp A (B.setv x w) :=
  ⟨fun y hy => by simp [csr_ne_small y hy x hx]; exact h.1 y hy, fun t a b c => h.2.1 t a b c, h.2.2⟩

theorem csr_seta_other (B : ISt) (u t : Fin NA) (i : ℕ) (w : ℤ) (h : t ≠ u) :
    (B.seta u i w).a t = B.a t := by
  funext l; simp [h]

theorem csr_fr_Fr {st ord tmp : Fin NA} {A B : ISt} (h : csr_fr st ord tmp A B) :
    Fr (scratchV 8) [st, ord, tmp] A B := by
  refine ⟨fun x hx => h.1 x ?_, fun t ht => ?_, h.2.2⟩
  · simp only [scratchV, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    exact h.2.1 t ht.1 ht.2.1 ht.2.2

theorem csr_ph1 (K : ℕ) (st ord tmp : Fin NA) (vk : Fin NV) (hvk : 8 ≤ vk.val) (A : ISt) (Kk : ℕ)
    (hKk : A.v vk = Kk) (hone : A.v tvONE = 1) (hroom : 100 + 32 * Kk + 64 ≤ K) (hot : ord ≠ tmp)
    (hst : st ≠ tmp) :
    IRuns K (hfor 0 1 vk tvONE (seqs [.setc 2 0, .aset tmp 0 2])) A (Kk * (cC 0 + (30 + 0) + 7) + 10)
      (fun B => csr_fr st ord tmp A B ∧ ∀ c < Kk, B.a tmp c = 0) := by
  refine ifor_runs_le 0 1 vk tvONE (by decide) (csr_ne_small vk hvk 0 (by decide))
    (csr_ne_small vk hvk 1 (by decide)) _ Kk _ (fun k B => csr_fr st ord tmp A B ∧ ∀ c < k, B.a tmp c = 0)
    A hKk hone (csr_one_ne 0 (by decide)) (csr_one_ne 1 (by decide)) (by omega) ?_ ?_ ?_
  · intro k B w h
    exact ⟨⟨csr_fr_setv h.1 0 (by decide) w, h.2⟩, ⟨csr_fr_setv h.1 1 (by decide) w, h.2⟩⟩
  · exact ⟨csr_fr_refl _ _ _ _, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  · intro k hk B hI hi hc ho
    refine (csr_ph1_step K tmp B k hi (by omega)).mono (le_refl _) (fun B' hB' => ?_)
    obtain ⟨ha, he, hv⟩ := hB'
    refine ⟨⟨csr_fr_trans hI.1 ⟨fun x hx => hv x (csr_ne_small x hx 2 (by decide)),
      fun t _ _ h3 => by rw [ha]; exact csr_seta_other B tmp t k 0 h3, he⟩, fun c hc' => ?_⟩,
      by rw [hv 0 (by decide)]; exact hi, by rw [hv 1 (by decide)]; exact hc,
      by rw [hv tvONE (csr_one_ne 2 (by decide))]; exact ho⟩
    rw [ha]; simp only [ISt.seta_a, true_and]
    by_cases hck : c = k
    · simp [hck]
    · rw [if_neg hck]; exact hI.2 c (by omega)

theorem csr_ph2 (K : ℕ) (key st ord tmp : Fin NA) (vn : Fin NV) (hvn : 8 ≤ vn.val) (A : ISt)
    (N Kk : ℕ) (kf : ℕ → ℕ) (hN : A.v vn = N) (hone : A.v tvONE = 1)
    (hkey : ∀ i < N, A.a key i = kf i ∧ kf i < Kk) (hroom : 100 + 32 * (N + Kk + 2) + 64 ≤ K)
    (hks : key ≠ st) (hko : key ≠ ord) (hkt : key ≠ tmp) (hz : ∀ c < Kk, A.a tmp c = 0) :
    IRuns K (hfor 0 1 vn tvONE (seqs [.aget 2 key 0, .aget 3 tmp 2, .add 3 3 tvONE, .aset tmp 2 3])) A
      (N * (30 + (30 + (1 + (30 + 0))) + 7) + 10)
      (fun B => csr_fr st ord tmp A B ∧ ∀ c < Kk, B.a tmp c = csr_cnt kf N c) := by
  refine ifor_runs_le 0 1 vn tvONE (by decide) (csr_ne_small vn hvn 0 (by decide))
    (csr_ne_small vn hvn 1 (by decide)) _ N _
    (fun k B => csr_fr st ord tmp A B ∧ ∀ c < Kk, B.a tmp c = csr_cnt kf k c)
    A hN hone (csr_one_ne 0 (by decide)) (csr_one_ne 1 (by decide)) (by omega) ?_ ?_ ?_
  · intro k B w h
    exact ⟨⟨csr_fr_setv h.1 0 (by decide) w, h.2⟩, ⟨csr_fr_setv h.1 1 (by decide) w, h.2⟩⟩
  · exact ⟨csr_fr_refl _ _ _ _, fun c hc => by rw [hz c hc]; simp [csr_cnt]⟩
  · intro k hk B hI hi hc ho
    obtain ⟨hk1, hk2⟩ := hkey k hk
    have hbk : B.a key k = kf k := by rw [hI.1.2.1 key hks hko hkt]; exact hk1
    have hcl : csr_cnt kf k (kf k) ≤ k := by
      unfold csr_cnt; exact (List.length_filter_le _ _).trans (by simp)
    refine (csr_ph2_step K key tmp B k (kf k) (csr_cnt kf k (kf k)) hi ho hbk (hI.2 _ hk2)
      (by omega) (by omega) (by omega)).mono (le_refl _) (fun B' hB' => ?_)
    obtain ⟨ha, he, hv⟩ := hB'
    refine ⟨⟨csr_fr_trans hI.1 ⟨fun x hx => hv x (csr_ne_small x hx 2 (by decide))
        (csr_ne_small x hx 3 (by decide)),
      fun t _ _ h3 => by rw [ha]; exact csr_seta_other B tmp t _ _ h3, he⟩, fun c hc' => ?_⟩,
      by rw [hv 0 (by decide) (by decide)]; exact hi, by rw [hv 1 (by decide) (by decide)]; exact hc,
      by rw [hv tvONE (csr_one_ne 2 (by decide)) (csr_one_ne 3 (by decide))]; exact ho⟩
    rw [ha]; simp only [ISt.seta_a, true_and]
    rw [csr_cnt_succ]
    by_cases hck : c = kf k
    · subst hck; simp
    · rw [if_neg hck, hI.2 c hc', if_neg (Ne.symm hck)]; simp

theorem csr_ph3 (K : ℕ) (st ord tmp : Fin NA) (vk : Fin NV) (hvk : 8 ≤ vk.val) (A : ISt)
    (N Kk : ℕ) (kf : ℕ → ℕ) (hKk : A.v vk = Kk) (hone : A.v tvONE = 1)
    (hroom : 100 + 32 * (N + Kk + 2) + 64 ≤ K) (hst : st ≠ tmp) (hso : st ≠ ord) (hot : ord ≠ tmp)
    (h2 : A.v 2 = 0) (hst0 : A.a st 0 = 0) (htmp : ∀ c < Kk, A.a tmp c = csr_cnt kf N c) :
    IRuns K (hfor 0 1 vk tvONE
        (seqs [.aget 3 tmp 0, .aset tmp 0 2, .add 2 2 3, .add 4 0 tvONE, .aset st 4 2])) A
      (Kk * (30 + (30 + (1 + (1 + (30 + 0)))) + 7) + 10)
      (fun B => csr_fr st ord tmp A B ∧ (∀ c ≤ Kk, B.a st c = csr_pre kf N c) ∧
        ∀ c < Kk, B.a tmp c = csr_pre kf N c) := by
  refine (ifor_runs_le 0 1 vk tvONE (by decide) (csr_ne_small vk hvk 0 (by decide))
    (csr_ne_small vk hvk 1 (by decide)) _ Kk _
    (fun k B => csr_fr st ord tmp A B ∧ B.v 2 = csr_pre kf N k ∧
      (∀ c ≤ k, B.a st c = csr_pre kf N c) ∧ (∀ c < k, B.a tmp c = csr_pre kf N c) ∧
      (∀ c, k ≤ c → c < Kk → B.a tmp c = csr_cnt kf N c))
    A hKk hone (csr_one_ne 0 (by decide)) (csr_one_ne 1 (by decide)) (by omega) ?_ ?_ ?_).mono
    (le_refl _) (fun B hB => ⟨hB.1, hB.2.2.1, hB.2.2.2.1⟩)
  · intro k B w h
    refine ⟨⟨csr_fr_setv h.1 0 (by decide) w, by simpa using h.2.1, h.2.2⟩,
      ⟨csr_fr_setv h.1 1 (by decide) w, by simpa using h.2.1, h.2.2⟩⟩
  · refine ⟨csr_fr_refl _ _ _ _, by rw [h2, csr_pre_zero]; simp, fun c hc => ?_,
      fun c hc => absurd hc (Nat.not_lt_zero _), fun c _ hc => htmp c hc⟩
    have : c = 0 := by omega
    subst this; rw [hst0, csr_pre_zero]; simp
  · intro k hk B hI hi hc ho
    obtain ⟨hfr, hs, hstc, htl, htr⟩ := hI
    have hpk := csr_pre_le kf N (k + 1)
    rw [csr_pre_succ] at hpk
    refine (csr_ph3_step K st tmp B k (csr_pre kf N k) (csr_cnt kf N k) hi ho hs (htr k le_rfl hk)
      (by omega) (by omega)).mono (le_refl _) (fun B' hB' => ?_)
    obtain ⟨ha, he, h2', hv⟩ := hB'
    refine ⟨⟨csr_fr_trans hfr ⟨fun x hx => hv x (csr_ne_small x hx 2 (by decide))
        (csr_ne_small x hx 3 (by decide)) (csr_ne_small x hx 4 (by decide)),
      fun t h1 _ h3 => by
        rw [ha, csr_seta_other _ st t _ _ h1, csr_seta_other _ tmp t _ _ h3], he⟩,
      by rw [h2', csr_pre_succ]; push_cast; ring, fun c hc' => ?_, fun c hc' => ?_, fun c h1 h2 => ?_⟩,
      by rw [hv 0 (by decide) (by decide) (by decide)]; exact hi,
      by rw [hv 1 (by decide) (by decide) (by decide)]; exact hc,
      by rw [hv tvONE (csr_one_ne 2 (by decide)) (csr_one_ne 3 (by decide)) (csr_one_ne 4 (by decide))]
         exact ho⟩
    · rw [ha]; simp only [ISt.seta_a, true_and]
      by_cases hck : c = k + 1
      · subst hck; simp [csr_pre_succ]
      · rw [if_neg hck, if_neg (fun h => hst h.1)]; exact hstc c (by omega)
    · rw [ha]; simp only [ISt.seta_a, true_and]
      rw [if_neg (fun h => hst.symm h.1)]
      by_cases hck : c = k
      · subst hck; simp
      · rw [if_neg hck]; exact htl c (by omega)
    · rw [ha]; simp only [ISt.seta_a, true_and]
      rw [if_neg (fun h => hst.symm h.1), if_neg (by omega)]
      exact htr c (by omega) h2

theorem csr_disj (kf : ℕ → ℕ) (N k c c0 j : ℕ) (hc : c ≠ c0) (hlt : csr_cnt kf k c0 < csr_cnt kf N c0)
    (hkN : k ≤ N) (hj1 : csr_pre kf N c ≤ j) (hj2 : j < csr_pre kf N c + csr_cnt kf k c) :
    j ≠ csr_pre kf N c0 + csr_cnt kf k c0 := by
  have hm := csr_cnt_mono kf c hkN
  rcases Nat.lt_or_gt_of_ne hc with h | h
  · have e1 := csr_pre_succ kf N c
    have e2 := csr_pre_mono kf N (show c + 1 ≤ c0 by omega)
    omega
  · have e1 := csr_pre_succ kf N c0
    have e2 := csr_pre_mono kf N (show c0 + 1 ≤ c by omega)
    omega

theorem csr_ph4 (K : ℕ) (key st ord tmp : Fin NA) (vn : Fin NV) (hvn : 8 ≤ vn.val) (A : ISt)
    (N Kk : ℕ) (kf : ℕ → ℕ) (hN : A.v vn = N) (hone : A.v tvONE = 1)
    (hkey : ∀ i < N, A.a key i = kf i ∧ kf i < Kk) (hroom : 100 + 32 * (N + Kk + 2) + 64 ≤ K)
    (hks : key ≠ st) (hko : key ≠ ord) (hkt : key ≠ tmp) (hst : st ≠ tmp) (hso : st ≠ ord)
    (hot : ord ≠ tmp)
    (hstc : ∀ c ≤ Kk, A.a st c = csr_pre kf N c) (htmp : ∀ c < Kk, A.a tmp c = csr_pre kf N c) :
    IRuns K (hfor 0 1 vn tvONE (seqs [.aget 2 key 0, .aget 3 tmp 2, .aset ord 3 0, .add 3 3 tvONE,
        .aset tmp 2 3])) A
      (N * (30 + (30 + (30 + (1 + (30 + 0)))) + 7) + 10)
      (fun B => csr_fr st ord tmp A B ∧ (∀ c ≤ Kk, B.a st c = csr_pre kf N c) ∧
        ∀ c < Kk, (List.range' (csr_pre kf N c) (csr_cnt kf N c)).map (fun j => (B.a ord j).toNat) =
          (List.range N).filter (fun i => kf i = c)) := by
  refine (ifor_runs_le 0 1 vn tvONE (by decide) (csr_ne_small vn hvn 0 (by decide))
    (csr_ne_small vn hvn 1 (by decide)) _ N _
    (fun k B => csr_fr st ord tmp A B ∧ (∀ c ≤ Kk, B.a st c = csr_pre kf N c) ∧
      (∀ c < Kk, B.a tmp c = csr_pre kf N c + csr_cnt kf k c) ∧
      ∀ c < Kk, (List.range' (csr_pre kf N c) (csr_cnt kf k c)).map (fun j => (B.a ord j).toNat) =
          (List.range k).filter (fun i => kf i = c))
    A hN hone (csr_one_ne 0 (by decide)) (csr_one_ne 1 (by decide)) (by omega) ?_ ?_ ?_).mono
    (le_refl _) (fun B hB => ⟨hB.1, hB.2.1, hB.2.2.2⟩)
  · intro k B w h
    exact ⟨⟨csr_fr_setv h.1 0 (by decide) w, h.2⟩, ⟨csr_fr_setv h.1 1 (by decide) w, h.2⟩⟩
  · refine ⟨csr_fr_refl _ _ _ _, hstc, fun c hc => by rw [htmp c hc]; simp [csr_cnt],
      fun c hc => by simp [csr_cnt]⟩
  · intro k hk B hI hi hc ho
    obtain ⟨hfr, hstB, htB, hlB⟩ := hI
    obtain ⟨hk1, hk2⟩ := hkey k hk
    set c0 := kf k with hc0
    have hbk : B.a key k = c0 := by rw [hfr.2.1 key hks hko hkt]; exact hk1
    have hlt : csr_cnt kf k c0 < csr_cnt kf N c0 := by
      have := csr_cnt_mono kf c0 (show k + 1 ≤ N by omega)
      rw [csr_cnt_succ, if_pos rfl] at this; omega
    have hps := csr_pre_succ kf N c0
    have hple := csr_pre_le kf N (c0 + 1)
    refine (csr_ph4_step K key ord tmp B k c0 (csr_pre kf N c0 + csr_cnt kf k c0) hi ho hbk
      (by rw [htB c0 hk2]; push_cast; ring) (by omega) (by omega) (by omega) (by omega)).mono
      (le_refl _) (fun B' hB' => ?_)
    obtain ⟨ha, he, hv⟩ := hB'
    refine ⟨⟨csr_fr_trans hfr ⟨fun x hx => hv x (csr_ne_small x hx 2 (by decide))
        (csr_ne_small x hx 3 (by decide)),
      fun t _ h2 h3 => by
        rw [ha, csr_seta_other _ tmp t _ _ h3, csr_seta_other _ ord t _ _ h2], he⟩,
      fun c hc' => ?_, fun c hc' => ?_, fun c hc' => ?_⟩,
      by rw [hv 0 (by decide) (by decide)]; exact hi, by rw [hv 1 (by decide) (by decide)]; exact hc,
      by rw [hv tvONE (csr_one_ne 2 (by decide)) (csr_one_ne 3 (by decide))]; exact ho⟩
    · rw [ha, csr_seta_other _ tmp st _ _ hst, csr_seta_other _ ord st _ _ hso]; exact hstB c hc'
    · rw [ha]; simp only [ISt.seta_a, true_and]
      rw [csr_cnt_succ]
      by_cases hck : c = c0
      · rw [if_pos hck, if_pos hck.symm, hck]; push_cast; ring
      · rw [if_neg hck, if_neg (Ne.symm hck), if_neg (fun h => hot h.1.symm)]
        rw [htB c hc']; simp
    · have hord : ∀ j, j ≠ csr_pre kf N c0 + csr_cnt kf k c0 →
          B'.a ord j = B.a ord j := by
        intro j hj
        rw [ha, csr_seta_other _ tmp ord _ _ hot]; simp only [ISt.seta_a, true_and]
        rw [if_neg hj]
      have hordy : B'.a ord (csr_pre kf N c0 + csr_cnt kf k c0) = k := by
        rw [ha, csr_seta_other _ tmp ord _ _ hot]; simp
      rw [csr_cnt_succ, List.range_succ, List.filter_append]
      by_cases hck : c = c0
      · subst hck
        rw [if_pos rfl, List.range'_concat]
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [show List.filter (fun i => decide (kf i = kf k)) [k] = [k] by simp]
        congr 1
        · rw [← hlB (kf k) hc']
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range'_1] at hj
          rw [hord j (by omega)]
        · rw [show csr_pre kf N (kf k) + 1 * csr_cnt kf k (kf k) =
            csr_pre kf N (kf k) + csr_cnt kf k (kf k) by ring, hordy]; simp
      · rw [if_neg (Ne.symm hck), Nat.add_zero,
          show List.filter (fun i => decide (kf i = c)) [k] = [] by simp [show ¬kf k = c from fun h => hck h.symm], List.append_nil]
        rw [← hlB c hc']
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range'_1] at hj
        rw [hord j (csr_disj kf N k c c0 j hck hlt (by omega) hj.1 hj.2)]

theorem csr_fr_seta_st {st ord tmp : Fin NA} {A B : ISt} (h : csr_fr st ord tmp A B) (i : ℕ) (w : ℤ) :
    csr_fr st ord tmp A (B.seta st i w) :=
  ⟨fun x hx => by simp only [ISt.seta_v]; exact h.1 x hx,
    fun t h1 h2 h3 => by rw [csr_seta_other _ st t _ _ h1]; exact h.2.1 t h1 h2 h3,
    by simp only [ISt.seta_e]; exact h.2.2⟩

theorem csr_main (K : ℕ) (key st ord tmp : Fin NA) (vn vk : Fin NV) (hvn : 8 ≤ vn.val)
    (hvk : 8 ≤ vk.val) (A : ISt) (N Kk : ℕ) (kf : ℕ → ℕ) (hN : A.v vn = N) (hKk : A.v vk = Kk)
    (hone : A.v tvONE = 1) (hkey : ∀ i < N, A.a key i = kf i ∧ kf i < Kk)
    (hroom : 100 + 32 * (N + Kk + 2) + 64 ≤ K) (hks : key ≠ st) (hko : key ≠ ord)
    (hkt : key ≠ tmp) (hst : st ≠ tmp) (hso : st ≠ ord) (hot : ord ≠ tmp) :
    IRuns K (csrProg key st ord tmp vn vk) A
      (Kk * (cC 0 + (30 + 0) + 7) + 10 + (N * (30 + (30 + (1 + (30 + 0))) + 7) + 10 +
        (cC 0 + (cC 0 + (30 + (Kk * (30 + (30 + (1 + (1 + (30 + 0)))) + 7) + 10 +
          (N * (30 + (30 + (30 + (1 + (30 + 0)))) + 7) + 10 + 0)))))))
      (fun B => csr_fr st ord tmp A B ∧ (∀ c ≤ Kk, B.a st c = csr_pre kf N c) ∧
        ∀ c < Kk, (List.range' (csr_pre kf N c) (csr_cnt kf N c)).map (fun j => (B.a ord j).toNat) =
          (List.range N).filter (fun i => kf i = c)) := by
  have o8 : 8 ≤ (tvONE : Fin NV).val := by decide
  unfold csrProg
  refine IRuns.seqs_cons (csr_ph1 K st ord tmp vk hvk A Kk hKk hone (by omega) hot hst)
    (fun B1 h1 => ?_)
  obtain ⟨f1, z1⟩ := h1
  refine IRuns.seqs_cons (csr_ph2 K key st ord tmp vn hvn B1 N Kk kf
    (by rw [f1.1 vn hvn]; exact hN) (by rw [f1.1 tvONE o8]; exact hone)
    (fun i hi => by rw [f1.2.1 key hks hko hkt]; exact hkey i hi) hroom hks hko hkt z1)
    (fun B2 h2 => ?_)
  obtain ⟨f2, c2⟩ := h2
  have f12 := csr_fr_trans f1 f2
  refine IRuns.seqs_cons (IRuns.setc 2 0 B2 (by simp)) (fun B3 e3 => ?_); subst e3
  refine IRuns.seqs_cons (IRuns.setc 3 0 _ (by simp)) (fun B4 e4 => ?_); subst e4
  refine IRuns.seqs_cons (IRuns.aset st 3 2 _ (by simpa using csr_iwin K 0 (by omega)))
    (fun B5 e5 => ?_); subst e5
  have f5 : csr_fr st ord tmp A (((B2.setv 2 0).setv 3 0).seta st
      ((((B2.setv 2 0).setv 3 0).v 3).toNat) (((B2.setv 2 0).setv 3 0).v 2)) :=
    csr_fr_seta_st (csr_fr_setv (csr_fr_setv f12 2 (by decide) 0) 3 (by decide) 0) _ _
  refine IRuns.seqs_cons (csr_ph3 K st ord tmp vk hvk _ N Kk kf
    (by rw [f5.1 vk hvk]; exact hKk) (by rw [f5.1 tvONE o8]; exact hone) hroom hst hso hot
    (by simp) (by simp) (fun c hc => by
      simp only [ISt.seta_a, ISt.setv_a]; rw [if_neg (fun h => hst h.1.symm)]; exact c2 c hc))
    (fun B6 h6 => ?_)
  obtain ⟨f6, s6, t6⟩ := h6
  have f56 := csr_fr_trans f5 f6
  refine IRuns.seqs_cons (csr_ph4 K key st ord tmp vn hvn B6 N Kk kf
    (by rw [f56.1 vn hvn]; exact hN) (by rw [f56.1 tvONE o8]; exact hone)
    (fun i hi => by rw [f56.2.1 key hks hko hkt]; exact hkey i hi) hroom hks hko hkt hst hso hot
    s6 t6) (fun B7 h7 => ?_)
  obtain ⟨f7, s7, o7⟩ := h7
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B e => ?_); subst e
  exact ⟨csr_fr_trans f56 f7, s7, o7⟩

theorem csr_ok : CSRSpec csrProg := by
  intro K key st ord tmp vn vk hnd hvn hvk A N Kk kf hN hKk hone hkey hroom
  unfold Room at hroom
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hks, hko, hkt⟩, ⟨hso, hst⟩, hot⟩ := hnd
  refine (csr_main K key st ord tmp vn vk hvn hvk A N Kk kf hN hKk hone hkey hroom hks hko hkt hst
    hso hot.1).mono (by rw [cC_0]; ring_nf; omega) (fun B hB => ?_)
  obtain ⟨f, s, o⟩ := hB
  refine ⟨csr_fr_Fr f, fun c hc => s c hc, fun c hc => ?_⟩
  rw [s c (by omega), s (c + 1) hc, Int.toNat_natCast, Int.toNat_natCast, csr_pre_succ,
    Nat.add_sub_cancel_left]
  exact o c hc

end ChenCapacityTerminals.Exact.HV


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def wp (K : ℕ) : HS → (ISt → Prop) → ISt → Prop
  | .skip, Q, A => Q A
  | .setc x c, Q, A => |c| ≤ (K : ℤ) ∧ Q (A.setv x c)
  | .mov x y, Q, A => Q (A.setv x (A.v y))
  | .add x y z, Q, A => |A.v y + A.v z| ≤ (K : ℤ) ∧ Q (A.setv x (A.v y + A.v z))
  | .sub x y z, Q, A => |A.v y - A.v z| ≤ (K : ℤ) ∧ Q (A.setv x (A.v y - A.v z))
  | .mul x y z, Q, A => |A.v y * A.v z| ≤ (K : ℤ) ∧ Q (A.setv x (A.v y * A.v z))
  | .aget x t i, Q, A => IWin K (A.v i) ∧ Q (A.setv x (A.a t (A.v i).toNat))
  | .aset t i y, Q, A => IWin K (A.v i) ∧ Q (A.seta t (A.v i).toNat (A.v y))
  | .eget x p, Q, A => 0 ≤ A.v p ∧ Q (A.setv x (A.e (A.v p).toNat))
  | .eset p y, Q, A => 0 ≤ A.v p ∧ Q (A.sete (A.v p).toNat (A.v y))
  | .seq a b, Q, A => wp K a (wp K b Q) A
  | .ite c a b, Q, A => (A.v c < 0 → wp K a Q A) ∧ (¬ A.v c < 0 → wp K b Q A)
  | .loop _ _, _, _ => False
  | .flow _ _, _, _ => False

def wcost : HS → ℕ
  | .skip => 0
  | .setc _ c => cC c
  | .mov _ _ => 2
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .aget _ t _ => cA t
  | .aset t _ _ => cA t
  | .eget _ _ => 1
  | .eset _ _ => 1
  | .seq a b => wcost a + wcost b
  | .ite _ a b => max (wcost a) (wcost b) + 5
  | .loop _ _ => 0
  | .flow _ _ => 0

theorem wp_ok {K : ℕ} : ∀ (s : HS) (Q : ISt → Prop) (A : ISt), wp K s Q A → IRuns K s A (wcost s) Q
  | .skip, Q, A, h => ⟨0, A, IExec.skip A, h, le_refl _⟩
  | .setc x c, Q, A, h => ⟨_, _, IExec.setc x c A h.1, h.2, le_refl _⟩
  | .mov x y, Q, A, h => ⟨_, _, IExec.mov x y A, h, le_refl _⟩
  | .add x y z, Q, A, h => ⟨_, _, IExec.add x y z A h.1, h.2, le_refl _⟩
  | .sub x y z, Q, A, h => ⟨_, _, IExec.sub x y z A h.1, h.2, le_refl _⟩
  | .mul x y z, Q, A, h => ⟨_, _, IExec.mul x y z A h.1, h.2, le_refl _⟩
  | .aget x t i, Q, A, h => ⟨_, _, IExec.aget x t i A h.1, h.2, le_refl _⟩
  | .aset t i y, Q, A, h => ⟨_, _, IExec.aset t i y A h.1, h.2, le_refl _⟩
  | .eget x p, Q, A, h => ⟨_, _, IExec.eget x p A h.1, h.2, le_refl _⟩
  | .eset p y, Q, A, h => ⟨_, _, IExec.eset p y A h.1, h.2, le_refl _⟩
  | .seq a b, Q, A, h => IRuns.seq (wp_ok a _ A h) (fun A1 h1 => wp_ok b Q A1 h1)
  | .ite c a b, Q, A, h => IRuns.ite (fun hc => wp_ok a Q A (h.1 hc)) (fun hc => wp_ok b Q A (h.2 hc))
  | .loop _ _, _, _, h => h.elim
  | .flow _ _, _, _, h => h.elim

theorem wp_mono {K : ℕ} : ∀ (s : HS) (Q Q' : ISt → Prop) (A : ISt), (∀ B, Q B → Q' B) →
    wp K s Q A → wp K s Q' A
  | .skip, _, _, _, hQ, h => hQ _ h
  | .setc _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .mov _ _, _, _, _, hQ, h => hQ _ h
  | .add _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .sub _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .mul _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .aget _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .aset _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .eget _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .eset _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .seq a b, Q, Q', A, hQ, h => wp_mono a _ _ A (fun B hB => wp_mono b Q Q' B hQ hB) h
  | .ite _ a b, Q, Q', A, hQ, h => ⟨fun hc => wp_mono a Q Q' A hQ (h.1 hc),
      fun hc => wp_mono b Q Q' A hQ (h.2 hc)⟩
  | .loop _ _, _, _, _, _, h => h.elim
  | .flow _ _, _, _, _, _, h => h.elim

theorem wp_seq_runs {K : ℕ} (a b : HS) (A : ISt) (c : ℕ) (Q : ISt → Prop)
    (h : wp K a (fun B => IRuns K b B c Q) A) : IRuns K (.seq a b) A (wcost a + c) Q :=
  IRuns.seq (wp_ok a _ A h) (fun _ h1 => h1)

end ChenCapacityTerminals.Exact.HV


end


