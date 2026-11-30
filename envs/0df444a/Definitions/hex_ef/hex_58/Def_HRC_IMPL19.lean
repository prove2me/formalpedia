-- Prove2me | Definitions.hex_ef.hex_58.Def_HRC_IMPL19
-- name    : HRC_IMPL19
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:48:50.271702+00:00
-- url     : https://prove2.me/theorems/ef5885f8-842f-4d94-a4de-7bb53173c8d8
-- title:
--   Hypergraph recovery library, part IMPL19 (IMPL)
-- statement:
--   Part `HRC_IMPL19` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.CACHE.DCoin`: IMPL-CACHE / DCoin — first-order coin readers of the pair cache (definitions only)
--
--   - `Solutions.IMPL.CACHE.DRaw`: IMPL-CACHE / DRaw — raw (operation-record) forms of the cache's field algorithms (definitions)
--
--   - `Solutions.IMPL.CACHE.DAgm`: IMPL-CACHE / DAgm — first-order AGM forest decoder with payload (definitions)
--
--   - `Solutions.IMPL.RR.Defs`: IMPL-RR / Defs — raw rational reconstruction over an operation record
--
--   - `Solutions.IMPL.CACHE.DBox`: IMPL-CACHE / DBox — first-order boxes, decoder, readers and register functionals (definitions)
--
--   - `Solutions.IMPL.CACHE.PSem`: IMPL-CACHE-P / PSem — semantics of the first-order coin readers
--
--   - `Solutions.IMPL.CACHE.PLay`: IMPL-CACHE-P / PLay — register layout of the cache (first-order forms)
--
--   - `Solutions.IMPL.CACHE.B1`: IMPL-CACHE / B1 — semantics of the box coefficients
--
--   - `Solutions.IMPL.CACHE.B2`: IMPL-CACHE / B2 — semantics of block readers, erasure, the all-pairs decoder; transport lemmas
--
--   - `Solutions.IMPL.CACHE.ASem`: IMPL-CACHE-A / ASem — semantics of the first-order payload forest decoder `forestDecodePN`
--
--   - `Solutions.IMPL.CACHE.B3`: IMPL-CACHE / B3 — semantics of the sampled-certificate decoder, stage / final decoders and the coin-parse instantiations
--
--   - `Solutions.IMPL.CACHE.MField`: IMPL-CACHE / MField — the raw cache field algorithms at `fieldOps F` are CACHE's algorithms
--
--   - `Solutions.IMPL.CACHE.MMap`: IMPL-CACHE / MMap — transport of the raw cache field algorithms along record homomorphisms
--
--   - `Solutions.IMPL.CACHE.MSemG`: IMPL-CACHE / MSemG — GF-level semantics of the raw cache field library
--
--   - `Solutions.IMPL.CACHE.DSem1`: IMPL-CACHE / DSem1 — semantics of the first-order cache decoder (stages, runs)
--
--   - `Solutions.IMPL.CACHE.DSem2`: IMPL-CACHE / DSem2 — the first-order cache decoder agrees with `decAll`
--
--   - `Solutions.IMPL.RR.Sem`: IMPL-RR / Sem — semantics of `rrRaw`
--
--   - `Solutions.IMPL.CACHE.DSem3`: IMPL-CACHE / DSem3 — readers and completion step of the first-order cache data
--
--   - `Solutions.IMPL.CACHE.DInst`: IMPL-CACHE / DInst — the component lemmas `DHyp` (from sub-forks P, B, M), and the semantics of the first-order cache decoder without hypotheses.
--
--   - `Solutions.IMPL.CACHE.DRead`: IMPL-CACHE / DRead — certified-friendly readers and completion step
--
--   It builds on the parts `HRC_CACHE4`, `HRC_IMPL18`, `HRC_IMPL4`, `HRC_IMPL5`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_7c.hex_a0.Def_HRC_CACHE4
import Definitions.hex_a9.hex_79.Def_HRC_IMPL18
import Definitions.hex_32.hex_cb.Def_HRC_IMPL4
import Definitions.hex_53.hex_48.Def_HRC_IMPL5

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL.PR
def sl (ρ : List Bool) (o L : ℕ) : List Bool := (List.range L).map (fun i => ρ.getD (o + i) false)
def primeBlocks (n r k : ℕ) (ρ : List Bool) : List (List Bool) :=
  (List.range (PT n r k)).map (fun t => sl ρ (t * PB n r k) (PB n r k))
def primeN (n r k : ℕ) (ρ : List Bool) : ℕ := pickPrimeL (PP n r k) (primeBlocks n r k ρ)
def offT (n r k : ℕ) : ℕ := PT n r k * PB n r k
def tagN (n r k : ℕ) (ρ : List Bool) (v : ℕ) : List Bool :=
  sl ρ (offT n r k + v * d (lvF n k)) (d (lvF n k))
def tagsN (n r k : ℕ) (ρ : List Bool) : List (List Bool) := (List.range n).map (tagN n r k ρ)
def offS (n r k s : ℕ) : ℕ :=
  offT n r k + n * d (lvF n k) + (List.range s).foldl (fun a j => a + nStS n r k j) 0
def offF (n r k : ℕ) : ℕ := offS n r k (nSt k)
def colN (ρ : List Bool) (o n h b g v : ℕ) : ℕ :=
  (natOfBits (sl ρ (o + g * (n * b) + v * b) b) % 2 ^ b) % h
def seedN (ρ : List Bool) (o n h b LA Lg Bq la Bz g c φ ρ' : ℕ) : List Bool :=
  sl ρ (o + LA * (n * b) + g * (h * nAC Lg Bq la Bz) + c * nAC Lg Bq la Bz + φ * (Bq * nSC la Bz) +
    ρ' * nSC la Bz) (nSC la Bz)
def seedsN (ρ : List Bool) (o n h b LA Lg Bq la Bz g c : ℕ) : List (List (List Bool)) :=
  (List.range Lg).map fun φ => (List.range Bq).map fun ρ' => seedN ρ o n h b LA Lg Bq la Bz g c φ ρ'
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.IMPL
section Raw
variable {R : Type} (O : FOps R)
def rSum (l : List R) : R := l.foldl O.add O.zero
def rPow (x : R) (j : ℕ) : R := (List.replicate j true).foldl (fun a _ => O.mul a x) O.one
def rMomN (c : ℕ) (x : R × R × R) (j : ℕ) : R :=
  if j < 2 * c then rPow O x.1 j
  else if j < 3 * c then O.mul x.2.1 (rPow O x.1 (j - 2 * c))
  else O.mul x.2.2 (rPow O x.1 (j - 3 * c))
def rMomOf (c : ℕ) (Rl : List (R × R × R)) : List R :=
  (List.range (4 * c)).map (fun j => rSum O (Rl.map (fun x => rMomN O c x j)))
def rTagL (t : List R) (e : List ℕ) : R := rSum O (e.map (fun v => t.getD v O.zero))
def rBetaL (n : ℕ) (elt : ℕ → R) (f : ℕ × ℕ) (ℓ : ℕ) (e : List ℕ) : R :=
  rSum O (e.map (fun w => O.inv (O.sub (elt (ptIdx n f.1 f.2 ℓ)) (elt w))))
def rTripL (n : ℕ) (elt : ℕ → R) (t : List R) (f : ℕ × ℕ) (e : List ℕ) : R × R × R :=
  (rTagL O t e, rBetaL O n elt f 0 e, rBetaL O n elt f 1 e)
def rResidL (n : ℕ) (elt : ℕ → R) (t : List R) (c : ℕ) (f : ℕ × ℕ) (L : List R)
    (dD : List (List ℕ)) : List R :=
  (List.range (4 * c)).map (fun j =>
    O.sub (L.getD j O.zero) (rSum O (dD.map (fun e => rMomN O c (rTripL O n elt t f e) j))))
def rLamOf (xs : List R) : List R :=
  xs.reverse.foldl (fun acc x => rMul O [O.one, O.neg x] acc) [O.one]
def rPsd (D nb : ℕ) (g : R) (w : ℕ) (s : List R) : Option (List R) :=
  (SYN.rPadeLam O w s).bind (fun lam => (SYN.rRootsTrG O D nb g (rMonic O lam)).map (List.map O.inv))
def rCf (w : ℕ) (s : List R) (xs : List R) : List R := xs.map (SYN.rPadeCoef O w s (rLamOf O xs))
def rDecodeLink (D nb : ℕ) (g : R) (w c : ℕ) (L : List R) : Option (List (R × R × R)) :=
  match rPsd O D nb g w (L.take (2 * c)) with
  | none => none
  | some τs =>
    if τs.length = w then
      some (τs.zip ((rCf O w ((L.drop (2 * c)).take c) τs).zip (rCf O w (L.drop (3 * c)) τs)))
    else none
def rLinkF (n c D' nb : ℕ) (g : R) (elt : ℕ → R) (t : List R)
    (A : List ((ℕ × ℕ) × ℕ × List (R × R × R))) (Cp : List ((ℕ × ℕ) × ℕ × List R))
    (D : List (List ℕ)) (u v : ℕ) : List (R × R × R) :=
  match A.find? (fun a => a.1 == npair u v) with
  | some a => a.2.2.filter (fun x => !((dPair D u v).any (fun e => O.eqb (rTagL O t e) x.1)))
  | none =>
    match Cp.find? (fun a => a.1 == npair u v) with
    | some cr =>
      ((rDecodeLink O D' nb g (cr.2.1 - (dPair D u v).length) c
        (rResidL O n elt t c (npair u v) cr.2.2 (dPair D u v))).getD [])
    | none => []
def rPowList (a : R) (u : ℕ) : List R := (List.range u).map (fun j => rPow O a j)
def rRatRow (u : ℕ) (pt : R × R) : List R × R :=
  ((rPowList O pt.1 u).map (fun x => O.mul (O.neg pt.2) x) ++ rPowList O pt.1 u, O.mul pt.2 (rPow O pt.1 u))
def rRatRecon (u : ℕ) (pts : List (R × R)) : Option (List R) :=
  if pts.length < 2 * u then none else
    let rows := ((pts.take (2 * u)).map (fun p => (O.norm p.1, O.norm p.2))).map (rRatRow O u)
    if (rGauss O (rows.map Prod.fst) (rows.map Prod.snd)).1 then
      some (((rGauss O (rows.map Prod.fst) (rows.map Prod.snd)).2).take u ++ [O.one])
    else none
end Raw
section Rec
variable {α β : Type}
def lookN (A : List ((ℕ × ℕ) × α)) (f : ℕ × ℕ) : Option ((ℕ × ℕ) × α) := A.find? (fun a => a.1 == f)
def cntN (A : List ((ℕ × ℕ) × ℕ × α)) (Cp : List ((ℕ × ℕ) × ℕ × β)) (D : List (List ℕ)) (u v : ℕ) :
    ℕ :=
  match lookN A (npair u v) with
  | some a => a.2.1 - (dPair D u v).length
  | none =>
    match lookN Cp (npair u v) with
    | some c => c.2.1 - (dPair D u v).length
    | none => 0
def crossN (P0 : List ℕ) (A : List ((ℕ × ℕ) × α)) : List ((ℕ × ℕ) × α) :=
  A.filter (fun a => ALG.lab P0 a.1.1 != ALG.lab P0 a.1.2)
end Rec
section Maps
variable {R₁ R₂ : Type} (h : R₁ → R₂)
def tMap (t : R₁ × R₁ × R₁) : R₂ × R₂ × R₂ := (h t.1, h t.2.1, h t.2.2)
def aMap (a : (ℕ × ℕ) × ℕ × List (R₁ × R₁ × R₁)) : (ℕ × ℕ) × ℕ × List (R₂ × R₂ × R₂) :=
  (a.1, a.2.1, a.2.2.map (tMap h))
def cMap (c : (ℕ × ℕ) × ℕ × List R₁) : (ℕ × ℕ) × ℕ × List R₂ := (c.1, c.2.1, c.2.2.map h)
end Maps
def eltN (l i : ℕ) : List Bool := gfOfNat l (i + 1)
def gRootN (l : ℕ) : List Bool := gfMulX l (gfOne l)
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.AGM HypRecov.IMPL HypRecov.IMPL.AGM
section Agm
variable {R : Type} (O : FOps R)
abbrev PRegsN (R : Type) := List (List (List (List R)))
def vAdd (m : ℕ) (a b : List R) : List R :=
  (List.range m).map (fun j => O.add (a.getD j O.zero) (b.getD j O.zero))
def vSum (m : ℕ) (xs : List (List R)) : List R := xs.foldl (vAdd O m) (List.replicate m O.zero)
def vNeg (a : List R) : List R := a.map O.neg
def pregAtN (r : PRegsN R) (φ ρ j : ℕ) : List R := ((r.getD φ []).getD ρ []).getD j []
def compRowsPN (p l m : ℕ) (U : List ℕ) (regs : List RegsN) (pregs : List (PRegsN R)) (C : List ℕ)
    (φ ρ : ℕ) : List (T3 × List R) :=
  (List.range (d l + 1)).map fun j =>
    (t3Sum p (((U.zip regs).filter (fun q => C.contains q.1)).map (fun q => regAtN q.2 φ ρ j)),
     vSum O m (((U.zip pregs).filter (fun q => C.contains q.1)).map (fun q => pregAtN q.2 φ ρ j)))
def sampDecodePN (p N l : ℕ) (s : List Bool) (rows : List (T3 × List R)) :
    Option (ℕ × ℕ × List R) :=
  rows.findSome? fun r => (decLevelN p N (seedZ l s) r.1).map fun i => (i, r.1.1 % pm p, r.2)
def repDecodePN (p N l B : ℕ) (seeds : List (List Bool)) (rows : ℕ → List (T3 × List R)) :
    Option (ℕ × ℕ × List R) :=
  (List.range B).findSome? (fun ρ => sampDecodePN p N l (seeds.getD ρ []) (rows ρ))
def compQueryPN (p n l B m : ℕ) (U : List ℕ) (seeds : List (List (List Bool))) (regs : List RegsN)
    (pregs : List (PRegsN R)) (φ : ℕ) (C : List ℕ) : Option ((ℕ × ℕ) × ℕ × List R) :=
  (repDecodePN p (n * n) l B (seeds.getD φ []) (compRowsPN O p l m U regs pregs C φ)).map
    (fun r => ((r.1 / n, r.1 % n),
      if C.contains (r.1 / n) then (r.2.1, r.2.2) else ((pm p - r.2.1) % pm p, vNeg O r.2.2)))
def forestDecodePN (p n l L B m : ℕ) (U : List ℕ) (seeds : List (List (List Bool)))
    (regs : List RegsN) (pregs : List (PRegsN R)) : List ((ℕ × ℕ) × ℕ × List R) :=
  let q := compQueryPN O p n l B m U seeds regs pregs
  let lg := logP U L q
  (boruvka U L (fun ψ C => (q ψ C).map Prod.fst)).2.filterMap
    (fun e => lg.find? (fun o => o.1 == e))
end Agm
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.RR
open HypRecov.IMPL
section Defs
variable {R : Type} (O : FOps R)
def rPowStepL (a : R) (s : R × List R) (_ : Bool) : R × List R := (O.mul s.1 a, s.2 ++ [s.1])
def rPowL (a : R) (u : ℕ) : R × List R :=
  (List.replicate u true).foldl (rPowStepL O a) (O.one, [])
def rRatRow (u : ℕ) (pt : R × R) : Row R :=
  (rScale O (O.neg (O.norm pt.2)) (rPowL O (O.norm pt.1) u).2 ++ (rPowL O (O.norm pt.1) u).2,
    O.mul (O.norm pt.2) (rPowL O (O.norm pt.1) u).1)
def rrRows (u : ℕ) (pts : List (R × R)) : List (Row R) := (pts.take (2 * u)).map (rRatRow O u)
def rrF (u : ℕ) (pts : List (R × R)) : Option (List R) :=
  if pts.length < 2 * u then none else
    if (rGauss O ((rrRows O u pts).map Prod.fst) ((rrRows O u pts).map Prod.snd)).1 then
      some ((rGauss O ((rrRows O u pts).map Prod.fst) ((rrRows O u pts).map Prod.snd)).2.take u
        ++ [O.one])
    else none
end Defs
def rrRaw (U : UFam) (p : U.Par) (u : ℕ) (pts : List (U.R × U.R)) : Option (List U.R) :=
  rrF (U.ops p) u pts
end HypRecov.IMPL.RR

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.IMPL.AGM
def asRows (n h k : ℕ) : ℕ := AS.asL h (ZZ n k) * n * agmL n * BqP n k * (d (agmLevel n) + 1)
def nSN (n r k s : ℕ) : ℕ := if n ≤ hh r k s then n * n else asRows n (hA n r k s) k * 3
def nPN (n r k s : ℕ) : ℕ := if n ≤ hh r k s then n * n * (4 * cc s) else asRows n (hA n r k s) k * (4 * cc s)
def nSF (n r k : ℕ) : ℕ := if n ≤ 2 then n * n else asRows n 2 k * 3
def blkLenN (n r k s : ℕ) : ℕ := nSN n r k s + nPN n r k s * d (lvF n k)
def stLenN (n r k s : ℕ) : ℕ := (List.range s).foldl (fun a j => a + blkLenN n r k j) 0
def mdN (n r k p : ℕ) : List ℕ :=
  (List.range (nSt k)).flatMap (fun s =>
    List.replicate (nSN n r k s) p ++ List.replicate (nPN n r k s * d (lvF n k)) (M2 r k)) ++
  List.replicate (nSF n r k) p
def colAtN (ρ : List Bool) (o n h b LA g v : ℕ) : ℕ :=
  if g < LA ∧ v < n then colN ρ o n h b g v else 0
def seedsAtN (ρ : List Bool) (o n h b LA Lg Bq la Bz g c : ℕ) : List (List (List Bool)) :=
  if g < LA ∧ c < h then seedsN ρ o n h b LA Lg Bq la Bz g c else []
def sampLN (n : ℕ) (col : ℕ → ℕ → ℕ) (g c : ℕ) : List ℕ := (List.range n).filter (fun v => col g v = c)
def sgnCode (U : List ℕ) (a : ℕ) (f : ℕ × ℕ) : ℕ :=
  if f.1 < f.2 ∧ U.contains f.1 = true ∧ U.contains f.2 = true then
    (if a = f.1 then 1 else if a = f.2 then 2 else 0)
  else 0
def sgnZ (p code x : ℕ) : ℕ :=
  if code = 1 then x % pm p else if code = 2 then (pm p - x % pm p) % pm p else 0
def sgnR {R : Type} (O : FOps R) (code : ℕ) : R :=
  if code = 1 then O.one else if code = 2 then O.neg O.one else O.zero
def t3At (x : T3) (t : ℕ) : ℕ := if t = 0 then x.1 else if t = 1 then x.2.1 else x.2.2
def apCSN (p n i : ℕ) (f : ℕ × ℕ) : ℕ := if i = pIdx n f then 1 % pm p else 0
def apCP1N {R : Type} (O : FOps R) (n m i : ℕ) (f : ℕ × ℕ) : R :=
  if 0 < m ∧ i / m = pIdx n f then O.one else O.zero
def asCSN (p : ℕ) (ρ : List Bool) (o n h b LA Lg Bq la Bz i : ℕ) (f : ℕ × ℕ) : ℕ :=
  let q := unR n Lg Bq la (i / 3)
  if q.1 < LA ∧ q.2.1 < n then
    sgnZ p (sgnCode (sampLN n (colAtN ρ o n h b LA) q.1 (colAtN ρ o n h b LA q.1 q.2.1)) q.2.1 f)
      (t3At (coefN p la (seedAt (seedsAtN ρ o n h b LA Lg Bq la Bz q.1 (colAtN ρ o n h b LA q.1 q.2.1))
        q.2.2.1 q.2.2.2.1) (f.1 * n + f.2) q.2.2.2.2) (i % 3))
  else 0
def asCP1N {R : Type} (O : FOps R) (ρ : List Bool) (o n h b LA Lg Bq la Bz m i : ℕ) (f : ℕ × ℕ) : R :=
  if 0 < m then
    let q := unR n Lg Bq la (i / m)
    if q.1 < LA ∧ q.2.1 < n then
      O.mul (sgnR O (sgnCode (sampLN n (colAtN ρ o n h b LA) q.1 (colAtN ρ o n h b LA q.1 q.2.1)) q.2.1 f))
        (let s := seedAt (seedsAtN ρ o n h b LA Lg Bq la Bz q.1 (colAtN ρ o n h b LA q.1 q.2.1))
          q.2.2.1 q.2.2.2.1
         if keep la (seedA la s) (seedB la s) (f.1 * n + f.2) q.2.2.2.2 then O.one else O.zero)
    else O.zero
  else O.zero
def stCSN (p : ℕ) (ρ : List Bool) (n r k s i : ℕ) (f : ℕ × ℕ) : ℕ :=
  if n ≤ hh r k s then apCSN p n i f
  else asCSN p ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n)
    (BqP n k) (agmLevel n) (BzP n r k) i f
def stCP1N {R : Type} (O : FOps R) (ρ : List Bool) (n r k s i : ℕ) (f : ℕ × ℕ) : R :=
  if n ≤ hh r k s then apCP1N O n (4 * cc s) i f
  else asCP1N O ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n)
    (BqP n k) (agmLevel n) (BzP n r k) (4 * cc s) i f
def finCSN (p : ℕ) (ρ : List Bool) (n r k i : ℕ) (f : ℕ × ℕ) : ℕ :=
  if n ≤ 2 then apCSN p n i f
  else asCSN p ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k) i f
def finCP1N {R : Type} (O : FOps R) (ρ : List Bool) (n r k i : ℕ) (f : ℕ × ℕ) : R :=
  if n ≤ 2 then apCP1N O n 0 i f
  else asCP1N O ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k) 0 i f
section Dec
variable {R : Type} (O : FOps R)
abbrev RecN (R : Type) := (ℕ × ℕ) × ℕ × List R
def recV {p m l : ℕ} (e : (ℕ × ℕ) × ZMod p × (Fin m → SYN.G l)) : RecN (List Bool) :=
  (e.1, e.2.1.val, (List.ofFn e.2.2).map Subtype.val)
def apDecN (n m : ℕ) (aN : ℕ → ℕ) (bN : ℕ → R) : List (RecN R) :=
  (pairsL n).filterMap fun f =>
    if aN (pIdx n f) = 0 then none
    else some (f, aN (pIdx n f), (List.range m).map (fun j => bN (pIdx n f * m + j)))
def readRegsN (aN : ℕ → ℕ) (n Lg Bq la g a : ℕ) : RegsN :=
  (List.range Lg).map fun φ => (List.range Bq).map fun ρ => (List.range (d la + 1)).map fun j =>
    (aN (ixS n Lg Bq la g a φ ρ j 0), aN (ixS n Lg Bq la g a φ ρ j 1), aN (ixS n Lg Bq la g a φ ρ j 2))
def readPRegsN (bN : ℕ → R) (n m Lg Bq la g a : ℕ) : PRegsN R :=
  (List.range Lg).map fun φ => (List.range Bq).map fun ρ => (List.range (d la + 1)).map fun j =>
    (List.range m).map fun t => bN (ixP n m Lg Bq la g a φ ρ j t)
def classRecsN (p n m h LA Lg Bq la : ℕ) (col : ℕ → ℕ → ℕ) (seeds : ℕ → ℕ → List (List (List Bool)))
    (aN : ℕ → ℕ) (bN : ℕ → R) (g c : ℕ) : List (RecN R) :=
  forestDecodePN O p n la Lg Bq m (sampLN n col g c) (seeds g c)
    ((sampLN n col g c).map (readRegsN aN n Lg Bq la g))
    ((sampLN n col g c).map (readPRegsN bN n m Lg Bq la g))
def asDecN (p n m h LA Lg Bq la : ℕ) (col : ℕ → ℕ → ℕ) (seeds : ℕ → ℕ → List (List (List Bool)))
    (aN : ℕ → ℕ) (bN : ℕ → R) : List (RecN R) :=
  dedupK ((List.range LA).flatMap fun g => (List.range h).flatMap fun c =>
    classRecsN O p n m h LA Lg Bq la col seeds aN bN g c)
def stDecN (p : ℕ) (ρ : List Bool) (n r k s : ℕ) (aN : ℕ → ℕ) (bN : ℕ → R) : List (RecN R) :=
  if n ≤ hh r k s then apDecN n (4 * cc s) aN bN
  else asDecN O p n (4 * cc s) (hA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n) (BqP n k) (agmLevel n)
    (colAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)))
    (seedsAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n)
      (BqP n k) (agmLevel n) (BzP n r k)) aN bN
def finDecN (p : ℕ) (ρ : List Bool) (n r k : ℕ) (aN : ℕ → ℕ) (bN : ℕ → R) : List (RecN R) :=
  if n ≤ 2 then apDecN n 0 aN bN
  else asDecN O p n 0 2 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n)
    (colAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)))
    (seedsAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k))
    aN bN
def svN (p nS : ℕ) (vb : List ℕ) (i : ℕ) : ℕ := if i < nS then vb.getD i 0 % pm p else 0
def pvN (l nS nP M : ℕ) (vb : List ℕ) (i : ℕ) : List Bool :=
  if i < nP then (List.range (d l)).map (fun t => decide (vb.getD (nS + i * d l + t) 0 % M ≠ 0))
  else gfZero l
def zSum (p : ℕ) (l : List ℕ) : ℕ := rSum (zOps p) l
def erSN (p : ℕ) (sv : ℕ → ℕ) (cS : ℕ → ℕ × ℕ → ℕ) (recs : List (RecN R)) (i : ℕ) : ℕ :=
  (zOps p).sub (sv i) (zSum p (recs.map (fun c => (zOps p).mul (cS i c.1) (c.2.1 % pm p))))
def erPN (m : ℕ) (pv : ℕ → R) (cP1 : ℕ → ℕ × ℕ → R) (recs : List (RecN R)) (i : ℕ) : R :=
  O.sub (pv i) (rSum O (recs.map (fun c => O.mul (cP1 i c.1) (c.2.2.getD (i % m) O.zero))))
end Dec
abbrev ARecN := (ℕ × ℕ) × ℕ × List (List Bool × List Bool × List Bool)
abbrev CRecN := (ℕ × ℕ) × ℕ × List (List Bool)
def stageSplitN (l c : ℕ) (C : List (RecN (List Bool))) : List ARecN × List CRecN :=
  (C.filterMap (fun e => if 1 ≤ e.2.1 ∧ e.2.1 ≤ c then
      (rDecodeLink (gfOps l) (d l) (d l) (gRootN l) e.2.1 c e.2.2).map (fun R => (e.1, e.2.1, R))
    else none),
   C.filterMap (fun e => if 1 ≤ e.2.1 ∧ e.2.1 ≤ c then none else some (e.1, e.2.1, e.2.2)))
def eraseRecsN (l c : ℕ) (A : List ARecN) : List (RecN (List Bool)) :=
  A.map (fun a => (a.1, a.2.1, rMomOf (gfOps l) c a.2.2))
def stageDecN (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) (s : ℕ) (A : List ARecN) :
    List ARecN × List CRecN :=
  let l := lvF n k
  let vb := (vals.drop (stLenN n r k s)).take (blkLenN n r k s)
  let recs := eraseRecsN l (cc s) A
  stageSplitN l (cc s)
    (stDecN (gfOps l) p ρ n r k s
      (erSN p (svN p (nSN n r k s) vb) (stCSN p ρ n r k s) recs)
      (erPN (gfOps l) (4 * cc s) (pvN l (nSN n r k s) (nPN n r k s) (M2 r k) vb)
        (stCP1N (gfOps l) ρ n r k s) recs))
def runPreN (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) : List ARecN × List CRecN :=
  (List.range (nSt k)).foldl (fun AC s =>
    ((AC.1 ++ (stageDecN n r k p ρ vals s AC.1).1), (stageDecN n r k p ρ vals s AC.1).2)) ([], [])
def finalP0N (n r k p : ℕ) (ρ : List Bool) (vals : List ℕ) (A : List ARecN) (Cp : List CRecN) :
    List ℕ :=
  let l := lvF n k
  let vb := vals.drop (stLenN n r k (nSt k))
  let recs : List (RecN (List Bool)) := A.map (fun a => (a.1, a.2.1, [])) ++ Cp.map (fun c => (c.1, c.2.1, []))
  labelsOf n ((finDecN (gfOps l) p ρ n r k
      (erSN p (svN p (nSF n r k) vb) (finCSN p ρ n r k) recs) (fun _ => gfZero l)).map Prod.fst ++
    (Cp.filter (fun c => decide (k - 1 < c.2.1))).map Prod.fst)
abbrev CDT := ℕ × ℕ × List ℕ × List ARecN × List CRecN × List (List Bool)
def cdecN (a : ℕ × ℕ × ℕ × List Bool × List ℕ) : Option CDT :=
  let n := a.1; let r := a.2.1; let k := a.2.2.1; let ρ := a.2.2.2.1; let vals := a.2.2.2.2
  let p := primeN n r k ρ
  let AC := runPreN n r k p ρ vals
  let P0 := finalP0N n r k p ρ vals AC.1 AC.2
  some (lvF n k, Mpow k - 1, P0, crossN P0 AC.1, crossN P0 AC.2, tagsN n r k ρ)
def P0R (cd : CDT) : List ℕ := cd.2.2.1
def cntR (cd : CDT) (D : List (List ℕ)) (u v : ℕ) : ℕ := cntN cd.2.2.2.1 cd.2.2.2.2.1 D u v
def linkR (n : ℕ) (cd : CDT) (D : List (List ℕ)) (u v : ℕ) : List (List Bool × List Bool × List Bool) :=
  rLinkF (gfOps cd.1) n cd.2.1 (d cd.1) (d cd.1) (gRootN cd.1) (eltN cd.1) cd.2.2.2.2.2 cd.2.2.2.1
    cd.2.2.2.2.1 D u v
def crdN (n : ℕ) (cd : CDT) : ALG.CRd (List Bool) :=
  ⟨P0R cd, cntR cd, linkR n cd, eltN cd.1, fun a b ℓ => eltN cd.1 (ptIdx n a b ℓ)⟩
def csN (y : CDT × ℕ × ℕ × ℕ) (P : List ℕ) (D : List (List ℕ)) : Option (List ℕ) :=
  ALG.rComplStep (gfOps y.1.1) (RR.rrRaw gfFam y.1.1) (crdN y.2.1 y.1) y.2.1 y.2.2.1 y.2.2.2 P D
def gS2N (p r q : ℕ) (cs : ℕ × ℕ → ℕ) (A : List ℕ) : ℕ :=
  (zOps p).mul (zSum p (A.map (fun a => zSum p (A.map (fun b => if a < b then cs (a, b) else 0)))))
    ((zOps p).inv (SYN.chooseF (r - 2) (q - 2) % pm p))
def fP2N {R : Type} (O : FOps R) (n : ℕ) (elt : ℕ → R) (tl : List R) (c : ℕ) (cp1 : ℕ × ℕ → R)
    (j0 : ℕ) (C : List ℕ) : R :=
  rSum O (C.map (fun a => rSum O (C.map (fun b =>
    if a < b then O.mul (cp1 (a, b)) (rMomN O c (rTripL O n elt tl (a, b) C) j0) else O.zero))))
def gP2N (l n r q : ℕ) (tl : List (List Bool)) (c m : ℕ) (cp1 : ℕ × ℕ → List Bool) (I t : ℕ)
    (A : List ℕ) : ℕ :=
  if t < d l then
    SYN.liftValN r q (fun C => (fP2N (gfOps l) n (eltN l) tl c cp1 (I % m) C).getD t false)
      (A.filter (· < n))
  else 0
def stBlkGN (n r k p : ℕ) (ρ : List Bool) (s i : ℕ) (A : List ℕ) : ℕ :=
  if i < nSN n r k s then gS2N p r (qid r k) (stCSN p ρ n r k s i) A
  else gP2N (lvF n k) n r (qid r k) (tagsN n r k ρ) (cc s) (4 * cc s)
    (stCP1N (gfOps (lvF n k)) ρ n r k s ((i - nSN n r k s) / d (lvF n k)))
    ((i - nSN n r k s) / d (lvF n k)) ((i - nSN n r k s) % d (lvF n k)) A
def finBlkGN (n r k p : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) : ℕ :=
  if i < nSF n r k then gS2N p r (qid r k) (finCSN p ρ n r k i) A
  else gP2N (lvF n k) n r (qid r k) (tagsN n r k ρ) 0 0
    (finCP1N (gfOps (lvF n k)) ρ n r k ((i - nSF n r k) / d (lvF n k)))
    ((i - nSF n r k) / d (lvF n k)) ((i - nSF n r k) % d (lvF n k)) A
def gAllN (n r k : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) : ℕ :=
  if i < stLenN n r k (nSt k) then
    stBlkGN n r k (primeN n r k ρ) ρ
      ((List.range (nSt k)).foldl (fun acc j => if stLenN n r k j ≤ i then j else acc) 0)
      (i - stLenN n r k ((List.range (nSt k)).foldl (fun acc j => if stLenN n r k j ≤ i then j else acc) 0))
      A
  else finBlkGN n r k (primeN n r k ρ) ρ (i - stLenN n r k (nSt k)) A
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
theorem length_sl (ρ : List Bool) (o L : ℕ) : (sl ρ o L).length = L := by simp [sl]
theorem getD_sl (ρ : List Bool) (o L j : ℕ) :
    (sl ρ o L).getD j false = if j < L then ρ.getD (o + j) false else false := by
  unfold sl
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]
theorem getElem_sl (ρ : List Bool) (o L j : ℕ) (h : j < (sl ρ o L).length) :
    (sl ρ o L)[j] = ρ.getD (o + j) false := by
  simp [sl]
theorem sl_append (ρ : List Bool) (o a b : ℕ) : sl ρ o a ++ sl ρ (o + a) b = sl ρ o (a + b) := by
  apply List.ext_getElem (by simp [length_sl])
  intro i h1 h2
  rw [List.getElem_append]
  split_ifs with h
  · rw [getElem_sl, getElem_sl]
  · rw [getElem_sl, getElem_sl]
    simp only [length_sl] at h ⊢
    congr 1; omega
def Ag (X ρ : List Bool) (o L : ℕ) : Prop := ∀ j, j < L → X.getD j false = ρ.getD (o + j) false
theorem ag_self (ρ : List Bool) (L : ℕ) : Ag ρ ρ 0 L := fun j _ => by rw [Nat.zero_add]
theorem ag_take {X ρ : List Bool} {o L : ℕ} (h : Ag X ρ o L) (b : ℕ) (hb : b ≤ L) :
    Ag (X.take b) ρ o b := fun j hj => by
  rw [← h j (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]
theorem ag_drop {X ρ : List Bool} {o L : ℕ} (h : Ag X ρ o L) (a : ℕ) :
    Ag (X.drop a) ρ (o + a) (L - a) := fun j hj => by
  rw [Nat.add_assoc, ← h (a + j) (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem ag_drop_take {X ρ : List Bool} {o L : ℕ} (h : Ag X ρ o L) (a b : ℕ) (hab : a + b ≤ L) :
    Ag ((X.drop a).take b) ρ (o + a) b := ag_take (ag_drop h a) b (by omega)
theorem ag_mono {X ρ : List Bool} {o L : ℕ} (h : Ag X ρ o L) {L' : ℕ} (hL : L' ≤ L) : Ag X ρ o L' :=
  fun j hj => h j (by omega)
theorem ofFn_getD_eq_sl {X ρ : List Bool} {o L : ℕ} (h : Ag X ρ o L) :
    List.ofFn (fun j : Fin L => X.getD j false) = sl ρ o L := by
  apply List.ext_getElem (by simp [length_sl])
  intro i h1 h2
  simp only [List.getElem_ofFn, getElem_sl]
  exact h i (by simpa using h1)
theorem bitsOf_parseBits (b : ℕ) (Y : List Bool) :
    bitsOf (parseBits b Y) = List.ofFn (fun j : Fin b => Y.getD j false) := by
  unfold bitsOf parseBits
  congr 1; funext j
  cases Y.getD j false <;> rfl
theorem natOfBits_congr : ∀ (X Y : List Bool), (∀ j, X.getD j false = Y.getD j false) →
    natOfBits X = natOfBits Y
  | [], [], _ => rfl
  | [], b :: Y, h => by
    have h0 := h 0
    simp only [List.getD_nil, List.getD_cons_zero] at h0
    have ih := natOfBits_congr [] Y (fun j => by
      have := h (j + 1); simpa using this)
    simp only [natOfBits] at ih ⊢
    rw [← h0, ← ih]; simp
  | a :: X, [], h => by
    have h0 := h 0
    simp only [List.getD_nil, List.getD_cons_zero] at h0
    have ih := natOfBits_congr X [] (fun j => by
      have := h (j + 1); simpa using this)
    simp only [natOfBits] at ih ⊢
    rw [h0, ih]; simp
  | a :: X, b :: Y, h => by
    have h0 := h 0
    simp only [List.getD_cons_zero] at h0
    have ih := natOfBits_congr X Y (fun j => by
      have := h (j + 1); simpa using this)
    simp only [natOfBits]
    rw [h0, ih]
theorem natOfBits_take_eq_sl {X ρ : List Bool} {o b : ℕ} (h : Ag X ρ o b) :
    natOfBits (X.take b) = natOfBits (sl ρ o b) := by
  apply natOfBits_congr
  intro j
  rw [getD_sl]
  split_ifs with hj
  · rw [← h j hj]; simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]
theorem ofFn_eq_map_range {α : Type} (m : ℕ) (f : ℕ → α) :
    List.ofFn (fun i : Fin m => f i) = (List.range m).map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp
theorem foldl_add_range (N : ℕ → ℕ) (s : ℕ) :
    (List.range s).foldl (fun a j => a + N j) 0 = ∑ j ∈ Finset.range s, N j := by
  induction s with
  | zero => simp
  | succ s ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
theorem offs_eq (N : ℕ → ℕ) (s : ℕ) : offs N s = (List.range s).foldl (fun a j => a + N j) 0 := by
  rw [foldl_add_range]; rfl
theorem primeOf_eq_primeN (n r k : ℕ) (ρ : List Bool) : primeOf n r k ρ = primeN n r k ρ := by
  rw [primeOf_eq, IMPL.PR.pickPrime_eq]
  unfold primeN primeBlocks
  congr 1
  have hX : Ag (ρ.take (PT n r k * PB n r k)) ρ 0 (PT n r k * PB n r k) :=
    ag_take (ag_self ρ _) _ le_rfl
  rw [← ofFn_eq_map_range]
  congr 1; funext i
  show bitsOf (parseBits (PB n r k) (((ρ.take (PT n r k * PB n r k)).drop (i * PB n r k)).take
    (PB n r k))) = _
  rw [bitsOf_parseBits]
  have hi : (i.val + 1) * PB n r k ≤ PT n r k * PB n r k := Nat.mul_le_mul_right _ i.2
  rw [Nat.succ_mul] at hi
  have := ag_drop_take hX (i * PB n r k) (PB n r k) hi
  rw [Nat.zero_add] at this
  exact ofFn_getD_eq_sl this
theorem map_val_ofFn {β : Type} {p : β → Prop} {m : ℕ} (f : Fin m → Subtype p) :
    (List.ofFn f).map Subtype.val = List.ofFn (fun i => (f i).val) := by
  rw [List.map_ofFn]; rfl
theorem parsePiC_G {X ρ : List Bool} {o n l : ℕ} (hX : Ag X ρ o (n * d l)) (v : Fin n) :
    (parsePiC n (d l) (parseG l) X v).val = sl ρ (o + v * d l) (d l) := by
  have hi : (v.val + 1) * d l ≤ n * d l := Nat.mul_le_mul_right _ v.2
  rw [Nat.succ_mul] at hi
  rw [← ofFn_getD_eq_sl (ag_drop_take hX (v * d l) (d l) hi)]
  rfl
theorem parseAll_tags (n r k : ℕ) (ρ : List Bool) : (parseAll n r k ρ).2.1 =
    parsePiC n (d (lvF n k)) (parseG (lvF n k)) ((ρ.drop (PT n r k * PB n r k)).take (n * d (lvF n k))) :=
  rfl
theorem ag_dt (ρ : List Bool) (a S : ℕ) : Ag ((ρ.drop a).take S) ρ a S := by
  intro j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, if_true, List.getElem?_drop]
theorem tags_eq (n r k : ℕ) (ρ : List Bool) :
    (List.ofFn (parseAll n r k ρ).2.1).map Subtype.val = tagsN n r k ρ := by
  refine (map_val_ofFn (p := fun x : List Bool => x.length = d (lvF n k)) (parseAll n r k ρ).2.1).trans ?_
  rw [parseAll_tags]
  unfold tagsN
  rw [← ofFn_eq_map_range]
  refine congrArg List.ofFn (funext fun v => ?_)
  rw [parsePiC_G (ag_dt ρ _ _) v]
  unfold tagN offT
  rfl
theorem ag_ddt (ρ : List Bool) (a b S : ℕ) : Ag (((ρ.drop a).drop b).take S) ρ (a + b) S := by
  intro j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, if_true, List.getElem?_drop]
  congr 2; omega
theorem ag_ddd (ρ : List Bool) (a b S L : ℕ) : Ag (((ρ.drop a).drop b).drop S) ρ (a + b + S) L := by
  intro j _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2; omega
theorem ag_stSeeds (n r k : ℕ) (ρ : List Bool) :
    Ag (((ρ.drop (PT n r k * PB n r k)).drop (n * d (lvF n k))).take
      (∑ s ∈ Finset.range (nSt k), nStS n r k s)) ρ (offT n r k + n * d (lvF n k))
      (∑ s ∈ Finset.range (nSt k), nStS n r k s) := ag_ddt _ _ _ _
theorem ag_stSeed (n r k : ℕ) (ρ : List Bool) (s : Fin (nSt k)) :
    Ag (((((ρ.drop (PT n r k * PB n r k)).drop (n * d (lvF n k))).take
      (∑ s ∈ Finset.range (nSt k), nStS n r k s)).drop (offs (nStS n r k) s)).take (nStS n r k s))
      ρ (offS n r k s) (nStS n r k s) := by
  have := ag_drop_take (ag_stSeeds n r k ρ) (offs (nStS n r k) s) (nStS n r k s)
    (offs_add_le (nStS n r k) s)
  unfold offS
  rw [← offs_eq]
  exact this
theorem ag_finSeed (n r k : ℕ) (ρ : List Bool) :
    Ag (((ρ.drop (PT n r k * PB n r k)).drop (n * d (lvF n k))).drop
      (∑ s ∈ Finset.range (nSt k), nStS n r k s)) ρ (offF n r k) (nFin n r k) := by
  have h := ag_ddd ρ (PT n r k * PB n r k) (n * d (lvF n k)) (∑ s ∈ Finset.range (nSt k), nStS n r k s)
    (nFin n r k)
  unfold offF offS
  rw [← offs_eq]
  exact h
section AS
variable {n h b LA Lg Bq l Bz : ℕ} [NeZero h]
theorem colAt_parseAS {V ρ : List Bool} {o : ℕ} (hV : Ag V ρ o (nAS n h b LA Lg Bq l Bz)) (g v : ℕ) :
    colAt n h LA (parseAS n h b LA Lg Bq l Bz V).1 g v = colAtN ρ o n h b LA g v := by
  unfold colAt colAtN
  by_cases hg : g < LA
  · by_cases hv : v < n
    · rw [dif_pos hg, dif_pos hv, if_pos ⟨hg, hv⟩]
      show (Fin.ofNat h (parsePiC LA (n * b) (parsePiC n b (parseFin2 b))
        (V.take (LA * (n * b))) ⟨g, hg⟩ ⟨v, hv⟩).val : ℕ) = _
      simp only [Fin.ofNat, Fin.val_mk, parsePiC, parseFin2]
      unfold colN
      have hA : Ag (V.take (LA * (n * b))) ρ o (LA * (n * b)) :=
        ag_take hV _ (by unfold nAS; omega)
      have hg1 : (g + 1) * (n * b) ≤ LA * (n * b) := Nat.mul_le_mul_right _ hg
      rw [Nat.succ_mul] at hg1
      have hB := ag_drop_take hA (g * (n * b)) (n * b) hg1
      have hv1 : (v + 1) * b ≤ n * b := Nat.mul_le_mul_right _ hv
      rw [Nat.succ_mul] at hv1
      have hC := ag_drop_take hB (v * b) b hv1
      rw [natOfBits_take_eq_sl hC]
    · rw [dif_pos hg, dif_neg hv, if_neg (fun h' => hv h'.2)]
  · rw [dif_neg hg, if_neg (fun h' => hg h'.1)]
theorem seedBits_parseSC {Y ρ : List Bool} {o : ℕ} (hY : Ag Y ρ o (nSC l Bz)) :
    seedBits (parseSC l Bz Y) = sl ρ o (nSC l Bz) := by
  unfold seedBits parseSC parseProd
  simp only [bitsOf_parseBits]
  unfold nSC at hY ⊢
  have h1 := ag_take hY (d l + d l) (by omega)
  have h2 := ag_take h1 (d l) (by omega)
  have h3 := ag_drop h1 (d l)
  have h3' := ag_take h3 (d l) (by omega)
  have h4 := ag_drop hY (d l + d l)
  rw [ofFn_getD_eq_sl h2, ofFn_getD_eq_sl (ag_mono h3 (show d l ≤ d l + d l - d l by omega)),
    ofFn_getD_eq_sl (ag_mono h4 (show Bz ≤ d l + d l + Bz - (d l + d l) by omega)), sl_append,
    sl_append]
theorem seedsAt_parseAS {V ρ : List Bool} {o : ℕ} (hV : Ag V ρ o (nAS n h b LA Lg Bq l Bz))
    (g c : ℕ) :
    seedsAt h LA Lg Bq l Bz (parseAS n h b LA Lg Bq l Bz V).2 g c =
      seedsAtN ρ o n h b LA Lg Bq l Bz g c := by
  unfold seedsAt seedsAtN
  by_cases hg : g < LA
  · by_cases hc : c < h
    · rw [dif_pos hg, dif_pos hc, if_pos ⟨hg, hc⟩]
      unfold forestSeeds seedsN
      rw [← ofFn_eq_map_range]
      congr 1; funext φ
      unfold repSeeds
      rw [← ofFn_eq_map_range]
      congr 1; funext ρ'
      unfold seedN
      have hA := ag_drop hV (LA * (n * b))
      have hg1 : (g + 1) * (h * nAC Lg Bq l Bz) ≤ LA * (h * nAC Lg Bq l Bz) :=
        Nat.mul_le_mul_right _ hg
      rw [Nat.succ_mul] at hg1
      have hB := ag_drop_take hA (g * (h * nAC Lg Bq l Bz)) (h * nAC Lg Bq l Bz)
        (by unfold nAS at *; omega)
      have hc1 : (c + 1) * nAC Lg Bq l Bz ≤ h * nAC Lg Bq l Bz := Nat.mul_le_mul_right _ hc
      rw [Nat.succ_mul] at hc1
      have hC := ag_drop_take hB (c * nAC Lg Bq l Bz) (nAC Lg Bq l Bz) hc1
      have hφ1 : (φ.val + 1) * (Bq * nSC l Bz) ≤ Lg * (Bq * nSC l Bz) := Nat.mul_le_mul_right _ φ.2
      rw [Nat.succ_mul] at hφ1
      have hD := ag_drop_take hC (φ * (Bq * nSC l Bz)) (Bq * nSC l Bz) (by unfold nAC; omega)
      have hρ1 : (ρ'.val + 1) * nSC l Bz ≤ Bq * nSC l Bz := Nat.mul_le_mul_right _ ρ'.2
      rw [Nat.succ_mul] at hρ1
      have hE := ag_drop_take hD (ρ' * nSC l Bz) (nSC l Bz) hρ1
      exact seedBits_parseSC hE
    · rw [dif_pos hg, dif_neg hc, if_neg (fun h' => hc h'.2)]
  · rw [dif_neg hg, if_neg (fun h' => hg h'.1)]
end AS
theorem parseAll_st (n r k : ℕ) (ρ : List Bool) (s : Fin (nSt k)) :
    ((parseAll n r k ρ).2.2.1 s).2 = parseAS n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k))
      (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
      ((((((ρ.drop (PT n r k * PB n r k)).drop (n * d (lvF n k))).take
        (∑ s ∈ Finset.range (nSt k), nStS n r k s)).drop (offs (nStS n r k) s)).take
        (nStS n r k s)).drop 0) := rfl
theorem colAt_st (n r k : ℕ) (ρ : List Bool) (s : Fin (nSt k)) (g v : ℕ) :
    colAt n (hA n r k s) (AS.asL (hA n r k s) (ZZ n k)) ((parseAll n r k ρ).2.2.1 s).2.1 g v =
      colAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) g v := by
  rw [parseAll_st, List.drop_zero]
  exact colAt_parseAS (ag_mono (ag_stSeed n r k ρ s) (le_of_eq (Nat.zero_add _).symm)) g v
theorem seedsAt_st (n r k : ℕ) (ρ : List Bool) (s : Fin (nSt k)) (g c : ℕ) :
    seedsAt (hA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
        ((parseAll n r k ρ).2.2.1 s).2.2 g c =
      seedsAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n)
        (BqP n k) (agmLevel n) (BzP n r k) g c := by
  rw [parseAll_st, List.drop_zero]
  exact seedsAt_parseAS (ag_mono (ag_stSeed n r k ρ s) (le_of_eq (Nat.zero_add _).symm)) g c
theorem parseAll_fin (n r k : ℕ) (ρ : List Bool) :
    (parseAll n r k ρ).2.2.2.2 = parseAS n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n)
      (BzP n r k) ((((ρ.drop (PT n r k * PB n r k)).drop (n * d (lvF n k))).drop
        (∑ s ∈ Finset.range (nSt k), nStS n r k s)).drop 0) := rfl
theorem colAt_fin (n r k : ℕ) (ρ : List Bool) (g v : ℕ) :
    colAt n 2 (AS.asL 2 (ZZ n k)) (parseAll n r k ρ).2.2.2.2.1 g v =
      colAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) g v := by
  rw [parseAll_fin, List.drop_zero]
  exact colAt_parseAS (ag_mono (ag_finSeed n r k ρ) (le_of_eq (Nat.zero_add _).symm)) g v
theorem seedsAt_fin (n r k : ℕ) (ρ : List Bool) (g c : ℕ) :
    seedsAt 2 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
        (parseAll n r k ρ).2.2.2.2.2 g c =
      seedsAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n)
        (BzP n r k) g c := by
  rw [parseAll_fin, List.drop_zero]
  exact seedsAt_parseAS (ag_mono (ag_finSeed n r k ρ) (le_of_eq (Nat.zero_add _).symm)) g c
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM
theorem nSN_eq (n r k s : ℕ) : (stBox n r k s).nS = nSN n r k s := rfl
theorem nPN_eq (n r k s : ℕ) : (stBox n r k s).nP = nPN n r k s := rfl
theorem nSF_eq (n r k : ℕ) : (finBox n r k).nS = nSF n r k := rfl
theorem nPF_eq (n r k : ℕ) : (finBox n r k).nP = 0 := by
  show (if n ≤ 2 then n * n * 0 else _ * 0) = 0
  split_ifs <;> simp
theorem blkLen_eq (n r k p s : ℕ) :
    (blkMd (stBox n r k s) p (M2 r k) (d (lvF n k))).length = blkLenN n r k s := by
  rw [length_blkMd, nSN_eq, nPN_eq]; rfl
theorem stLenN_succ (n r k s : ℕ) : stLenN n r k (s + 1) = stLenN n r k s + blkLenN n r k s := by
  unfold stLenN; rw [List.range_succ, List.foldl_append]; rfl
theorem stLenN_eq (n r k p s : ℕ) : (stMd n r k p s).length = stLenN n r k s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [stMd, List.length_append, ih, blkLen_eq, stLenN_succ]
theorem stMd_eq (n r k p s : ℕ) : stMd n r k p s = (List.range s).flatMap (fun j =>
    List.replicate (nSN n r k j) p ++ List.replicate (nPN n r k j * d (lvF n k)) (M2 r k)) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [stMd, ih, List.range_succ, List.flatMap_append]; simp [blkMd, nSN_eq, nPN_eq]
theorem mdAll_eq (n r k p : ℕ) : mdAll n r k p = mdN n r k p := by
  unfold mdAll mdN
  rw [stMd_eq]
  simp [blkMd, nSF_eq, nPF_eq]
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.IMPL.AGM
section Hom
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {hm : R₁ → R₂}
theorem sgnR_hom (hh : O₁.Hom O₂ hm) (c : ℕ) : hm (sgnR O₁ c) = sgnR O₂ c := by
  unfold sgnR; split_ifs <;> simp only [hh.one, hh.neg, hh.zero]
theorem apCP1N_hom (hh : O₁.Hom O₂ hm) (n m i : ℕ) (f : ℕ × ℕ) :
    hm (apCP1N O₁ n m i f) = apCP1N O₂ n m i f := by
  unfold apCP1N; split_ifs <;> simp only [hh.one, hh.zero]
theorem asCP1N_hom (hh : O₁.Hom O₂ hm) (ρ : List Bool) (o n h b LA Lg Bq la Bz m i : ℕ)
    (f : ℕ × ℕ) :
    hm (asCP1N O₁ ρ o n h b LA Lg Bq la Bz m i f) = asCP1N O₂ ρ o n h b LA Lg Bq la Bz m i f := by
  unfold asCP1N
  dsimp only
  split_ifs <;> simp only [hh.mul, sgnR_hom hh, hh.one, hh.zero]
theorem stCP1N_hom (hh : O₁.Hom O₂ hm) (ρ : List Bool) (n r k s i : ℕ) (f : ℕ × ℕ) :
    hm (stCP1N O₁ ρ n r k s i f) = stCP1N O₂ ρ n r k s i f := by
  unfold stCP1N; split_ifs
  · exact apCP1N_hom hh _ _ _ _
  · exact asCP1N_hom hh _ _ _ _ _ _ _ _ _ _ _ _ _
theorem finCP1N_hom (hh : O₁.Hom O₂ hm) (ρ : List Bool) (n r k i : ℕ) (f : ℕ × ℕ) :
    hm (finCP1N O₁ ρ n r k i f) = finCP1N O₂ ρ n r k i f := by
  unfold finCP1N; split_ifs
  · exact apCP1N_hom hh _ _ _ _
  · exact asCP1N_hom hh _ _ _ _ _ _ _ _ _ _ _ _ _
theorem stCP1N_val (l : ℕ) (ρ : List Bool) (n r k s i : ℕ) (f : ℕ × ℕ) :
    (stCP1N (fieldOps (SYN.G l)) ρ n r k s i f).val = stCP1N (gfOps l) ρ n r k s i f :=
  stCP1N_hom (gfHom l) ρ n r k s i f
theorem finCP1N_val (l : ℕ) (ρ : List Bool) (n r k i : ℕ) (f : ℕ × ℕ) :
    (finCP1N (fieldOps (SYN.G l)) ρ n r k i f).val = finCP1N (gfOps l) ρ n r k i f :=
  finCP1N_hom (gfHom l) ρ n r k i f
end Hom
theorem getD_ofFn_mod {F : Type} [Zero F] {m : ℕ} (hm : 0 < m) (y : Fin m → F) (i : ℕ) :
    (List.ofFn y).getD (i % m) 0 = y ⟨i % m, Nat.mod_lt _ hm⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp [Nat.mod_lt _ hm]), List.getElem_ofFn]
theorem div_of_mul_add {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
section AP
variable {F : Type} [Field F] [DecidableEq F]
theorem apCS_val {p : ℕ} (hp : 0 < p) (n m i : ℕ) (f : ℕ × ℕ) :
    ((apBox F n m).cS p () i f).val = apCSN p n i f := by
  simp only [apBox, apCSN, pm_of_pos hp]
  split_ifs
  · exact ZMod.val_one_eq_one_mod p
  · exact ZMod.val_zero
theorem apCP_sum (n m i : ℕ) (f : ℕ × ℕ) (y : Fin m → F) :
    ∑ j : Fin m, (apBox F n m).cP () i f j * y j =
      apCP1N (fieldOps F) n m i f * (List.ofFn y).getD (i % m) 0 := by
  simp only [apBox, apCP1N, fieldOps]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  by_cases hi : i / m = pIdx n f
  · rw [if_pos ⟨hm, hi⟩, one_mul, getD_ofFn_mod hm]
    rw [Finset.sum_eq_single ⟨i % m, Nat.mod_lt _ hm⟩]
    · rw [if_pos (by rw [← hi]; exact (Nat.div_add_mod' i m).symm), one_mul]
    · intro j _ hj
      rw [if_neg, zero_mul]
      intro h
      apply hj
      apply Fin.ext
      show j.val = i % m
      rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    · simp
  · rw [if_neg (fun h => hi h.2), zero_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg, zero_mul]
    intro h
    apply hi
    rw [h, div_of_mul_add j.2]
end AP
theorem sgnCode_cond {U : List ℕ} {f : ℕ × ℕ} :
    (f.1 < f.2 ∧ U.contains f.1 = true ∧ U.contains f.2 = true) ↔ (f.1 < f.2 ∧ f.1 ∈ U ∧ f.2 ∈ U) := by
  simp only [List.contains_iff_mem]
theorem sgnU_eq_sgnR {F : Type} [Field F] [DecidableEq F] (U : List ℕ) (a : ℕ) (f : ℕ × ℕ) :
    (sgnU U a f : F) = sgnR (fieldOps F) (sgnCode U a f) := by
  unfold sgnU sgnCode sgnR
  simp only [List.contains_iff_mem, fieldOps]
  split_ifs <;> simp_all
theorem sgnU_mul_val {p : ℕ} [Fact p.Prime] (U : List ℕ) (a : ℕ) (f : ℕ × ℕ) (x : ℕ) :
    ((sgnU U a f : ZMod p) * (x : ZMod p)).val = sgnZ p (sgnCode U a f) x := by
  have hpm : pm p = p := pm_prime p
  unfold sgnU sgnCode sgnZ
  simp only [List.contains_iff_mem, hpm]
  by_cases hc : f.1 < f.2 ∧ f.1 ∈ U ∧ f.2 ∈ U
  · rw [if_pos hc, if_pos hc]
    by_cases h1 : a = f.1
    · rw [if_pos h1, if_pos h1, one_mul, if_pos rfl, ZMod.val_natCast]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : a = f.2
      · rw [if_pos h2, if_pos h2, if_neg (by norm_num), if_pos rfl, neg_one_mul, val_neg',
          ZMod.val_natCast, Nat.mod_mod]
      · rw [if_neg h2, if_neg h2, zero_mul, ZMod.val_zero]; rfl
  · rw [if_neg hc, if_neg hc, zero_mul, ZMod.val_zero]; rfl
theorem triAt_castT {p : ℕ} (x : T3) (t : ℕ) : triAt (castT p x) t = ((t3At x t : ℕ) : ZMod p) := by
  unfold triAt castT t3At; split_ifs <;> rfl
section AS
variable {F : Type} [Field F] [DecidableEq F]
theorem sampL_eq {ρ : List Bool} {o n h b LA : ℕ} {ω : Fin LA → Fin n → Fin h}
    (hcol : ∀ g v, colAt n h LA ω g v = colAtN ρ o n h b LA g v) (g c : ℕ) :
    sampL n h LA ω g c = sampLN n (colAtN ρ o n h b LA) g c := by
  unfold sampL sampLN; simp only [hcol]
omit [DecidableEq F] in
theorem asCS_val {p : ℕ} [Fact p.Prime] {ρ : List Bool} {o n m h b LA Lg Bq la Bz : ℕ}
    (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq la Bz)
    (hcol : ∀ g v, colAt n h LA ω g v = colAtN ρ o n h b LA g v)
    (hseed : ∀ g c, seedsAt h LA Lg Bq la Bz σ g c = seedsAtN ρ o n h b LA Lg Bq la Bz g c)
    (i : ℕ) (f : ℕ × ℕ) :
    ((asBox (F := F) n m h LA Lg Bq la Bz).cS p (ω, σ) i f).val =
      asCSN p ρ o n h b LA Lg Bq la Bz i f := by
  simp only [asBox, coefS, asCSN]
  split_ifs with hc
  · rw [hcol, hseed, sampL_eq hcol, ← castT_coefN (Fact.out : p.Prime).pos, triAt_castT,
      sgnU_mul_val]
  · exact ZMod.val_zero
theorem asCP_sum {ρ : List Bool} {o n m h b LA Lg Bq la Bz : ℕ}
    (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq la Bz)
    (hcol : ∀ g v, colAt n h LA ω g v = colAtN ρ o n h b LA g v)
    (hseed : ∀ g c, seedsAt h LA Lg Bq la Bz σ g c = seedsAtN ρ o n h b LA Lg Bq la Bz g c)
    (i : ℕ) (f : ℕ × ℕ) (y : Fin m → F) :
    ∑ j : Fin m, (asBox (F := F) n m h LA Lg Bq la Bz).cP (ω, σ) i f j * y j =
      asCP1N (fieldOps F) ρ o n h b LA Lg Bq la Bz m i f * (List.ofFn y).getD (i % m) 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [asCP1N, fieldOps]
  simp only [asBox]
  rw [Finset.sum_eq_single ⟨i % m, Nat.mod_lt _ hm⟩, if_pos rfl, getD_ofFn_mod hm]
  · congr 1
    simp only [coefP, asCP1N, if_pos hm, hcol, hseed, sampL_eq hcol]
    split_ifs <;> first | rfl | (rw [sgnU_eq_sgnR]; rfl)
  · intro j _ hj
    rw [if_neg (fun h => hj (Fin.ext h.symm)), zero_mul]
  · simp
theorem stCS_val {n r k s p : ℕ} [Fact p.Prime] {ρ : List Bool} (sd : (stBox n r k s).Seed)
    (hcol : ∀ g v, colAt n (hA n r k s) (AS.asL (hA n r k s) (ZZ n k)) sd.2.1 g v =
      colAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) g v)
    (hseed : ∀ g c, seedsAt (hA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n) (BqP n k)
        (agmLevel n) (BzP n r k) sd.2.2 g c =
      seedsAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n)
        (BqP n k) (agmLevel n) (BzP n r k) g c)
    (i : ℕ) (f : ℕ × ℕ) :
    ((stBox n r k s).cS p sd i f).val = stCSN p ρ n r k s i f := by
  simp only [stBox, boxIf, stCSN]
  split_ifs
  · exact apCS_val (Fact.out : p.Prime).pos n _ i f
  · exact asCS_val sd.2.1 sd.2.2 hcol hseed i f
theorem stCP_sum {n r k s : ℕ} {ρ : List Bool} (sd : (stBox n r k s).Seed)
    (hcol : ∀ g v, colAt n (hA n r k s) (AS.asL (hA n r k s) (ZZ n k)) sd.2.1 g v =
      colAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) g v)
    (hseed : ∀ g c, seedsAt (hA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n) (BqP n k)
        (agmLevel n) (BzP n r k) sd.2.2 g c =
      seedsAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n)
        (BqP n k) (agmLevel n) (BzP n r k) g c)
    (i : ℕ) (f : ℕ × ℕ) (y : Fin (4 * cc s) → FF n k) :
    ∑ j, (stBox n r k s).cP sd i f j * y j =
      stCP1N (fieldOps (FF n k)) ρ n r k s i f * (List.ofFn y).getD (i % (4 * cc s)) 0 := by
  simp only [stBox, boxIf, stCP1N]
  split_ifs
  · exact apCP_sum n _ i f y
  · exact asCP_sum sd.2.1 sd.2.2 hcol hseed i f y
theorem finCS_val {n r k p : ℕ} [Fact p.Prime] {ρ : List Bool} (sd : (finBox n r k).Seed)
    (hcol : ∀ g v, colAt n 2 (AS.asL 2 (ZZ n k)) sd.2.1 g v =
      colAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) g v)
    (hseed : ∀ g c, seedsAt 2 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
        sd.2.2 g c =
      seedsAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n)
        (BzP n r k) g c)
    (i : ℕ) (f : ℕ × ℕ) :
    ((finBox n r k).cS p sd i f).val = finCSN p ρ n r k i f := by
  simp only [finBox, boxIf, finCSN]
  split_ifs
  · exact apCS_val (Fact.out : p.Prime).pos n _ i f
  · exact asCS_val sd.2.1 sd.2.2 hcol hseed i f
theorem finCP_sum {n r k : ℕ} {ρ : List Bool} (sd : (finBox n r k).Seed)
    (hcol : ∀ g v, colAt n 2 (AS.asL 2 (ZZ n k)) sd.2.1 g v =
      colAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) g v)
    (hseed : ∀ g c, seedsAt 2 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
        sd.2.2 g c =
      seedsAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n)
        (BzP n r k) g c)
    (i : ℕ) (f : ℕ × ℕ) (y : Fin 0 → FF n k) :
    ∑ j, (finBox n r k).cP sd i f j * y j =
      finCP1N (fieldOps (FF n k)) ρ n r k i f * (List.ofFn y).getD (i % 0) 0 := by
  simp only [finBox, boxIf, finCP1N]
  split_ifs
  · exact apCP_sum n _ i f y
  · exact asCP_sum sd.2.1 sd.2.2 hcol hseed i f y
end AS
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.IMPL.AGM
theorem ofFn_eq_range_map {α : Type} (m : ℕ) (g : ℕ → α) :
    (List.ofFn fun j : Fin m => g j.val) = (List.range m).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp
theorem getD_map_b {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl
theorem stFrom_fst_val {F : Type} [Field F] [DecidableEq F] {m ℓ : ℕ} (B : Box F m) {p : ℕ}
    (hp : 0 < p) (M : ℕ) (ofB : (Fin ℓ → ZMod 2) → F) (vb : List ℕ) (i : ℕ) :
    ((stFrom B p M ofB vb).1 i).val = svN p B.nS vb i := by
  have : NeZero p := ⟨by omega⟩
  simp only [stFrom, svN, pm_of_pos hp]
  split_ifs
  · exact ZMod.val_natCast p _
  · exact ZMod.val_zero
theorem g_zero_val (l : ℕ) : (0 : SYN.G l).val = gfZero l := rfl
theorem stFrom_snd_val {n k m : ℕ} (B : Box (FF n k) m) (p M : ℕ) (vb : List ℕ) (i : ℕ) :
    ((stFrom B p M (ofBF n k) vb).2 i).val = pvN (lvF n k) B.nS B.nP M vb i := by
  simp only [stFrom, pvN]
  split_ifs
  · simp only [ofBF]
    rw [← ofFn_eq_range_map]
    congr 1
    funext t
    have e : ((vb.getD (B.nS + i * d (lvF n k) + t) 0 : ℕ) : ZMod M) = 0 ↔
        vb.getD (B.nS + i * d (lvF n k) + t) 0 % M = 0 := by
      rw [CharP.cast_eq_zero_iff (ZMod M) M, Nat.dvd_iff_mod_eq_zero]
    rw [decide_eq_decide]
    by_cases h0 : ((vb.getD (B.nS + i * d (lvF n k) + t) 0 : ℕ) : ZMod M) = 0
    · rw [if_pos h0]
      exact ⟨fun h => absurd rfl h, fun h => absurd (e.1 h0) h⟩
    · rw [if_neg h0]
      exact ⟨fun _ h => h0 (e.2 h), fun _ => one_ne_zero⟩
  · exact g_zero_val _
theorem hom_sum_aux {K R : Type} [Field K] [DecidableEq K] {O : FOps R} {h : K → R}
    (hh : (fieldOps K).Hom O h) (xs : List K) (a : K) :
    h (a + xs.sum) = (xs.map h).foldl O.add (h a) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ← add_assoc, ih, List.map_cons, List.foldl_cons]
    congr 1
    exact hh.add a x
theorem hom_sum {K R : Type} [Field K] [DecidableEq K] {O : FOps R} {h : K → R}
    (hh : (fieldOps K).Hom O h) (xs : List K) : h xs.sum = rSum O (xs.map h) := by
  have := hom_sum_aux hh xs 0
  rw [zero_add] at this
  rw [this, rSum]
  congr 1
  exact hh.zero
theorem zval_sub {p : ℕ} [Fact p.Prime] (a b : ZMod p) : (a - b).val = (zOps p).sub a.val b.val :=
  (zHom p).sub a b
theorem zval_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) : (a * b).val = (zOps p).mul a.val b.val :=
  (zHom p).mul a b
theorem gval_sub {l : ℕ} (a b : SYN.G l) : (a - b).val = (gfOps l).sub a.val b.val :=
  (gfHom l).sub a b
theorem gval_mul {l : ℕ} (a b : SYN.G l) : (a * b).val = (gfOps l).mul a.val b.val :=
  (gfHom l).mul a b
theorem eraseSt_fst_val {l m : ℕ} (B : Box (SYN.G l) m) {p : ℕ} [Fact p.Prime] (s : B.Seed)
    (st : BSt (SYN.G l) p) (recs : List ((ℕ × ℕ) × ZMod p × (Fin m → SYN.G l))) (i : ℕ) :
    ((eraseSt B p s st recs).1 i).val =
      erSN p (fun i => (st.1 i).val) (fun i f => (B.cS p s i f).val) (recs.map recV) i := by
  simp only [eraseSt, erSN, zSum]
  rw [zval_sub, hom_sum (zHom p), List.map_map, List.map_map]
  congr 2
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, recV]
  rw [zval_mul, pm_prime p, val_mod]
theorem eraseSt_snd_val {l m : ℕ} (B : Box (SYN.G l) m) {p : ℕ} (s : B.Seed)
    (st : BSt (SYN.G l) p) (recs : List ((ℕ × ℕ) × ZMod p × (Fin m → SYN.G l)))
    (cP1 : ℕ → ℕ × ℕ → SYN.G l)
    (hcP : ∀ i f (y : Fin m → SYN.G l),
      ∑ j, B.cP s i f j * y j = cP1 i f * (List.ofFn y).getD (i % m) 0) (i : ℕ) :
    ((eraseSt B p s st recs).2 i).val =
      erPN (gfOps l) m (fun i => (st.2 i).val) (fun i f => (cP1 i f).val) (recs.map recV) i := by
  simp only [eraseSt, erPN]
  rw [gval_sub, hom_sum (gfHom l)]
  simp only [List.map_map]
  congr 2
  refine (List.map_map ..).trans ?_
  apply List.map_congr_left
  intro c _
  show (∑ j, B.cP s i c.1 j * c.2.2 j).val = _
  rw [hcP, gval_mul]
  congr 1
  exact (getD_map_b (fun x : SYN.G l => x.val) (List.ofFn c.2.2) (i % m) (0 : SYN.G l)).symm
theorem apDec_val {l p : ℕ} (n m : ℕ) (a : ℕ → ZMod p) (b : ℕ → SYN.G l) :
    ((apBox (SYN.G l) n m).dec p () a b).map (List.map recV) =
      some (apDecN n m (fun i => (a i).val) (fun i => (b i).val)) := by
  simp only [apBox, apDecN, Option.map_some]
  congr 1
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro f _
  simp only [ZMod.val_eq_zero]
  split_ifs
  · rfl
  · simp only [Option.map_some, recV, Option.some.injEq, Prod.mk.injEq, true_and]
    refine List.map_ofFn.trans ?_
    exact ofFn_eq_range_map m (fun j => (b (pIdx n f * m + j)).val)
theorem dedupK_foldl_map {α β : Type} (f : (ℕ × ℕ) × α → (ℕ × ℕ) × β) (hf : ∀ o, (f o).1 = o.1)
    (L acc : List ((ℕ × ℕ) × α)) :
    (L.map f).foldl (fun acc o => if acc.any (fun o' => o'.1 == o.1) then acc else acc ++ [o])
        (acc.map f) =
      (L.foldl (fun acc o => if acc.any (fun o' => o'.1 == o.1) then acc else acc ++ [o]) acc).map f := by
  induction L generalizing acc with
  | nil => rfl
  | cons o L ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← ih]
    congr 1
    have : (acc.map f).any (fun o' => o'.1 == (f o).1) = acc.any (fun o' => o'.1 == o.1) := by
      rw [List.any_map]; congr 1; funext o'; simp [hf]
    rw [this]
    split_ifs <;> simp
theorem dedupK_map {α β : Type} (f : (ℕ × ℕ) × α → (ℕ × ℕ) × β) (hf : ∀ o, (f o).1 = o.1)
    (L : List ((ℕ × ℕ) × α)) : dedupK (L.map f) = (dedupK L).map f := by
  unfold dedupK
  exact dedupK_foldl_map f hf L []
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.AGM HypRecov.IMPL HypRecov.IMPL.AGM
theorem ofFn_getD_eq {F : Type} [Zero F] (m : ℕ) (l : List F) (h : l.length = m) :
    List.ofFn (fun j : Fin m => l.getD j 0) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.getElem_ofFn]
  rw [List.getD_eq_getElem]
theorem getD_map_range_lt {α : Type} (m t : ℕ) (f : ℕ → α) (dflt : α) (h : t < m) :
    ((List.range m).map f).getD t dflt = f t := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
theorem sum_fun_apply {α M : Type} [AddCommMonoid M] {ι : Type} (xs : List α) (f : α → ι → M) (t : ι) :
    (xs.map f).sum t = (xs.map (fun x => f x t)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]
theorem getD_map' {α β : Type} (l : List α) (f : α → β) (i : ℕ) (d : α) (d' : β) (h : f d = d') :
    (l.map f).getD i d' = f (l.getD i d) := by
  subst h; rw [List.getD_map]
section Gen
variable {R : Type} (O : FOps R)
theorem length_vAdd (m : ℕ) (a b : List R) : (vAdd O m a b).length = m := by
  simp [vAdd]
theorem length_vSum (m : ℕ) (xs : List (List R)) : (vSum O m xs).length = m := by
  unfold vSum
  suffices ∀ acc : List R, acc.length = m → (xs.foldl (vAdd O m) acc).length = m from
    this _ (by simp)
  induction xs with
  | nil => intro acc h; exact h
  | cons x xs ih => intro acc _; exact ih _ (length_vAdd O m _ _)
theorem length_vNeg (a : List R) : (vNeg O a).length = a.length := by simp [vNeg]
theorem compRowsPN_len (p l m : ℕ) (U : List ℕ) (regs : List RegsN) (pregs : List (PRegsN R))
    (C : List ℕ) (φ ρ : ℕ) : ∀ r ∈ compRowsPN O p l m U regs pregs C φ ρ, r.2.length = m := by
  intro r hr
  simp only [compRowsPN, List.mem_map] at hr
  obtain ⟨j, -, rfl⟩ := hr
  exact length_vSum O m _
end Gen
section Field
variable {F : Type} [Field F] [DecidableEq F]
def pregsV (m : ℕ) (r : PRegsN F) : PRegs (Fin m → F) :=
  r.map (·.map (·.map (fun y (j : Fin m) => y.getD j 0)))
theorem pregAt_pregsV (m : ℕ) (r : PRegsN F) (φ ρ j : ℕ) :
    pregAt (pregsV m r) φ ρ j = fun t : Fin m => (pregAtN r φ ρ j).getD t 0 := by
  unfold pregAt pregAtN pregsV
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h1 : r[φ]? with
  | none => funext t; simp [h1]
  | some a =>
    cases h2 : a[ρ]? with
    | none => funext t; simp [h2]
    | some b =>
      cases h3 : b[j]? with
      | none => funext t; simp [h2, h3]
      | some c => simp [h2, h3]
theorem getD_vAdd_field (m : ℕ) (a b : List F) (t : ℕ) (ht : t < m) :
    (vAdd (fieldOps F) m a b).getD t 0 = a.getD t 0 + b.getD t 0 := by
  unfold vAdd; rw [getD_map_range_lt _ _ _ _ ht]; rfl
theorem getD_foldl_vAdd (m : ℕ) (xs : List (List F)) (acc : List F) (t : ℕ) (ht : t < m) :
    (xs.foldl (vAdd (fieldOps F) m) acc).getD t 0 = acc.getD t 0 + (xs.map (fun v => v.getD t 0)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, getD_vAdd_field m _ _ t ht]; simp [add_assoc]
theorem vSum_fun (m : ℕ) (xs : List (List F)) :
    (fun t : Fin m => (vSum (fieldOps F) m xs).getD t 0) =
      (xs.map (fun v => fun t : Fin m => v.getD t 0)).sum := by
  funext t
  unfold vSum
  rw [getD_foldl_vAdd m xs _ t t.2, sum_fun_apply]
  simp [fieldOps]
variable {p : ℕ}
def gRow (p m : ℕ) (r : T3 × List F) : Tri p × (Fin m → F) := (castT p r.1, fun t => r.2.getD t 0)
def gOut (m : ℕ) (r : ℕ × ZMod p × (Fin m → F)) : ℕ × ℕ × List F := (r.1, r.2.1.val, List.ofFn r.2.2)
def gRec (m : ℕ) (r : (ℕ × ℕ) × ZMod p × (Fin m → F)) : (ℕ × ℕ) × ℕ × List F :=
  (r.1, r.2.1.val, List.ofFn r.2.2)
theorem compRowsP_cast (hp : 0 < p) (l m : ℕ) (U : List ℕ) (regs : List RegsN) (pregs : List (PRegsN F))
    (C : List ℕ) (φ ρ : ℕ) :
    compRowsP p l U (regs.map (castRegs p)) (pregs.map (pregsV m)) C φ ρ =
      (compRowsPN (fieldOps F) p l m U regs pregs C φ ρ).map (gRow p m) := by
  unfold compRowsP compRowsPN
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, gRow]
  congr 1
  · rw [castT_t3Sum hp]
    simp only [List.zip_map_right, List.filter_map, List.map_map]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, Prod.map_snd, regAt_castRegs]
  · rw [vSum_fun]
    simp only [List.zip_map_right, List.filter_map, List.map_map]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, Prod.map_snd, pregAt_pregsV]
section Prime
variable [hp : Fact p.Prime]
theorem decLevel_snd (N : ℕ) (z : ZMod p) (r : Tri p) :
    decLevel p N z r = ((decLevel p N z r).map Prod.fst).map (fun i => (i, r.1)) := by
  unfold decLevel
  split_ifs <;> rfl
theorem sampDecodeP_cast (m N l : ℕ) (s : List Bool) (rows : List (T3 × List F))
    (hrows : ∀ r ∈ rows, r.2.length = m) :
    (sampDecodeP p N l s (rows.map (gRow p m))).map (gOut m) =
      sampDecodePN p N l s rows := by
  unfold sampDecodeP sampDecodePN
  rw [List.findSome?_map, ← findSome_map_option]
  apply findSome_congr
  intro r hr
  simp only [Function.comp_apply, gRow]
  rw [decLevel_snd, decLevel_castT, Option.map_map, Option.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, gOut, castT]
  rw [ZMod.val_natCast, pm_prime, ofFn_getD_eq m r.2 (hrows r hr)]
theorem repDecodeP_cast (m N l B : ℕ) (seeds : List (List Bool)) (rows : ℕ → List (T3 × List F))
    (hrows : ∀ ρ, ∀ r ∈ rows ρ, r.2.length = m) :
    (repDecodeP p N l B seeds (fun ρ => (rows ρ).map (gRow p m))).map (gOut m) =
      repDecodePN p N l B seeds rows := by
  unfold repDecodeP repDecodePN
  rw [← findSome_map_option]
  congr 1
  funext ρ
  exact sampDecodeP_cast m N l _ (rows ρ) (hrows ρ)
theorem neg_val_eq (a : ZMod p) : (-a).val = (pm p - a.val) % pm p := by
  rw [pm_prime, ZMod.neg_val]
  split_ifs with h
  · subst h; simp
  · have := ZMod.val_lt a
    have : a.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
theorem compQueryP_cast (n l B m : ℕ) (U : List ℕ) (seeds : List (List (List Bool)))
    (regs : List RegsN) (pregs : List (PRegsN F)) (φ : ℕ) (C : List ℕ) :
    (compQueryP p n l B U seeds (regs.map (castRegs p)) (pregs.map (pregsV m)) φ C).map (gRec m) =
      compQueryPN (fieldOps F) p n l B m U seeds regs pregs φ C := by
  unfold compQueryP compQueryPN
  have hr : compRowsP p l U (regs.map (castRegs p)) (pregs.map (pregsV m)) C φ =
      fun ρ => (compRowsPN (fieldOps F) p l m U regs pregs C φ ρ).map (gRow p m) :=
    funext fun ρ => compRowsP_cast hp.out.pos l m U regs pregs C φ ρ
  rw [hr, ← repDecodeP_cast m (n * n) l B _ _ (fun ρ => compRowsPN_len _ p l m U regs pregs C φ ρ),
    Option.map_map, Option.map_map]
  congr 1
  funext r
  rcases r with ⟨i, a, v⟩
  simp only [Function.comp_apply, gRec, gOut]
  by_cases hc : C.contains (i / n) = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    refine ⟨neg_val_eq a, ?_⟩
    simp only [vNeg, List.map_ofFn]
    rfl
theorem logP_map {α β : Type} (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option ((ℕ × ℕ) × α))
    (g : (ℕ × ℕ) × α → (ℕ × ℕ) × β) (hg : ∀ x, (g x).1 = x.1) :
    logP U L (fun φ C => (q φ C).map g) = (logP U L q).map g := by
  have hq : (fun ψ C => ((q ψ C).map g).map Prod.fst) = (fun ψ C => (q ψ C).map Prod.fst) := by
    funext ψ C; rw [Option.map_map]; congr 1; funext x; exact hg x
  unfold logP
  rw [hq, List.map_flatMap]
  congr 1
  funext φ
  rw [List.map_filterMap]
theorem find_map_fst {α β : Type} (lg : List ((ℕ × ℕ) × α)) (g : (ℕ × ℕ) × α → (ℕ × ℕ) × β)
    (hg : ∀ x, (g x).1 = x.1) (e : ℕ × ℕ) :
    (lg.map g).find? (fun o => o.1 == e) = (lg.find? (fun o => o.1 == e)).map g := by
  rw [List.find?_map]
  congr 2
  funext o
  simp [hg]
theorem forest_map {α β : Type} (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option ((ℕ × ℕ) × α))
    (g : (ℕ × ℕ) × α → (ℕ × ℕ) × β) (hg : ∀ x, (g x).1 = x.1) :
    (boruvka U L (fun ψ C => ((fun φ C => (q φ C).map g) ψ C).map Prod.fst)).2.filterMap
      (fun e => (logP U L (fun φ C => (q φ C).map g)).find? (fun o => o.1 == e)) =
    ((boruvka U L (fun ψ C => (q ψ C).map Prod.fst)).2.filterMap
      (fun e => (logP U L q).find? (fun o => o.1 == e))).map g := by
  have hq : (fun ψ C => ((fun φ C => (q φ C).map g) ψ C).map Prod.fst) =
      (fun ψ C => (q ψ C).map Prod.fst) := by
    funext ψ C; simp only [Option.map_map]; congr 1; funext x; exact hg x
  rw [hq, logP_map U L q g hg, List.map_filterMap]
  congr 1
  funext e
  exact find_map_fst _ g hg e
theorem forestDecodeP_eq (n l L B m : ℕ) (U : List ℕ) (seeds : List (List (List Bool)))
    (regs : List RegsN) (pregs : List (PRegsN F)) :
    (forestDecodeP p n l L B U seeds (regs.map (castRegs p)) (pregs.map (pregsV m))).map
      (fun e => (e.1, e.2.1.val, List.ofFn e.2.2)) =
    forestDecodePN (fieldOps F) p n l L B m U seeds regs pregs := by
  have hq : compQueryPN (fieldOps F) p n l B m U seeds regs pregs =
      fun φ C => (compQueryP p n l B U seeds (regs.map (castRegs p)) (pregs.map (pregsV m)) φ C).map
        (gRec m) :=
    funext fun φ => funext fun C => (compQueryP_cast n l B m U seeds regs pregs φ C).symm
  unfold forestDecodePN forestDecodeP
  simp only
  rw [hq, forest_map U L _ (gRec m) (fun _ => rfl)]
  rfl
end Prime
end Field
section Hom
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂}
def pregsMap (h : R₁ → R₂) (r : PRegsN R₁) : PRegsN R₂ := r.map (·.map (·.map (·.map h)))
theorem getD_map_zero (hh : O₁.Hom O₂ h) (a : List R₁) (j : ℕ) :
    (a.map h).getD j O₂.zero = h (a.getD j O₁.zero) := by
  rw [← hh.zero, List.getD_map]
theorem vAdd_map (hh : O₁.Hom O₂ h) (m : ℕ) (a b : List R₁) :
    vAdd O₂ m (a.map h) (b.map h) = (vAdd O₁ m a b).map h := by
  unfold vAdd
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, getD_map_zero hh, hh.add]
theorem vSum_map (hh : O₁.Hom O₂ h) (m : ℕ) (xs : List (List R₁)) :
    vSum O₂ m (xs.map (List.map h)) = (vSum O₁ m xs).map h := by
  unfold vSum
  have h0 : List.replicate m O₂.zero = (List.replicate m O₁.zero).map h := by
    rw [List.map_replicate, hh.zero]
  rw [h0]
  generalize List.replicate m O₁.zero = acc
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, vAdd_map hh, ih]
theorem vNeg_map (hh : O₁.Hom O₂ h) (a : List R₁) : vNeg O₂ (a.map h) = (vNeg O₁ a).map h := by
  simp [vNeg, List.map_map, Function.comp_def, hh.neg]
theorem pregAtN_map (r : PRegsN R₁) (φ ρ j : ℕ) :
    pregAtN (pregsMap h r) φ ρ j = (pregAtN r φ ρ j).map h := by
  unfold pregAtN pregsMap
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h1 : r[φ]? with
  | none => simp
  | some a =>
    cases h2 : a[ρ]? with
    | none => simp [h2]
    | some b =>
      cases h3 : b[j]? with
      | none => simp [h2, h3]
      | some c => simp [h2, h3]
theorem compRowsPN_map (hh : O₁.Hom O₂ h) (p l m : ℕ) (U : List ℕ) (regs : List RegsN)
    (pregs : List (PRegsN R₁)) (C : List ℕ) (φ ρ : ℕ) :
    compRowsPN O₂ p l m U regs (pregs.map (pregsMap h)) C φ ρ =
      (compRowsPN O₁ p l m U regs pregs C φ ρ).map (fun r => (r.1, r.2.map h)) := by
  unfold compRowsPN
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  rw [← vSum_map hh]
  simp only [List.zip_map_right, List.filter_map, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, Prod.map_snd, pregAtN_map]
theorem sampDecodePN_map (p N l : ℕ) (s : List Bool) (rows : List (T3 × List R₁)) :
    sampDecodePN p N l s (rows.map (fun r => (r.1, r.2.map h))) =
      (sampDecodePN p N l s rows).map (fun r => (r.1, r.2.1, r.2.2.map h)) := by
  unfold sampDecodePN
  rw [List.findSome?_map, ← findSome_map_option]
  congr 1
  funext r
  simp only [Function.comp_apply, Option.map_map]
  rfl
theorem repDecodePN_map (p N l B : ℕ) (seeds : List (List Bool)) (rows : ℕ → List (T3 × List R₁)) :
    repDecodePN p N l B seeds (fun ρ => (rows ρ).map (fun r => (r.1, r.2.map h))) =
      (repDecodePN p N l B seeds rows).map (fun r => (r.1, r.2.1, r.2.2.map h)) := by
  unfold repDecodePN
  rw [← findSome_map_option]
  congr 1
  funext ρ
  exact sampDecodePN_map p N l _ (rows ρ)
theorem compQueryPN_map (hh : O₁.Hom O₂ h) (p n l B m : ℕ) (U : List ℕ)
    (seeds : List (List (List Bool))) (regs : List RegsN) (pregs : List (PRegsN R₁)) (φ : ℕ)
    (C : List ℕ) :
    compQueryPN O₂ p n l B m U seeds regs (pregs.map (pregsMap h)) φ C =
      (compQueryPN O₁ p n l B m U seeds regs pregs φ C).map (fun e => (e.1, e.2.1, e.2.2.map h)) := by
  unfold compQueryPN
  have hr : compRowsPN O₂ p l m U regs (pregs.map (pregsMap h)) C φ =
      fun ρ => (compRowsPN O₁ p l m U regs pregs C φ ρ).map (fun r => (r.1, r.2.map h)) :=
    funext fun ρ => compRowsPN_map hh p l m U regs pregs C φ ρ
  rw [hr, repDecodePN_map, Option.map_map, Option.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply]
  split_ifs
  · rfl
  · simp [vNeg_map hh]
theorem forestDecodePN_map (hh : O₁.Hom O₂ h) (p n l L B m : ℕ) (U : List ℕ)
    (seeds : List (List (List Bool))) (regs : List RegsN) (pregs : List (PRegsN R₁)) :
    forestDecodePN O₂ p n l L B m U seeds regs (pregs.map (·.map (·.map (·.map (·.map h))))) =
      (forestDecodePN O₁ p n l L B m U seeds regs pregs).map (fun e => (e.1, e.2.1, e.2.2.map h)) := by
  show forestDecodePN O₂ p n l L B m U seeds regs (pregs.map (pregsMap h)) = _
  have hq : compQueryPN O₂ p n l B m U seeds regs (pregs.map (pregsMap h)) =
      fun φ C => (compQueryPN O₁ p n l B m U seeds regs pregs φ C).map
        (fun e => (e.1, e.2.1, e.2.2.map h)) :=
    funext fun φ => funext fun C => compQueryPN_map hh p n l B m U seeds regs pregs φ C
  unfold forestDecodePN
  simp only
  rw [hq]
  exact forest_map U L (compQueryPN O₁ p n l B m U seeds regs pregs) _ (fun _ => rfl)
end Hom
theorem forestDecodeP_gf {p : ℕ} [Fact p.Prime] (l' n l L B m : ℕ) (U : List ℕ)
    (seeds : List (List (List Bool))) (regs : List RegsN) (pregs : List (PRegsN (SYN.G l'))) :
    (forestDecodeP p n l L B U seeds (regs.map (castRegs p)) (pregs.map (pregsV m))).map recV =
      forestDecodePN (gfOps l') p n l L B m U seeds regs
        (pregs.map (·.map (·.map (·.map (·.map Subtype.val))))) := by
  refine Eq.trans ?_ (forestDecodePN_map (gfHom l') p n l L B m U seeds regs pregs).symm
  rw [← forestDecodeP_eq, List.map_map]
  rfl
theorem map_eq_self' {α : Type} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) : l.map f = l :=
  (List.map_congr_left h).trans (List.map_id _)
theorem forestDecodeP_gf_raw {p : ℕ} [Fact p.Prime] (l' n l L B m : ℕ) (U : List ℕ)
    (seeds : List (List (List Bool))) (regs : List RegsN) (pregs : List (PRegsN (List Bool)))
    (hv : ∀ r ∈ pregs, ∀ a ∈ r, ∀ b ∈ a, ∀ c ∈ b, ∀ e ∈ c, e.length = d l') :
    (forestDecodeP p n l L B U seeds (regs.map (castRegs p))
      ((pregs.map (pregsMap (GFB.mkB l'))).map (pregsV m))).map recV =
      forestDecodePN (gfOps l') p n l L B m U seeds regs pregs := by
  rw [forestDecodeP_gf]
  congr 1
  rw [List.map_map]
  refine map_eq_self' fun r hr => ?_
  simp only [Function.comp_apply, pregsMap, List.map_map]
  refine map_eq_self' fun a ha => ?_
  simp only [Function.comp_apply, List.map_map]
  refine map_eq_self' fun b hb => ?_
  simp only [Function.comp_apply, List.map_map]
  refine map_eq_self' fun c hc => ?_
  simp only [Function.comp_apply]
  show List.map (fun x : GFB l' => x.1) (List.map (GFB.mkB l') c) = c
  rw [List.map_map]
  exact map_eq_self' fun e he => gfFit_of_length (hv r hr a ha b hb c hc e he)
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.IMPL.AGM
theorem castT_val {p : ℕ} [NeZero p] (x y z : ZMod p) :
    castT p (x.val, y.val, z.val) = (x, y, z) := by
  simp [castT]
theorem readRegs_cast {p : ℕ} [NeZero p] (a : ℕ → ZMod p) (n Lg Bq la g x : ℕ) :
    readRegs n Lg Bq la a g x = castRegs p (readRegsN (fun i => (a i).val) n Lg Bq la g x) := by
  unfold readRegs readRegsN castRegs
  simp only [List.map_map]
  refine List.map_congr_left fun φ _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun ρ _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  exact (castT_val _ _ _).symm
theorem readPRegs_v {F : Type} [Field F] [DecidableEq F] (m : ℕ) (b : ℕ → F) (n Lg Bq la g x : ℕ) :
    readPRegs n m Lg Bq la b g x = pregsV m (readPRegsN b n m Lg Bq la g x) := by
  unfold readPRegs readPRegsN pregsV
  simp only [List.map_map]
  refine List.map_congr_left fun φ _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun ρ _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  funext t
  exact (getD_map_range_lt m t (fun t => b (ixP n m Lg Bq la g x φ ρ j t)) 0 t.2).symm
theorem readPRegsN_val {l : ℕ} (b : ℕ → SYN.G l) (n m Lg Bq la g x : ℕ) :
    (readPRegsN b n m Lg Bq la g x).map (·.map (·.map (·.map Subtype.val))) =
      readPRegsN (fun i => (b i).val) n m Lg Bq la g x := by
  unfold readPRegsN
  rw [List.map_map]
  refine List.map_congr_left fun φ _ => ?_
  simp only [Function.comp_apply]
  rw [List.map_map]
  refine List.map_congr_left fun ρ _ => ?_
  simp only [Function.comp_apply]
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  exact List.map_map ..
section AS
variable {l p : ℕ} [Fact p.Prime] {ρ : List Bool} {o n m h b LA Lg Bq la Bz : ℕ}
theorem classRecs_val (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq la Bz)
    (hcol : ∀ g v, colAt n h LA ω g v = colAtN ρ o n h b LA g v)
    (hseed : ∀ g c, seedsAt h LA Lg Bq la Bz σ g c = seedsAtN ρ o n h b LA Lg Bq la Bz g c)
    (a : ℕ → ZMod p) (bb : ℕ → SYN.G l) (g c : ℕ) :
    (classRecs (F := SYN.G l) n m h LA Lg Bq la Bz p ω σ a bb g c).map recV =
      classRecsN (gfOps l) p n m h LA Lg Bq la (colAtN ρ o n h b LA)
        (seedsAtN ρ o n h b LA Lg Bq la Bz) (fun i => (a i).val) (fun i => (bb i).val) g c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold classRecs classRecsN
  dsimp only
  rw [sampL_eq hcol, hseed]
  have h1 : (sampLN n (colAtN ρ o n h b LA) g c).map (readRegs n Lg Bq la a g) =
      ((sampLN n (colAtN ρ o n h b LA) g c).map
        (readRegsN (fun i => (a i).val) n Lg Bq la g)).map (castRegs p) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => readRegs_cast a n Lg Bq la g x
  have h2 : (sampLN n (colAtN ρ o n h b LA) g c).map (readPRegs n m Lg Bq la bb g) =
      ((sampLN n (colAtN ρ o n h b LA) g c).map (readPRegsN bb n m Lg Bq la g)).map (pregsV m) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => readPRegs_v m bb n Lg Bq la g x
  rw [h1, h2, forestDecodeP_gf, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => readPRegsN_val bb n m Lg Bq la g x
theorem asDec_val (ω : Fin LA → Fin n → Fin h) (σ : Fin LA → Fin h → ACoin Lg Bq la Bz)
    (hcol : ∀ g v, colAt n h LA ω g v = colAtN ρ o n h b LA g v)
    (hseed : ∀ g c, seedsAt h LA Lg Bq la Bz σ g c = seedsAtN ρ o n h b LA Lg Bq la Bz g c)
    (a : ℕ → ZMod p) (bb : ℕ → SYN.G l) :
    ((asBox (F := SYN.G l) n m h LA Lg Bq la Bz).dec p (ω, σ) a bb).map (List.map recV) =
      some (asDecN (gfOps l) p n m h LA Lg Bq la (colAtN ρ o n h b LA)
        (seedsAtN ρ o n h b LA Lg Bq la Bz) (fun i => (a i).val) (fun i => (bb i).val)) := by
  simp only [asBox, asDecN, Option.map_some]
  congr 1
  rw [← dedupK_map recV (fun _ => rfl), List.map_flatMap]
  refine congrArg (fun F => dedupK (List.flatMap F (List.range LA))) (funext fun g => ?_)
  rw [List.map_flatMap]
  refine congrArg (fun F => List.flatMap F (List.range h)) (funext fun c => ?_)
  exact classRecs_val ω σ hcol hseed a bb g c
end AS
theorem stDec_val {n r k s p : ℕ} [Fact p.Prime] {ρ : List Bool} (sd : (stBox n r k s).Seed)
    (hcol : ∀ g v, colAt n (hA n r k s) (AS.asL (hA n r k s) (ZZ n k)) sd.2.1 g v =
      colAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) g v)
    (hseed : ∀ g c, seedsAt (hA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n) (BqP n k)
        (agmLevel n) (BzP n r k) sd.2.2 g c =
      seedsAtN ρ (offS n r k s) n (hA n r k s) (bA n r k s) (AS.asL (hA n r k s) (ZZ n k)) (agmL n)
        (BqP n k) (agmLevel n) (BzP n r k) g c)
    (a : ℕ → ZMod p) (bb : ℕ → FF n k) :
    ((stBox n r k s).dec p sd a bb).map (List.map recV) =
      some (stDecN (gfOps (lvF n k)) p ρ n r k s (fun i => (a i).val) (fun i => (bb i).val)) := by
  simp only [stBox, boxIf, stDecN]
  split_ifs
  · exact apDec_val n _ a bb
  · exact asDec_val sd.2.1 sd.2.2 hcol hseed a bb
theorem finDecN_irrel {R : Type} (O : FOps R) (p : ℕ) (ρ : List Bool) (n r k : ℕ) (aN : ℕ → ℕ)
    (bN bN' : ℕ → R) : finDecN O p ρ n r k aN bN = finDecN O p ρ n r k aN bN' := by
  unfold finDecN apDecN asDecN classRecsN readPRegsN
  simp only [List.range_zero, List.map_nil]
theorem finDec_val {n r k p : ℕ} [Fact p.Prime] {ρ : List Bool} (sd : (finBox n r k).Seed)
    (hcol : ∀ g v, colAt n 2 (AS.asL 2 (ZZ n k)) sd.2.1 g v =
      colAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) g v)
    (hseed : ∀ g c, seedsAt 2 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n) (BzP n r k)
        sd.2.2 g c =
      seedsAtN ρ (offF n r k) n 2 1 (AS.asL 2 (ZZ n k)) (agmL n) (BqP n k) (agmLevel n)
        (BzP n r k) g c)
    (a : ℕ → ZMod p) (bb : ℕ → FF n k) (bN : ℕ → List Bool) :
    ((finBox n r k).dec p sd a bb).map (List.map recV) =
      some (finDecN (gfOps (lvF n k)) p ρ n r k (fun i => (a i).val) bN) := by
  rw [finDecN_irrel (gfOps (lvF n k)) p ρ n r k _ bN (fun i => (bb i).val)]
  simp only [finBox, boxIf, finDecN]
  split_ifs
  · exact apDec_val n _ a bb
  · exact asDec_val sd.2.1 sd.2.2 hcol hseed a bb
section Parse
variable {n r k : ℕ} (ρ : List Bool)
theorem stCS_eq {p : ℕ} [Fact p.Prime] (s : Fin (nSt k)) (i : ℕ) (f : ℕ × ℕ) :
    ((stBox n r k s).cS p ((parseAll n r k ρ).2.2.1 s) i f).val = stCSN p ρ n r k s i f :=
  stCS_val _ (colAt_st n r k ρ s) (seedsAt_st n r k ρ s) i f
theorem stCP_eq (s : Fin (nSt k)) (i : ℕ) (f : ℕ × ℕ) (y : Fin (4 * cc s) → FF n k) :
    ∑ j, (stBox n r k s).cP ((parseAll n r k ρ).2.2.1 s) i f j * y j =
      stCP1N (fieldOps (FF n k)) ρ n r k s i f * (List.ofFn y).getD (i % (4 * cc s)) 0 :=
  stCP_sum _ (colAt_st n r k ρ s) (seedsAt_st n r k ρ s) i f y
theorem finCS_eq {p : ℕ} [Fact p.Prime] (i : ℕ) (f : ℕ × ℕ) :
    ((finBox n r k).cS p (parseAll n r k ρ).2.2.2 i f).val = finCSN p ρ n r k i f :=
  finCS_val _ (colAt_fin n r k ρ) (seedsAt_fin n r k ρ) i f
theorem finCP_eq (i : ℕ) (f : ℕ × ℕ) (y : Fin 0 → FF n k) :
    ∑ j, (finBox n r k).cP (parseAll n r k ρ).2.2.2 i f j * y j =
      finCP1N (fieldOps (FF n k)) ρ n r k i f * (List.ofFn y).getD (i % 0) 0 :=
  finCP_sum _ (colAt_fin n r k ρ) (seedsAt_fin n r k ρ) i f y
theorem stDec_eq {p : ℕ} [Fact p.Prime] (s : Fin (nSt k)) (a : ℕ → ZMod p) (bb : ℕ → FF n k) :
    ((stBox n r k s).dec p ((parseAll n r k ρ).2.2.1 s) a bb).map (List.map recV) =
      some (stDecN (gfOps (lvF n k)) p ρ n r k s (fun i => (a i).val) (fun i => (bb i).val)) :=
  stDec_val _ (colAt_st n r k ρ s) (seedsAt_st n r k ρ s) a bb
theorem finDec_eq {p : ℕ} [Fact p.Prime] (a : ℕ → ZMod p) (bb : ℕ → FF n k) (bN : ℕ → List Bool) :
    ((finBox n r k).dec p (parseAll n r k ρ).2.2.2 a bb).map (List.map recV) =
      some (finDecN (gfOps (lvF n k)) p ρ n r k (fun i => (a i).val) bN) :=
  finDec_val _ (colAt_fin n r k ρ) (seedsAt_fin n r k ρ) a bb bN
end Parse
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.IMPL HypRecov.LA HypRecov.PADE
section Field
variable {F : Type} [Field F] [DecidableEq F]
theorem foldl_add_eq (l : List F) (a : F) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]
theorem rSum_field (l : List F) : rSum (fieldOps F) l = l.sum := by
  unfold rSum
  rw [show (fieldOps F).add = (· + ·) from rfl, foldl_add_eq]
  show 0 + l.sum = l.sum
  rw [zero_add]
theorem foldl_mulc_eq (x a : F) (j : ℕ) :
    (List.replicate j true).foldl (fun a _ => a * x) a = a * x ^ j := by
  induction j generalizing a with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
theorem rPow_field (x : F) (j : ℕ) : rPow (fieldOps F) x j = x ^ j := by
  unfold rPow
  rw [show (fun a (_ : Bool) => (fieldOps F).mul a x) = (fun a _ => a * x) from rfl,
    foldl_mulc_eq]
  show 1 * x ^ j = x ^ j
  rw [one_mul]
theorem rMomN_field (c : ℕ) (x : F × F × F) (j : ℕ) : rMomN (fieldOps F) c x j = momN c x j := by
  unfold rMomN momN
  simp only [rPow_field]; rfl
theorem rMomOf_field (c : ℕ) (R : List (F × F × F)) :
    rMomOf (fieldOps F) c R = List.ofFn (momOf c R) := by
  apply List.ext_getElem
  · simp [rMomOf]
  · intro i h1 h2
    simp [rMomOf, momOf, rSum_field, rMomN_field]
theorem rTagL_field (t : List F) (e : List ℕ) : rTagL (fieldOps F) t e = tagL t e := by
  unfold rTagL tagL
  rw [rSum_field]; rfl
theorem rBetaL_field (n : ℕ) (elt : ℕ → F) (f : ℕ × ℕ) (ℓ : ℕ) (e : List ℕ) :
    rBetaL (fieldOps F) n elt f ℓ e = betaL n elt f ℓ e := by
  unfold rBetaL betaL
  rw [rSum_field]; rfl
theorem rTripL_field (n : ℕ) (elt : ℕ → F) (t : List F) (f : ℕ × ℕ) (e : List ℕ) :
    rTripL (fieldOps F) n elt t f e = tripL n elt t f e := by
  unfold rTripL tripL
  rw [rTagL_field, rBetaL_field, rBetaL_field]
theorem rResidL_field (n : ℕ) (elt : ℕ → F) (t : List F) (c : ℕ) (f : ℕ × ℕ) (L : List F)
    (dD : List (List ℕ)) : rResidL (fieldOps F) n elt t c f L dD = residL n elt t c f L dD := by
  unfold rResidL residL
  simp only [rSum_field, rMomN_field, rTripL_field]; rfl
theorem rLamOf_field (xs : List F) : rLamOf (fieldOps F) xs = lamOf xs := by
  unfold rLamOf lamOf
  rw [List.foldl_reverse]
  simp only [rMul_field]; rfl
theorem rPsd_field (D nb : ℕ) (g : F) (w : ℕ) (s : List F) :
    rPsd (fieldOps F) D nb g w s = psdTr D ((List.range nb).map (g ^ ·)) w s := by
  unfold rPsd psdTr
  rw [SYN.rPadeLam_field]
  congr 1
  funext lam
  rw [rMonic_field, SYN.rRootsTrG_field]; rfl
theorem rPsd_fieldG (l : ℕ) : rPsd (fieldOps (SYN.G l)) (d l) (d l) (SYN.gRoot l) = psdG l := by
  funext w s
  rw [rPsd_field]; rfl
theorem rCf_field (w : ℕ) (s xs : List F) : rCf (fieldOps F) w s xs = cfFor w s xs := by
  unfold rCf cfFor
  rw [rLamOf_field, show SYN.rPadeCoef (fieldOps F) w s (lamOf xs) = padeCoef w s (lamOf xs) from
    funext (SYN.rPadeCoef_field w s _)]
theorem rDecodeLink_field (D nb : ℕ) (g : F) (w c : ℕ) (L : List F) :
    rDecodeLink (fieldOps F) D nb g w c L =
      decodeLink (psdTr D ((List.range nb).map (g ^ ·))) cfFor w c L := by
  unfold rDecodeLink decodeLink
  rw [rPsd_field]
  simp only [rCf_field]
  rfl
theorem rDecodeLink_fieldG (l w c : ℕ) (L : List (SYN.G l)) :
    rDecodeLink (fieldOps (SYN.G l)) (d l) (d l) (SYN.gRoot l) w c L =
      decodeLink (psdG l) cfFor w c L :=
  rDecodeLink_field _ _ _ _ _ _
theorem rLinkF_field (n c D' nb : ℕ) (g : F) (elt : ℕ → F) (t : List F) (A : List (ARec F))
    (Cp : List (CRec F)) (D : List (List ℕ)) (u v : ℕ) :
    rLinkF (fieldOps F) n c D' nb g elt t A Cp D u v =
      linkF n c (psdTr D' ((List.range nb).map (g ^ ·))) cfFor elt t A Cp D u v := by
  unfold rLinkF linkF lookA lookC
  simp only [rTagL_field, rDecodeLink_field, rResidL_field]
  rfl
theorem rLinkF_fieldG (n c l : ℕ) (elt : ℕ → SYN.G l) (t : List (SYN.G l)) (A : List (ARec (SYN.G l)))
    (Cp : List (CRec (SYN.G l))) (D : List (List ℕ)) (u v : ℕ) :
    rLinkF (fieldOps (SYN.G l)) n c (d l) (d l) (SYN.gRoot l) elt t A Cp D u v =
      linkF n c (psdG l) cfFor elt t A Cp D u v :=
  rLinkF_field _ _ _ _ _ _ _ _ _ _ _ _
theorem rPowList_field (a : F) (u : ℕ) : rPowList (fieldOps F) a u = powList a u := by
  unfold rPowList powList
  simp only [rPow_field]
theorem rRatRow_field (u : ℕ) (pt : F × F) : rRatRow (fieldOps F) u pt = ratRow u pt := by
  unfold rRatRow ratRow
  rw [rPowList_field, rPow_field]; rfl
theorem rRatRecon_field' (u : ℕ) (pts : List (F × F)) :
    rRatRecon (fieldOps F) u pts = ratRecon u pts := by
  unfold rRatRecon ratRecon
  have hn : ((pts.take (2 * u)).map (fun p => ((fieldOps F).norm p.1, (fieldOps F).norm p.2))) =
      pts.take (2 * u) := by
    simp [fieldOps]
  simp only [hn]
  by_cases h : pts.length < 2 * u
  · simp only [h, if_true]
  · simp only [h, if_false]
    rw [show rRatRow (fieldOps F) u = ratRow u from funext (rRatRow_field u), rGauss_field]
    generalize rGauss (fieldOps F) _ _ = G
    rcases G with ⟨_ | _, x⟩ <;> rfl
theorem rRatRecon_field : rRatRecon (fieldOps F) = ratRecon (F := F) := by
  funext u pts; exact rRatRecon_field' u pts
theorem cntN_field (A : List (ARec F)) (Cp : List (CRec F)) (D : List (List ℕ)) (u v : ℕ) :
    cntN A Cp D u v = cntF A Cp D u v := by
  unfold cntN cntF lookN lookA lookC
  cases A.find? (fun a => a.1 == npair u v) <;> cases Cp.find? (fun a => a.1 == npair u v) <;> rfl
theorem crossN_fieldA (P0 : List ℕ) (A : List (ARec F)) : crossN P0 A = crossA P0 A := rfl
theorem crossN_fieldC (P0 : List ℕ) (Cp : List (CRec F)) : crossN P0 Cp = crossC P0 Cp := rfl
end Field
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.IMPL FOps
section Map
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
include hh
theorem rSum_map (l : List R₁) : rSum O₂ (l.map h) = h (rSum O₁ l) := by
  unfold rSum
  rw [← hh.zero]
  exact foldl_map_hom' h h _ _ (fun s a => (hh.add s a).symm) l _
theorem rPow_map (x : R₁) (j : ℕ) : rPow O₂ (h x) j = h (rPow O₁ x j) := by
  unfold rPow
  rw [← hh.one]
  have := foldl_map_hom' h (fun b : Bool => b) (fun a (_ : Bool) => O₁.mul a x)
    (fun a (_ : Bool) => O₂.mul a (h x)) (fun s a => (hh.mul s x).symm) (List.replicate j true) O₁.one
  rw [List.map_id'] at this
  exact this
theorem rMomN_map (c : ℕ) (x : R₁ × R₁ × R₁) (j : ℕ) :
    rMomN O₂ c (tMap h x) j = h (rMomN O₁ c x j) := by
  unfold rMomN tMap
  split_ifs <;> simp only [rPow_map hh, hh.mul]
theorem rMomOf_map (c : ℕ) (R : List (R₁ × R₁ × R₁)) :
    rMomOf O₂ c (R.map (tMap h)) = (rMomOf O₁ c R).map h := by
  unfold rMomOf
  simp only [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  rw [← rSum_map hh, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact rMomN_map hh c x j
theorem rTagL_map (t : List R₁) (e : List ℕ) : rTagL O₂ (t.map h) e = h (rTagL O₁ t e) := by
  unfold rTagL
  rw [← rSum_map hh, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  exact getD_map_hom hh t v
theorem rBetaL_map (n : ℕ) (elt : ℕ → R₁) (f : ℕ × ℕ) (ℓ : ℕ) (e : List ℕ) :
    rBetaL O₂ n (h ∘ elt) f ℓ e = h (rBetaL O₁ n elt f ℓ e) := by
  unfold rBetaL
  rw [← rSum_map hh, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply, hh.inv, hh.sub]
theorem rTripL_map (n : ℕ) (elt : ℕ → R₁) (t : List R₁) (f : ℕ × ℕ) (e : List ℕ) :
    rTripL O₂ n (h ∘ elt) (t.map h) f e = tMap h (rTripL O₁ n elt t f e) := by
  unfold rTripL tMap
  rw [rTagL_map hh, rBetaL_map hh, rBetaL_map hh]
theorem rResidL_map (n : ℕ) (elt : ℕ → R₁) (t : List R₁) (c : ℕ) (f : ℕ × ℕ) (L : List R₁)
    (dD : List (List ℕ)) :
    rResidL O₂ n (h ∘ elt) (t.map h) c f (L.map h) dD = (rResidL O₁ n elt t c f L dD).map h := by
  unfold rResidL
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, hh.sub, getD_map_hom hh, ← rSum_map hh, List.map_map]
  congr 2
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, rTripL_map hh, rMomN_map hh]
theorem rLamOf_map (xs : List R₁) : rLamOf O₂ (xs.map h) = (rLamOf O₁ xs).map h := by
  unfold rLamOf
  rw [← List.map_reverse]
  have h1 : [O₂.one] = [O₁.one].map h := by simp [hh.one]
  rw [h1]
  exact foldl_map_hom' (List.map h) h _ _ (fun s a => by
    rw [show [O₂.one, O₂.neg (h a)] = [O₁.one, O₁.neg a].map h by simp [hh.one, hh.neg],
      rMul_map hh]) _ _
theorem rPsd_map (D nb : ℕ) (g : R₁) (w : ℕ) (s : List R₁) :
    rPsd O₂ D nb (h g) w (s.map h) = (rPsd O₁ D nb g w s).map (List.map h) := by
  unfold rPsd
  rw [SYN.rPadeLam_map hh]
  cases SYN.rPadeLam O₁ w s with
  | none => rfl
  | some lam =>
    simp only [Option.map_some, Option.bind_some]
    rw [rMonic_map hh, SYN.rRootsTrG_map hh]
    cases SYN.rRootsTrG O₁ D nb g (rMonic O₁ lam) with
    | none => rfl
    | some rs => simp [List.map_map, Function.comp_def, hh.inv]
theorem rCf_map (w : ℕ) (s xs : List R₁) : rCf O₂ w (s.map h) (xs.map h) = (rCf O₁ w s xs).map h := by
  unfold rCf
  rw [rLamOf_map hh, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x _
  exact SYN.rPadeCoef_map hh w s _ x
theorem rDecodeLink_map (D nb : ℕ) (g : R₁) (w c : ℕ) (L : List R₁) :
    rDecodeLink O₂ D nb (h g) w c (L.map h) = (rDecodeLink O₁ D nb g w c L).map (List.map (tMap h)) := by
  unfold rDecodeLink
  rw [← List.map_take, rPsd_map hh]
  cases rPsd O₁ D nb g w (L.take (2 * c)) with
  | none => rfl
  | some τs =>
    simp only [Option.map_some, List.length_map]
    split_ifs with hl
    · simp only [Option.map_some, ← List.map_drop, ← List.map_take, rCf_map hh, List.zip_map]
      rfl
    · rfl
theorem rLinkF_map (n c D' nb : ℕ) (g : R₁) (elt : ℕ → R₁) (t : List R₁)
    (A : List ((ℕ × ℕ) × ℕ × List (R₁ × R₁ × R₁))) (Cp : List ((ℕ × ℕ) × ℕ × List R₁))
    (D : List (List ℕ)) (u v : ℕ) :
    rLinkF O₂ n c D' nb (h g) (h ∘ elt) (t.map h) (A.map (aMap h)) (Cp.map (cMap h)) D u v =
      (rLinkF O₁ n c D' nb g elt t A Cp D u v).map (tMap h) := by
  unfold rLinkF
  rw [List.find?_map, List.find?_map]
  have e1 : ((fun a : (ℕ × ℕ) × ℕ × List (R₂ × R₂ × R₂) => a.1 == npair u v) ∘ aMap h) =
      (fun a => a.1 == npair u v) := rfl
  have e2 : ((fun a : (ℕ × ℕ) × ℕ × List R₂ => a.1 == npair u v) ∘ cMap h) =
      (fun a => a.1 == npair u v) := rfl
  rw [e1, e2]
  cases A.find? (fun a => a.1 == npair u v) with
  | some a =>
    simp only [Option.map_some, aMap, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp_apply, tMap, rTagL_map hh, hh.eqb]
  | none =>
    simp only [Option.map_none]
    cases Cp.find? (fun a => a.1 == npair u v) with
    | none => rfl
    | some cr =>
      simp only [Option.map_some, cMap]
      rw [rResidL_map hh, rDecodeLink_map hh]
      cases rDecodeLink O₁ D' nb g (cr.2.1 - (dPair D u v).length) c
        (rResidL O₁ n elt t c (npair u v) cr.2.2 (dPair D u v)) with
      | none => rfl
      | some R => rfl
theorem rPow_map' (x : R₁) (j : ℕ) : h (rPow O₁ x j) = rPow O₂ (h x) j := (rPow_map hh x j).symm
theorem rPowList_map (a : R₁) (u : ℕ) : rPowList O₂ (h a) u = (rPowList O₁ a u).map h := by
  unfold rPowList
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  exact rPow_map hh a j
theorem rRatRow_map (u : ℕ) (a b : R₁) :
    rRatRow O₂ u (h a, h b) = ((rRatRow O₁ u (a, b)).1.map h, h (rRatRow O₁ u (a, b)).2) := by
  unfold rRatRow
  simp only [rPowList_map hh, rPow_map hh, hh.mul, List.map_append, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, hh.mul, hh.neg]
theorem rRatRecon_map (u : ℕ) (pts : List (R₁ × R₁)) :
    rRatRecon O₂ u (pts.map (fun p => (h p.1, h p.2))) = (rRatRecon O₁ u pts).map (List.map h) := by
  unfold rRatRecon
  rw [List.length_map]
  split_ifs with h1
  · rfl
  · dsimp only
    have hrows : ((List.take (2 * u) (pts.map (fun p => (h p.1, h p.2)))).map
        (fun p => (O₂.norm p.1, O₂.norm p.2))).map (rRatRow O₂ u) =
        (((pts.take (2 * u)).map (fun p => (O₁.norm p.1, O₁.norm p.2))).map (rRatRow O₁ u)).map
          (fun r => (r.1.map h, h r.2)) := by
      rw [← List.map_take]
      simp only [List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, ← hh.norm]
      exact rRatRow_map hh u _ _
    rw [hrows]
    have hA : ((((pts.take (2 * u)).map (fun p => (O₁.norm p.1, O₁.norm p.2))).map
        (rRatRow O₁ u)).map (fun r => (r.1.map h, h r.2))).map Prod.fst =
        ((((pts.take (2 * u)).map (fun p => (O₁.norm p.1, O₁.norm p.2))).map
        (rRatRow O₁ u)).map Prod.fst).map (List.map h) := by
      simp only [List.map_map]; rfl
    have hb : ((((pts.take (2 * u)).map (fun p => (O₁.norm p.1, O₁.norm p.2))).map
        (rRatRow O₁ u)).map (fun r => (r.1.map h, h r.2))).map Prod.snd =
        ((((pts.take (2 * u)).map (fun p => (O₁.norm p.1, O₁.norm p.2))).map
        (rRatRow O₁ u)).map Prod.snd).map h := by
      simp only [List.map_map]; rfl
    rw [hA, hb, rGauss_map hh]
    dsimp only
    split_ifs
    · simp [List.map_take, hh.one]
    · rfl
end Map
section Rec
variable {R₁ R₂ : Type} (h : R₁ → R₂)
theorem lookN_aMap (A : List ((ℕ × ℕ) × ℕ × List (R₁ × R₁ × R₁))) (f : ℕ × ℕ) :
    lookN (A.map (aMap h)) f = (lookN A f).map (aMap h) := by
  unfold lookN; rw [List.find?_map]; rfl
theorem lookN_cMap (Cp : List ((ℕ × ℕ) × ℕ × List R₁)) (f : ℕ × ℕ) :
    lookN (Cp.map (cMap h)) f = (lookN Cp f).map (cMap h) := by
  unfold lookN; rw [List.find?_map]; rfl
theorem cntN_map (A : List ((ℕ × ℕ) × ℕ × List (R₁ × R₁ × R₁))) (Cp : List ((ℕ × ℕ) × ℕ × List R₁))
    (D : List (List ℕ)) (u v : ℕ) :
    cntN (A.map (aMap h)) (Cp.map (cMap h)) D u v = cntN A Cp D u v := by
  unfold cntN
  rw [lookN_aMap, lookN_cMap]
  cases lookN A (npair u v) with
  | some a => rfl
  | none =>
    cases lookN Cp (npair u v) with
    | some c => rfl
    | none => rfl
theorem crossN_aMap (P0 : List ℕ) (A : List ((ℕ × ℕ) × ℕ × List (R₁ × R₁ × R₁))) :
    crossN P0 (A.map (aMap h)) = (crossN P0 A).map (aMap h) := by
  unfold crossN; rw [List.filter_map]; rfl
theorem crossN_cMap (P0 : List ℕ) (Cp : List ((ℕ × ℕ) × ℕ × List R₁)) :
    crossN P0 (Cp.map (cMap h)) = (crossN P0 Cp).map (cMap h) := by
  unfold crossN; rw [List.filter_map]; rfl
end Rec
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.IMPL
theorem eltN_eq (l i : ℕ) : eltN l i = (SYN.gBeta l i).val := rfl
theorem gRootN_eq (l : ℕ) : gRootN l = (SYN.gRoot l).val := rfl
theorem eltN_comp (l : ℕ) : eltN l = Subtype.val ∘ SYN.gBeta l := rfl
theorem momOf_val (l c : ℕ) (R : List (SYN.G l × SYN.G l × SYN.G l)) :
    rMomOf (gfOps l) c (R.map (tMap Subtype.val)) = (List.ofFn (momOf c R)).map Subtype.val := by
  have := rMomOf_map (gfHom l) c R
  rw [rMomOf_field] at this
  exact this
theorem tagL_val (l : ℕ) (t : List (SYN.G l)) (e : List ℕ) :
    rTagL (gfOps l) (t.map Subtype.val) e = (tagL t e).val := by
  have := rTagL_map (gfHom l) t e
  rw [rTagL_field] at this
  exact this
theorem tripL_val (l n : ℕ) (elt : ℕ → SYN.G l) (t : List (SYN.G l)) (f : ℕ × ℕ) (e : List ℕ) :
    rTripL (gfOps l) n (Subtype.val ∘ elt) (t.map Subtype.val) f e = tMap Subtype.val (tripL (F := SYN.G l) n elt t f e) := by
  have := rTripL_map (gfHom l) n elt t f e
  rw [rTripL_field] at this
  exact this
theorem residL_val (l n : ℕ) (elt : ℕ → SYN.G l) (t : List (SYN.G l)) (c : ℕ) (f : ℕ × ℕ)
    (L : List (SYN.G l)) (dD : List (List ℕ)) :
    rResidL (gfOps l) n (Subtype.val ∘ elt) (t.map Subtype.val) c f (L.map Subtype.val) dD =
      (residL n elt t c f L dD).map Subtype.val := by
  have := rResidL_map (gfHom l) n elt t c f L dD
  rw [rResidL_field] at this
  exact this
theorem decodeLink_val (l w c : ℕ) (L : List (SYN.G l)) :
    rDecodeLink (gfOps l) (d l) (d l) (gRootN l) w c (L.map Subtype.val) =
      (decodeLink (psdG l) cfFor w c L).map (List.map (tMap Subtype.val)) := by
  have := rDecodeLink_map (gfHom l) (d l) (d l) (SYN.gRoot l) w c L
  rw [rDecodeLink_fieldG] at this
  exact this
theorem linkF_val (n c l : ℕ) (t : List (SYN.G l)) (A : List (ARec (SYN.G l)))
    (Cp : List (CRec (SYN.G l))) (D : List (List ℕ)) (u v : ℕ) :
    rLinkF (gfOps l) n c (d l) (d l) (gRootN l) (eltN l) (t.map Subtype.val)
      (A.map (aMap Subtype.val)) (Cp.map (cMap Subtype.val)) D u v =
      (linkF n c (psdG l) cfFor (SYN.gBeta l) t A Cp D u v).map (tMap Subtype.val) := by
  have := rLinkF_map (gfHom l) n c (d l) (d l) (SYN.gRoot l) (SYN.gBeta l) t A Cp D u v
  rw [rLinkF_fieldG] at this
  exact this
theorem cntN_val {R₁ : Type} {F : Type} [Field F] [DecidableEq F] (h : F → R₁) (A : List (ARec F))
    (Cp : List (CRec F)) (D : List (List ℕ)) (u v : ℕ) :
    cntN (A.map (aMap h)) (Cp.map (cMap h)) D u v = cntF A Cp D u v := by
  rw [cntN_map, cntN_field]
theorem crossN_aVal {R₁ : Type} {F : Type} [Field F] [DecidableEq F] (h : F → R₁) (P0 : List ℕ)
    (A : List (ARec F)) : crossN P0 (A.map (aMap h)) = (crossA P0 A).map (aMap h) := by
  rw [crossN_aMap, crossN_fieldA]
theorem crossN_cVal {R₁ : Type} {F : Type} [Field F] [DecidableEq F] (h : F → R₁) (P0 : List ℕ)
    (Cp : List (CRec F)) : crossN P0 (Cp.map (cMap h)) = (crossC P0 Cp).map (cMap h) := by
  rw [crossN_cMap, crossN_fieldC]
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.ALG
structure DHyp : Prop where
  prime : ∀ n r k ρ, primeOf n r k ρ = primeN n r k ρ
  tags : ∀ n r k ρ, (List.ofFn (parseAll n r k ρ).2.1).map Subtype.val = tagsN n r k ρ
  stLen : ∀ n r k p s, (stMd n r k p s).length = stLenN n r k s
  blkLen : ∀ n r k p s, (blkMd (stBox n r k s) p (M2 r k) (d (lvF n k))).length = blkLenN n r k s
  nS : ∀ n r k s, (stBox n r k s).nS = nSN n r k s
  nP : ∀ n r k s, (stBox n r k s).nP = nPN n r k s
  nSF : ∀ n r k, (finBox n r k).nS = nSF n r k
  stFrom1 : ∀ n k m (B : Box (FF n k) m) p M vb i, 0 < p →
    ((stFrom B p M (ofBF n k) vb).1 i).val = svN p B.nS vb i
  stFrom2 : ∀ n k m (B : Box (FF n k) m) p M vb i,
    ((stFrom B p M (ofBF n k) vb).2 i).val = pvN (lvF n k) B.nS B.nP M vb i
  erase1 : ∀ n k m (B : Box (FF n k) m) p, p.Prime → ∀ s st recs i,
    ((eraseSt B p s st recs).1 i).val =
      erSN p (fun i => (st.1 i).val) (fun i f => (B.cS p s i f).val) (recs.map recV) i
  erase2 : ∀ n k m (B : Box (FF n k) m) p s st recs (cP1 : ℕ → ℕ × ℕ → FF n k),
    (∀ i f (y : Fin m → FF n k), ∑ j, B.cP s i f j * y j = cP1 i f * (List.ofFn y).getD (i % m) 0) →
    ∀ i, ((eraseSt B p s st recs).2 i).val =
      erPN (gfOps (lvF n k)) m (fun i => (st.2 i).val) (fun i f => (cP1 i f).val) (recs.map recV) i
  stCS : ∀ n r k ρ p, p.Prime → ∀ (s : Fin (nSt k)) i f,
    ((stBox n r k s).cS p ((parseAll n r k ρ).2.2.1 s) i f).val = stCSN p ρ n r k s i f
  stCP : ∀ n r k ρ (s : Fin (nSt k)) i f (y : Fin (4 * cc s) → FF n k),
    ∑ j, (stBox n r k s).cP ((parseAll n r k ρ).2.2.1 s) i f j * y j =
      stCP1N (fieldOps (FF n k)) ρ n r k s i f * (List.ofFn y).getD (i % (4 * cc s)) 0
  stCP1v : ∀ n r k ρ s i f,
    (stCP1N (fieldOps (FF n k)) ρ n r k s i f).val = stCP1N (gfOps (lvF n k)) ρ n r k s i f
  finCS : ∀ n r k ρ p, p.Prime → ∀ i f,
    ((finBox n r k).cS p (parseAll n r k ρ).2.2.2 i f).val = finCSN p ρ n r k i f
  stDec : ∀ n r k ρ p, p.Prime → ∀ (s : Fin (nSt k)) (a : ℕ → ZMod p) (b : ℕ → FF n k),
    ((stBox n r k s).dec p ((parseAll n r k ρ).2.2.1 s) a b).map (List.map recV) =
      some (stDecN (gfOps (lvF n k)) p ρ n r k s (fun i => (a i).val) (fun i => (b i).val))
  finDec : ∀ n r k ρ p, p.Prime → ∀ (a : ℕ → ZMod p) (b : ℕ → FF n k),
    ((finBox n r k).dec p (parseAll n r k ρ).2.2.2 a b).map (List.map recV) =
      some (finDecN (gfOps (lvF n k)) p ρ n r k (fun i => (a i).val) (fun i => (b i).val))
  momOf : ∀ l c (R : List (SYN.G l × SYN.G l × SYN.G l)),
    rMomOf (gfOps l) c (R.map (tMap Subtype.val)) = (List.ofFn (momOf c R)).map Subtype.val
  decodeLink : ∀ l w c (L : List (SYN.G l)),
    rDecodeLink (gfOps l) (d l) (d l) (gRootN l) w c (L.map Subtype.val) =
      (decodeLink (psdG l) cfFor w c L).map (List.map (tMap Subtype.val))
section Gen
theorem erSN_congr {R : Type} (p : ℕ) (sv : ℕ → ℕ) (cS : ℕ → ℕ × ℕ → ℕ) {recs recs' : List (RecN R)}
    (h : recs.map (fun c => (c.1, c.2.1 % pm p)) = recs'.map (fun c => (c.1, c.2.1 % pm p))) :
    erSN p sv cS recs = erSN p sv cS recs' := by
  funext i
  have e : ∀ rs : List (RecN R), rs.map (fun c => (zOps p).mul (cS i c.1) (c.2.1 % pm p)) =
      (rs.map (fun c => (c.1, c.2.1 % pm p))).map (fun q => (zOps p).mul (cS i q.1) q.2) := by
    intro rs; rw [List.map_map]; rfl
  unfold erSN
  rw [e recs, e recs', h]
theorem erPN_congr {R : Type} (O : FOps R) (m : ℕ) (pv : ℕ → R) (cP1 : ℕ → ℕ × ℕ → R)
    {recs recs' : List (RecN R)}
    (h : recs.map (fun c => (c.1, c.2.2)) = recs'.map (fun c => (c.1, c.2.2))) :
    erPN O m pv cP1 recs = erPN O m pv cP1 recs' := by
  funext i
  have e : ∀ rs : List (RecN R), rs.map (fun c => O.mul (cP1 i c.1) (c.2.2.getD (i % m) O.zero)) =
      (rs.map (fun c => (c.1, c.2.2))).map (fun q => O.mul (cP1 i q.1) (q.2.getD (i % m) O.zero)) := by
    intro rs; rw [List.map_map]; rfl
  unfold erPN
  rw [e recs, e recs', h]
end Gen
section Stage
variable (H : DHyp)
include H
theorem split_eq {l c p : ℕ} (C₀ : List ((ℕ × ℕ) × ZMod p × (Fin (4 * c) → SYN.G l))) :
    stageSplitN l c (C₀.map recV) =
      ((C₀.filterMap (fun e => if 1 ≤ e.2.1.val ∧ e.2.1.val ≤ c then
          (decodeLink (psdG l) cfFor e.2.1.val c (List.ofFn e.2.2)).map (fun R => (e.1, e.2.1.val, R))
          else none)).map (aMap (fun x : SYN.G l => x.val)),
       (C₀.filterMap (fun e => if 1 ≤ e.2.1.val ∧ e.2.1.val ≤ c then none else
          some (e.1, e.2.1.val, List.ofFn e.2.2))).map (cMap (fun x : SYN.G l => x.val))) := by
  unfold stageSplitN
  rw [List.filterMap_map, List.filterMap_map, List.map_filterMap, List.map_filterMap]
  congr 1
  · apply List.filterMap_congr
    intro e _
    simp only [Function.comp_apply, recV]
    by_cases hc : 1 ≤ e.2.1.val ∧ e.2.1.val ≤ c
    · simp only [hc, and_self, ↓reduceIte]
      rw [H.decodeLink]
      cases decodeLink (psdG l) cfFor e.2.1.val c (List.ofFn e.2.2) <;> rfl
    · simp only [hc, ↓reduceIte]; rfl
  · apply List.filterMap_congr
    intro e _
    simp only [Function.comp_apply, recV]
    by_cases hc : 1 ≤ e.2.1.val ∧ e.2.1.val ≤ c
    · simp only [hc, and_self, ↓reduceIte]; rfl
    · simp only [hc, ↓reduceIte]; rfl
theorem stage_eq {n r k : ℕ} (ρ : List Bool) (vals : List ℕ) {p : ℕ} (hp : p.Prime)
    (s : Fin (nSt k)) (A : List (ARec (FF n k))) :
    ∃ NC, stageDec (psdG (lvF n k)) cfFor (cc s) (stBox n r k s) p ((parseAll n r k ρ).2.2.1 s)
        (stFrom (stBox n r k s) p (M2 r k) (ofBF n k)
          ((vals.drop (stMd n r k p s).length).take
            (blkMd (stBox n r k s) p (M2 r k) (d (lvF n k))).length)) A = some NC ∧
      stageDecN n r k p ρ vals s (A.map (aMap Subtype.val)) =
        (NC.1.map (aMap Subtype.val), NC.2.map (cMap Subtype.val)) := by
  rw [H.stLen, H.blkLen]
  set vb := (vals.drop (stLenN n r k s)).take (blkLenN n r k s) with hvb
  set seed := (parseAll n r k ρ).2.2.1 s with hseed
  set st := stFrom (stBox n r k s) p (M2 r k) (ofBF n k) vb with hst
  set recs := A.map (fun a => (a.1, ((a.2.1 : ℕ) : ZMod p), momOf (cc s) a.2.2)) with hrecs
  set st' := eraseSt (stBox n r k s) p seed st recs with hst'
  have hpm : pm p = p := pm_of_pos hp.pos
  have h1 : (fun i => (st'.1 i).val) =
      erSN p (svN p (nSN n r k s) vb) (stCSN p ρ n r k s)
        (eraseRecsN (lvF n k) (cc s) (A.map (aMap Subtype.val))) := by
    funext i
    rw [hst', H.erase1 n k _ _ p hp]
    have ha : (fun i => (st.1 i).val) = svN p (nSN n r k s) vb := by
      funext i; rw [hst, H.stFrom1 n k _ _ p _ _ i hp.pos, H.nS]
    have hc : (fun i f => ((stBox n r k s).cS p seed i f).val) = stCSN p ρ n r k s := by
      funext i f; exact H.stCS n r k ρ p hp s i f
    rw [ha, hc]
    refine congrFun (erSN_congr p _ _ ?_) i
    simp only [hrecs, eraseRecsN, List.map_map]
    erw [List.map_map]
    apply List.map_congr_left
    intro a _
    show (a.1, ((a.2.1 : ℕ) : ZMod p).val % pm p) = (a.1, a.2.1 % pm p)
    rw [ZMod.val_natCast, hpm, Nat.mod_mod]
  have h2 : (fun i => (st'.2 i).val) =
      erPN (gfOps (lvF n k)) (4 * cc s) (pvN (lvF n k) (nSN n r k s) (nPN n r k s) (M2 r k) vb)
        (stCP1N (gfOps (lvF n k)) ρ n r k s)
        (eraseRecsN (lvF n k) (cc s) (A.map (aMap Subtype.val))) := by
    funext i
    rw [hst', H.erase2 n k _ _ p seed st recs (stCP1N (fieldOps (FF n k)) ρ n r k s)
      (fun i f y => H.stCP n r k ρ s i f y) i]
    have hb : (fun i => (st.2 i).val) = pvN (lvF n k) (nSN n r k s) (nPN n r k s) (M2 r k) vb := by
      funext i; rw [hst, H.stFrom2, H.nS, H.nP]
    have hc : (fun i f => (stCP1N (fieldOps (FF n k)) ρ n r k s i f).val) =
        stCP1N (gfOps (lvF n k)) ρ n r k s := by
      funext i f; exact H.stCP1v n r k ρ s i f
    rw [hb, hc]
    refine congrFun (erPN_congr _ _ _ _ ?_) i
    simp only [hrecs, eraseRecsN, List.map_map]
    erw [List.map_map]
    apply List.map_congr_left
    intro a _
    show (a.1, (List.ofFn (momOf (cc s) a.2.2)).map (fun x : FF n k => x.val)) =
      (a.1, rMomOf (gfOps (lvF n k)) (cc s) (a.2.2.map (tMap (fun x : FF n k => x.val))))
    exact congrArg (Prod.mk a.1) (H.momOf (lvF n k) (cc s) a.2.2).symm
  have hdec := H.stDec n r k ρ p hp s st'.1 st'.2
  obtain ⟨C₀, hC₀, hmap⟩ := Option.map_eq_some_iff.1 hdec
  refine ⟨(C₀.filterMap (fun e => if 1 ≤ e.2.1.val ∧ e.2.1.val ≤ cc s then
          (decodeLink (psdG (lvF n k)) cfFor e.2.1.val (cc s) (List.ofFn e.2.2)).map
            (fun R => (e.1, e.2.1.val, R)) else none),
       C₀.filterMap (fun e => if 1 ≤ e.2.1.val ∧ e.2.1.val ≤ cc s then none else
          some (e.1, e.2.1.val, List.ofFn e.2.2))), ?_, ?_⟩
  · unfold stageDec
    simp only []
    rw [← hst', hC₀]; rfl
  · unfold stageDecN
    simp only []
    rw [← hvb, ← h1, ← h2, ← hmap, split_eq H]
    rfl
end Stage
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.ALG
theorem finDecN_b {R : Type} (O : FOps R) (p : ℕ) (ρ : List Bool) (n r k : ℕ) (aN : ℕ → ℕ)
    (bN bN' : ℕ → R) : finDecN O p ρ n r k aN bN = finDecN O p ρ n r k aN bN' := by
  unfold finDecN
  split_ifs
  · unfold apDecN; simp only [List.range_zero, List.map_nil]
  · unfold asDecN classRecsN readPRegsN; simp only [List.range_zero, List.map_nil]
section Run
variable (H : DHyp)
include H
theorem runPre_eq {n r k : ℕ} (ρ : List Bool) (vals : List ℕ) {p : ℕ} (hp : p.Prime) :
    ∀ j, j ≤ nSt k → ∃ AC, runPre (psdG (lvF n k)) cfFor (nSt k) (stBox n r k) p
        (parseAll n r k ρ).2.2.1
        (fun s => stFrom (stBox n r k s) p (M2 r k) (ofBF n k)
          ((vals.drop (stMd n r k p s).length).take
            (blkMd (stBox n r k s) p (M2 r k) (d (lvF n k))).length)) j = some AC ∧
      (List.range j).foldl (fun AC s =>
          ((AC.1 ++ (stageDecN n r k p ρ vals s AC.1).1), (stageDecN n r k p ρ vals s AC.1).2))
          (([] : List ARecN), ([] : List CRecN)) =
        (AC.1.map (aMap Subtype.val), AC.2.map (cMap Subtype.val)) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨([], []), rfl, rfl⟩
  | succ j ih =>
    intro hj
    have hjS : j < nSt k := by omega
    obtain ⟨AC, h1, h2⟩ := ih (by omega)
    obtain ⟨NC, h3, h4⟩ := stage_eq H ρ vals hp ⟨j, hjS⟩ AC.1
    have h4' : stageDecN n r k p ρ vals j (AC.1.map (aMap Subtype.val)) =
        (NC.1.map (aMap Subtype.val), NC.2.map (cMap Subtype.val)) := h4
    refine ⟨(AC.1 ++ NC.1, NC.2), ?_, ?_⟩
    · rw [runPre, dif_pos hjS, h1, Option.bind_some]
      erw [h3]
      rfl
    · rw [List.range_succ, List.foldl_append, h2, List.foldl_cons, List.foldl_nil]
      simp only []
      rw [h4']
      exact Prod.ext List.map_append.symm rfl
theorem finalP0_eq {n r k : ℕ} (ρ : List Bool) (vals : List ℕ) {p : ℕ} (hp : p.Prime)
    (A : List (ARec (FF n k))) (Cp : List (CRec (FF n k))) :
    finalP0 n (k - 1) (finBox n r k) p (parseAll n r k ρ).2.2.2
        (stFrom (finBox n r k) p (M2 r k) (ofBF n k) (vals.drop (stMd n r k p (nSt k)).length))
        A Cp =
      some (finalP0N n r k p ρ vals (A.map (aMap Subtype.val)) (Cp.map (cMap Subtype.val))) := by
  rw [H.stLen]
  set vb := vals.drop (stLenN n r k (nSt k)) with hvb
  set stF := stFrom (finBox n r k) p (M2 r k) (ofBF n k) vb with hstF
  set recs : List ((ℕ × ℕ) × ZMod p × (Fin 0 → FF n k)) :=
    A.map (fun a => (a.1, ((a.2.1 : ℕ) : ZMod p), fun _ => 0)) ++
      Cp.map (fun c => (c.1, ((c.2.1 : ℕ) : ZMod p), fun _ => 0)) with hrecs
  set st' := eraseSt (finBox n r k) p (parseAll n r k ρ).2.2.2 stF recs with hst'
  have hpm : pm p = p := pm_of_pos hp.pos
  have h1 : (fun i => (st'.1 i).val) =
      erSN p (svN p (nSF n r k) vb) (finCSN p ρ n r k)
        ((A.map (aMap Subtype.val)).map (fun a => (a.1, a.2.1, ([] : List (List Bool)))) ++
          (Cp.map (cMap Subtype.val)).map (fun c => (c.1, c.2.1, ([] : List (List Bool))))) := by
    funext i
    rw [hst', H.erase1 n k _ _ p hp]
    have ha : (fun i => (stF.1 i).val) = svN p (nSF n r k) vb := by
      funext i; rw [hstF, H.stFrom1 n k _ _ p _ _ i hp.pos, H.nSF]
    have hc : (fun i f => ((finBox n r k).cS p (parseAll n r k ρ).2.2.2 i f).val) =
        finCSN p ρ n r k := by
      funext i f; exact H.finCS n r k ρ p hp i f
    rw [ha, hc]
    refine congrFun (erSN_congr p _ _ ?_) i
    simp only [hrecs, List.map_append, List.map_map]
    congr 1
    · erw [List.map_map]
      apply List.map_congr_left
      intro a _
      show (a.1, ((a.2.1 : ℕ) : ZMod p).val % pm p) = (a.1, a.2.1 % pm p)
      rw [ZMod.val_natCast, hpm, Nat.mod_mod]
    · erw [List.map_map]
      apply List.map_congr_left
      intro a _
      show (a.1, ((a.2.1 : ℕ) : ZMod p).val % pm p) = (a.1, a.2.1 % pm p)
      rw [ZMod.val_natCast, hpm, Nat.mod_mod]
  have hdec := H.finDec n r k ρ p hp st'.1 st'.2
  obtain ⟨CF, hCF, hmap⟩ := Option.map_eq_some_iff.1 hdec
  unfold finalP0
  simp only []
  rw [← hst', hCF, Option.map_some]
  unfold finalP0N
  simp only []
  rw [← hvb, ← h1, finDecN_b (gfOps (lvF n k)) p ρ n r k _ (fun _ => gfZero (lvF n k))
    (fun i => (st'.2 i).val), ← hmap, List.map_map]
  erw [List.filter_map, List.map_map]
  rfl
omit H in
theorem crossN_aMapG {n k : ℕ} (P0 : List ℕ) (A : List (ARec (FF n k))) :
    crossN P0 (A.map (aMap Subtype.val)) = (crossA P0 A).map (aMap Subtype.val) := by
  unfold crossN crossA; erw [List.filter_map]; rfl
omit H in
theorem crossN_cMapG {n k : ℕ} (P0 : List ℕ) (Cp : List (CRec (FF n k))) :
    crossN P0 (Cp.map (cMap Subtype.val)) = (crossC P0 Cp).map (cMap Subtype.val) := by
  unfold crossN crossC; erw [List.filter_map]; rfl
theorem dec_eq (n r k : ℕ) (ρ : List Bool) (vals : List ℕ) :
    ∃ (A : List (ARec (FF n k))) (Cp : List (CRec (FF n k))) (P0 : List ℕ),
      (CORE.cacheComp n r k).dec ρ vals = some (mkIface n (Mpow k - 1) (psdG (lvF n k)) cfFor
          (eltF n k) (List.ofFn (parseAll n r k ρ).2.1) P0 (crossA P0 A) (crossC P0 Cp)) ∧
      cdecN (n, r, k, ρ, vals) = some (lvF n k, Mpow k - 1, P0, (crossA P0 A).map (aMap Subtype.val),
          (crossC P0 Cp).map (cMap Subtype.val), (List.ofFn (parseAll n r k ρ).2.1).map Subtype.val) := by
  have hp : (primeOf n r k ρ).Prime := by rw [primeOf_eq]; exact pickPrime_prime _ _ _ _
  obtain ⟨⟨A, Cp⟩, h1, h2⟩ := runPre_eq H (n := n) (r := r) ρ vals hp (nSt k) le_rfl
  refine ⟨A, Cp, finalP0N n r k (primeOf n r k ρ) ρ vals (A.map (aMap Subtype.val))
    (Cp.map (cMap Subtype.val)), ?_, ?_⟩
  · show decAll n r k (primeOf n r k ρ) (parseAll n r k ρ) vals = _
    unfold decAll cacheDec
    rw [h1]
    simp only []
    rw [finalP0_eq H ρ vals hp]
  · unfold cdecN
    simp only []
    rw [← H.prime]
    unfold runPreN
    rw [h2]
    simp only []
    rw [crossN_aMapG, crossN_cMapG, H.tags]
end Run
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.RR
open HypRecov.IMPL HypRecov.LA
section Field
variable {K : Type} [Field K] [DecidableEq K]
theorem rPowL_aux (a : K) (n m : ℕ) :
    (List.replicate n true).foldl (rPowStepL (fieldOps K) a) (a ^ m, powList a m) =
      (a ^ (m + n), powList a (m + n)) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have : rPowStepL (fieldOps K) a (a ^ m, powList a m) true = (a ^ (m + 1), powList a (m + 1)) := by
      simp only [rPowStepL, powList, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, pow_succ]
      rfl
    rw [this, ih, show m + 1 + n = m + (n + 1) by omega]
theorem rPowL_field (a : K) (u : ℕ) : rPowL (fieldOps K) a u = (a ^ u, powList a u) := by
  have := rPowL_aux a u 0
  simp only [zero_add, pow_zero] at this
  exact this
theorem rRatRow_field (u : ℕ) (pt : K × K) : rRatRow (fieldOps K) u pt = ratRow u pt := by
  unfold rRatRow
  rw [rPowL_field]
  rfl
theorem rrRows_field (u : ℕ) (pts : List (K × K)) :
    rrRows (fieldOps K) u pts = (pts.take (2 * u)).map (ratRow u) := by
  unfold rrRows
  exact List.map_congr_left fun pt _ => rRatRow_field u pt
theorem rrF_field (u : ℕ) (pts : List (K × K)) : rrF (fieldOps K) u pts = ratRecon u pts := by
  unfold rrF ratRecon
  by_cases h : pts.length < 2 * u
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    dsimp only
    rw [rrRows_field, rGauss_field]
    by_cases hg : (rGauss (fieldOps K) (((pts.take (2 * u)).map (ratRow u)).map Prod.fst)
        (((pts.take (2 * u)).map (ratRow u)).map Prod.snd)).1
    · rw [if_pos hg, if_pos hg]; rfl
    · rw [if_neg hg, if_neg hg]; rfl
end Field
section Map
variable {R₁ R₂ : Type} {O₁ : FOps R₁} {O₂ : FOps R₂} {h : R₁ → R₂} (hh : O₁.Hom O₂ h)
include hh
theorem rPowL_map (a : R₁) (u : ℕ) :
    rPowL O₂ (h a) u = (h (rPowL O₁ a u).1, (rPowL O₁ a u).2.map h) := by
  unfold rPowL
  rw [← hh.one]
  have := foldl_map_hom' (fun s : R₁ × List R₁ => (h s.1, s.2.map h)) (fun b : Bool => b)
    (rPowStepL O₁ a) (rPowStepL O₂ (h a))
    (fun s b => by simp [rPowStepL, hh.mul]) (List.replicate u true) (O₁.one, [])
  rw [List.map_id'] at this
  exact this
theorem rRatRow_map (u : ℕ) (pt : R₁ × R₁) :
    rRatRow O₂ u (h pt.1, h pt.2) = hRow h (rRatRow O₁ u pt) := by
  simp only [rRatRow, hRow, ← hh.norm, rPowL_map hh, ← hh.neg, rScale_map hh, List.map_append,
    ← hh.mul]
theorem rrRows_map (u : ℕ) (pts : List (R₁ × R₁)) :
    rrRows O₂ u (pts.map fun q => (h q.1, h q.2)) = (rrRows O₁ u pts).map (hRow h) := by
  unfold rrRows
  rw [← List.map_take, List.map_map, List.map_map]
  exact List.map_congr_left fun pt _ => rRatRow_map hh u pt
theorem rrF_map (u : ℕ) (pts : List (R₁ × R₁)) :
    rrF O₂ u (pts.map fun q => (h q.1, h q.2)) = (rrF O₁ u pts).map (List.map h) := by
  have hf : ((rrRows O₁ u pts).map (hRow h)).map Prod.fst =
      ((rrRows O₁ u pts).map Prod.fst).map (List.map h) := by
    simp [List.map_map, Function.comp_def, hRow]
  have hs : ((rrRows O₁ u pts).map (hRow h)).map Prod.snd =
      ((rrRows O₁ u pts).map Prod.snd).map h := by
    simp [List.map_map, Function.comp_def, hRow]
  unfold rrF
  rw [List.length_map, rrRows_map hh, hf, hs, rGauss_map hh]
  by_cases h1 : pts.length < 2 * u
  · rw [if_pos h1, if_pos h1]; rfl
  · rw [if_neg h1, if_neg h1]
    by_cases hg : (rGauss O₁ ((rrRows O₁ u pts).map Prod.fst) ((rrRows O₁ u pts).map Prod.snd)).1
    · rw [if_pos hg, if_pos hg]
      simp [List.map_take, hh.one]
    · rw [if_neg hg, if_neg hg]; rfl
end Map
theorem rrRaw_sem {F : Type} [Field F] [DecidableEq F] (U : UFam) (p : U.Par) (v : F → U.R)
    (hh : (fieldOps F).Hom (U.ops p) v) (u : ℕ) (pts : List (F × F)) :
    rrRaw U p u (pts.map (fun q => (v q.1, v q.2))) = (ratRecon u pts).map (List.map v) := by
  unfold rrRaw
  rw [rrF_map hh, rrF_field]
theorem rrRaw_sem_gf (l u : ℕ) (pts : List (GFB l × GFB l)) :
    rrRaw gfFam l u (pts.map (fun q => (q.1.1, q.2.1))) =
      (ratRecon u pts).map (List.map Subtype.val) :=
  rrRaw_sem (F := GFB l) gfFam l Subtype.val (gfHom l) u pts
theorem rrRaw_sem_z (p : ℕ) [Fact p.Prime] (u : ℕ) (pts : List (ZMod p × ZMod p)) :
    rrRaw zFam p u (pts.map (fun q => (q.1.val, q.2.val))) =
      (ratRecon u pts).map (List.map ZMod.val) :=
  rrRaw_sem zFam p ZMod.val (zHom p) u pts
end HypRecov.IMPL.RR

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.ALG
theorem crd_eq (n c : ℕ) (k : ℕ) (P0 : List ℕ) (t : List (FF n k))
    (A : List (ARec (FF n k))) (Cp : List (CRec (FF n k))) :
    crdN n (lvF n k, c, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val), t.map Subtype.val) =
      (IMPL.ALG.CRd.ofIface (mkIface n c (psdG (lvF n k)) cfFor (eltF n k) t P0 A Cp)).map Subtype.val := by
  have hc : cntR (lvF n k, c, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val),
      t.map Subtype.val) = fun D u v => cntF A Cp D u v := by
    funext D u v
    unfold cntR
    exact cntN_val (F := FF n k) Subtype.val A Cp D u v
  have hl : linkR n (lvF n k, c, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val),
      t.map Subtype.val) = fun D u v =>
        (linkF n c (psdG (lvF n k)) cfFor (SYN.gBeta (lvF n k)) t A Cp D u v).map
          (tMap Subtype.val) := by
    funext D u v
    unfold linkR
    dsimp only
    exact linkF_val n c (lvF n k) t A Cp D u v
  unfold crdN
  rw [hc, hl]
  unfold IMPL.ALG.CRd.ofIface IMPL.ALG.CRd.map mkIface P0R
  dsimp only
  have he : eltN (lvF n k) = fun w => (eltF n k w).val := funext fun w => eltN_eq _ w
  rw [he]
  rfl
theorem cs_eq (n r k c : ℕ) (P0 : List ℕ) (t : List (FF n k))
    (A : List (ARec (FF n k))) (Cp : List (CRec (FF n k))) :
    ALG.complStep n r k (mkIface n c (psdG (lvF n k)) cfFor (eltF n k) t P0 A Cp) =
      csN ((lvF n k, c, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val),
        t.map Subtype.val), n, r, k) := by
  funext P D
  unfold csN
  simp only []
  rw [crd_eq]
  exact ((IMPL.ALG.rComplStep_hom (gfHom (lvF n k)) _ LA.ratRecon (RR.rrRaw gfFam (lvF n k))
    (fun u pts => RR.rrRaw_sem_gf (lvF n k) u pts) n r k P D).trans
    (IMPL.ALG.rComplStep_field _ n r k P D)).symm
theorem sem_main (H : DHyp) (n r k : ℕ) (ρ : List Bool) (v : List ℕ) (I : Iface (CORE.cacheComp n r k).F)
    (cd : CDT) (hI : (CORE.cacheComp n r k).dec ρ v = some I) (hcd : cdecN (n, r, k, ρ, v) = some cd) :
    I.cnt = cntR cd ∧ I.P0 = P0R cd ∧ ALG.complStep n r k I = csN (cd, n, r, k) := by
  obtain ⟨A, Cp, P0, h1, h2⟩ := dec_eq H n r k ρ v
  rw [h1] at hI
  rw [h2] at hcd
  injection hI with hI
  injection hcd with hcd
  subst hI hcd
  refine ⟨?_, rfl, cs_eq n r k _ P0 _ _ _⟩
  funext D u v
  exact (cntN_val (F := FF n k) Subtype.val _ _ D u v).symm
theorem sem_isSome (H : DHyp) (n r k : ℕ) (ρ : List Bool) (v : List ℕ) :
    ((CORE.cacheComp n r k).dec ρ v).isSome = (cdecN (n, r, k, ρ, v)).isSome := by
  obtain ⟨A, Cp, P0, h1, h2⟩ := dec_eq H n r k ρ v
  rw [h1, h2]; rfl
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.ALG
theorem dHyp : DHyp where
  prime := primeOf_eq_primeN
  tags := tags_eq
  stLen := stLenN_eq
  blkLen := blkLen_eq
  nS := nSN_eq
  nP := nPN_eq
  nSF := nSF_eq
  stFrom1 n k m B p M vb i hp := stFrom_fst_val B hp M (ofBF n k) vb i
  stFrom2 n k m B p M vb i := stFrom_snd_val B p M vb i
  erase1 n k m B p hp s st recs i := by
    haveI : Fact p.Prime := ⟨hp⟩
    exact eraseSt_fst_val B s st recs i
  erase2 n k m B p s st recs cP1 hcP i := eraseSt_snd_val B s st recs cP1 hcP i
  stCS n r k ρ p hp s i f := by
    haveI : Fact p.Prime := ⟨hp⟩
    exact stCS_eq ρ s i f
  stCP n r k ρ s i f y := stCP_eq ρ s i f y
  stCP1v n r k ρ s i f := stCP1N_val (lvF n k) ρ n r k s i f
  finCS n r k ρ p hp i f := by
    haveI : Fact p.Prime := ⟨hp⟩
    exact finCS_eq ρ i f
  stDec n r k ρ p hp s a b := by
    haveI : Fact p.Prime := ⟨hp⟩
    exact stDec_eq ρ s a b
  finDec n r k ρ p hp a b := by
    haveI : Fact p.Prime := ⟨hp⟩
    exact finDec_eq ρ a b (fun i => (b i).val)
  momOf := momOf_val
  decodeLink := decodeLink_val
theorem cache_sem (n r k : ℕ) (ρ : List Bool) (v : List ℕ) (I : Iface (CORE.cacheComp n r k).F)
    (cd : CDT) (hI : (CORE.cacheComp n r k).dec ρ v = some I) (hcd : cdecN (n, r, k, ρ, v) = some cd) :
    I.cnt = cntR cd ∧ I.P0 = P0R cd ∧ ALG.complStep n r k I = csN (cd, n, r, k) :=
  sem_main dHyp n r k ρ v I cd hI hcd
theorem cache_sem_isSome (n r k : ℕ) (ρ : List Bool) (v : List ℕ) :
    ((CORE.cacheComp n r k).dec ρ v).isSome = (cdecN (n, r, k, ρ, v)).isSome :=
  sem_isSome dHyp n r k ρ v
end HypRecov.IMPL.CACHE

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.CACHE
open HypRecov HypRecov.CACHE HypRecov.GF HypRecov.PR HypRecov.AGM HypRecov.IMPL HypRecov.ALG
def VCD (cd : CDT) : Bool :=
  cd.2.2.2.2.2.all (fun a => decide (a.length = d cd.1)) &&
    cd.2.2.2.2.1.all (fun cr => cr.2.2.all (fun a => decide (a.length = d cd.1))) &&
    cd.2.2.2.1.all (fun a => a.2.2.all (fun x =>
      decide (x.1.length = d cd.1) && decide (x.2.1.length = d cd.1) &&
        decide (x.2.2.length = d cd.1)))
def fixV (n k : ℕ) (cd : CDT) : CDT :=
  if (decide (cd.1 = lvF n k) && decide (cd.2.1 = Mpow k - 1) && VCD (lvF n k, cd.2)) then cd
  else (lvF n k, Mpow k - 1, [], [], [], [])
def csV (y : CDT × ℕ × ℕ × ℕ) (P : List ℕ) (D : List (List ℕ)) : Option (List ℕ) :=
  if y.2.2.1 ≤ y.2.1 then
    IMPL.ALG.rComplStep (gfOps (lvF y.2.1 y.2.2.2)) (RR.rrRaw gfFam (lvF y.2.1 y.2.2.2))
      (crdN y.2.1 (fixV y.2.1 y.2.2.2 y.1)) y.2.1 y.2.2.1 y.2.2.2 P D
  else none
section Le
variable {R : Type} (O : FOps R) (rr : ℕ → List (R × R) → Option (List R)) (C : IMPL.ALG.CRd R)
theorem rDecodeTag_le {n r k : ℕ} {P : List ℕ} {D : List (List ℕ)} {τ : R} {e : List ℕ}
    (h : IMPL.ALG.rDecodeTag O rr C n r k P D τ = some e) : r ≤ n := by
  have hl := (IMPL.ALG.rDecodeTag_out O rr C h).1
  have hs : e.Sublist (List.range n) := by
    unfold IMPL.ALG.rDecodeTag at h
    split_ifs at h
    unfold IMPL.ALG.rRecT IMPL.ALG.rRecon at h
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      exact (List.filter_sublist).trans (by unfold IMPL.ALG.rEnv; exact List.filter_sublist)
  have := hs.length_le
  rw [List.length_range] at this
  omega
theorem rComplStep_le {n r k : ℕ} {P : List ℕ} {D : List (List ℕ)} {e : List ℕ}
    (h : IMPL.ALG.rComplStep O rr C n r k P D = some e) : r ≤ n := by
  obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨v, -, hv⟩ := List.exists_of_findSome?_eq_some hu
  split_ifs at hv
  obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hv
  exact rDecodeTag_le O rr C hx
end Le
theorem fixV_dec (n k : ℕ) (P0 : List ℕ) (t : List (FF n k))
    (A : List (ARec (FF n k))) (Cp : List (CRec (FF n k))) :
    fixV n k (lvF n k, Mpow k - 1, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val),
      t.map Subtype.val) =
    (lvF n k, Mpow k - 1, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val),
      t.map Subtype.val) := by
  have hv : VCD (lvF n k, Mpow k - 1, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val),
      t.map Subtype.val) = true := by
    unfold VCD
    dsimp only
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.2
    · intro c hc x hx
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.2
    · intro a ha x hx
      obtain ⟨a', -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨⟨y.1.2, y.2.1.2⟩, y.2.2.2⟩
  unfold fixV
  rw [if_pos]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hv, and_true]
theorem csV_dec (n r k : ℕ) (P0 : List ℕ) (t : List (FF n k))
    (A : List (ARec (FF n k))) (Cp : List (CRec (FF n k))) :
    csV ((lvF n k, Mpow k - 1, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val),
      t.map Subtype.val), n, r, k) =
    csN ((lvF n k, Mpow k - 1, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val),
      t.map Subtype.val), n, r, k) := by
  funext P D
  unfold csV csN
  dsimp only
  rw [fixV_dec]
  split_ifs with h
  · rfl
  · symm
    cases he : IMPL.ALG.rComplStep (gfOps (lvF n k)) (RR.rrRaw gfFam (lvF n k))
      (crdN n (lvF n k, Mpow k - 1, P0, A.map (aMap Subtype.val), Cp.map (cMap Subtype.val),
        t.map Subtype.val)) n r k P D with
    | none => rfl
    | some e => exact absurd (rComplStep_le _ _ _ he) h
theorem cache_semV (n r k : ℕ) (ρ : List Bool) (v : List ℕ) (I : Iface (CORE.cacheComp n r k).F)
    (cd : CDT) (hI : (CORE.cacheComp n r k).dec ρ v = some I) (hcd : cdecN (n, r, k, ρ, v) = some cd) :
    I.cnt = cntR cd ∧ I.P0 = P0R cd ∧ ALG.complStep n r k I = csV (cd, n, r, k) := by
  obtain ⟨h1, h2, h3⟩ := cache_sem n r k ρ v I cd hI hcd
  refine ⟨h1, h2, h3.trans ?_⟩
  obtain ⟨A, Cp, P0, -, h5⟩ := dec_eq dHyp n r k ρ v
  rw [h5] at hcd
  injection hcd with hcd
  subst hcd
  exact (csV_dec n r k P0 _ _ _).symm
end HypRecov.IMPL.CACHE

end


