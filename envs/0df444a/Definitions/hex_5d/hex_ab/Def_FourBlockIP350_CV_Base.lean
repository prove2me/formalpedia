-- Prove2me | Definitions.hex_5d.hex_ab.Def_FourBlockIP350_CV_Base
-- name    : FourBlockIP350_CV_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:06:05.857151+00:00
-- url     : https://prove2.me/theorems/5dabd7cc-018f-42c4-89eb-5ff205bfd9f5
-- title:
--   Convic minimization (VGZC20): algorithm and specifications
-- statement:
--   Data layer for the convex (discretely convic) minimization algorithm of Veselov–Gribanov–Zolotykh–Chirkov (VGZC20), as used for the 4-block integer program solver.
--
--   1. The rational/integer list implementation of the algorithm: sections $(X_0, M, c, B, B^{-1})$ of the integer lattice, where a section point $y\in\mathbb Z^m$ corresponds to $x = X_0 + My$ and the current ellipsoid is $E = c + B\cdot \mathrm{Ball}_m$; the LLL-based thin/fat step, the shallow-cut ellipsoid update, the child sections of a thin step, and the depth-first run with an incumbent.
--   2. The specifications used in the correctness proof: well-formedness $\mathrm{WF}$ of sections, the invariant $\mathrm{Inv}$ (either the incumbent is optimal or a minimizer lies in a pending section), the size invariant $\mathrm{Good}$, the specifications of an LLL oracle and of an integer determinant oracle, and the rank functions bounding the number of steps.
--
--   The specifications $\mathrm{convNeed}$ and $\mathrm{CMSpec}$ are imported from `FourBlockIP350_CV_Spec`.
-- source:
--   Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598 (Theorem 2.9, Lemmas 1-5); used in the 4-block IP FPT algorithm

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_e8.hex_b6.Def_FourBlockIP350_Main_OracleMachine
import Definitions.hex_3f.hex_fc.Def_LARLLL_CurrentData
import Definitions.hex_4e.hex_0c.Def_FourBlockIP350_CV_Spec
section
namespace FourBlockIP350.CV
abbrev QV := List ℚ
abbrev QM := List (List ℚ)
abbrev ZV := List ℤ
abbrev ZM := List (List ℤ)
abbrev Sec := ZV × (ZM × (QV × (QM × (QM × (ℕ × ℕ)))))
abbrev Inc := ZV × ℤ
abbrev St := List Sec × Inc
def Sec.X0 (S : Sec) : ZV := S.1
def Sec.Mc (S : Sec) : ZM := S.2.1
def Sec.c (S : Sec) : QV := S.2.2.1
def Sec.B (S : Sec) : QM := S.2.2.2.1
def Sec.Bi (S : Sec) : QM := S.2.2.2.2.1
def Sec.r0 (S : Sec) : ℕ := S.2.2.2.2.2.1
def Sec.kc (S : Sec) : ℕ := S.2.2.2.2.2.2
def Sec.m (S : Sec) : ℕ := S.c.length
def dotZ (a b : ZV) : ℤ := (List.zipWith (· * ·) a b).sum
def dotQ (a b : QV) : ℚ := (List.zipWith (· * ·) a b).sum
def vaddZ (a b : ZV) : ZV := List.zipWith (· + ·) a b
def vaddQ (a b : QV) : QV := List.zipWith (· + ·) a b
def vsubQ (a b : QV) : QV := List.zipWith (· - ·) a b
def smulZ (t : ℤ) (a : ZV) : ZV := a.map (t * ·)
def smulQ (t : ℚ) (a : QV) : QV := a.map (t * ·)
def castV (a : ZV) : QV := a.map (fun x => (x : ℚ))
def mvQ (A : QM) (v : QV) : QV := A.map (fun r => dotQ r v)
def mvZ (A : ZM) (v : ZV) : ZV := A.map (fun r => dotZ r v)
def colQ (A : QM) (j : ℕ) : QV := A.map (fun r => r.getD j 0)
def colZ (A : ZM) (j : ℕ) : ZV := A.map (fun r => r.getD j 0)
def trQ (m : ℕ) (A : QM) : QM := (List.range m).map (colQ A)
def trZ (m : ℕ) (A : ZM) : ZM := (List.range m).map (colZ A)
def mmQ (m : ℕ) (A C : QM) : QM := A.map (fun r => (List.range m).map (fun j => dotQ r (colQ C j)))
def addM (A C : QM) : QM := List.zipWith vaddQ A C
def smulM (t : ℚ) (A : QM) : QM := A.map (smulQ t)
def idQ (m : ℕ) (a : ℚ) : QM :=
  (List.range m).map (fun i => (List.range m).map (fun j => if i = j then a else 0))
def idZ (m : ℕ) : ZM :=
  (List.range m).map (fun i => (List.range m).map (fun j => if i = j then (1 : ℤ) else 0))
def castM (A : ZM) : QM := A.map castV
def zerosZ (n : ℕ) : ZV := List.replicate n 0
def zerosQ (n : ℕ) : QV := List.replicate n 0
def combZ (n : ℕ) (Mc : ZM) (y : ZV) : ZV :=
  (List.range n).map (fun i => dotZ (Mc.map (fun col => col.getD i 0)) y)
def eraseAt {α : Type} (l : List α) (i : ℕ) : List α := l.take i ++ l.drop (i + 1)
def minorZ (A : ZM) (i j : ℕ) : ZM := (eraseAt A i).map (fun r => eraseAt r j)
def adjZ (detL : ZM → ℤ) (m : ℕ) (A : ZM) : ZM :=
  (List.range m).map (fun i => (List.range m).map (fun j =>
    (if (i + j) % 2 = 0 then 1 else -1) * detL (minorZ A j i)))
def sqNormQ (a : QV) : ℚ := dotQ a a
def sqNormZ (a : ZV) : ℤ := dotZ a a
def sumAbsQ (a : QV) : ℚ := (a.map (fun x => |x|)).sum
def rnd (x : ℚ) : ℤ := ⌊x + 1 / 2⌋
def szQ (x : ℚ) : ℤ := (x.num.natAbs.size : ℤ) - (x.den.size : ℤ)
def pow2Q (e : ℤ) : ℚ := if 0 ≤ e then (2 : ℚ) ^ e.toNat else 1 / (2 : ℚ) ^ (-e).toNat
def Rsq (m : ℕ) : ℚ := 1 / (128 * (m : ℚ)) ^ 2
def sigSq (m : ℕ) : ℚ := 1 / ((2 : ℚ) ^ 22 * (m : ℚ) ^ 4) ^ 2
def dlt (m : ℕ) : ℚ := 1 / (16 * (m : ℚ))
def apar (m : ℕ) : ℚ := 1 - 1 / (16 * (m : ℚ))
def aperp (m : ℕ) : ℚ := 1 + 1 / (64 * (m : ℚ) ^ 2)
def grid (m : ℕ) : ℚ := 256 * (m : ℚ) ^ 2
def gam (m : ℕ) : ℚ := apar m * aperp m ^ (m - 1)
def Ym (m : ℕ) : ℕ := m.factorial * 2 ^ (m * m) * 2 ^ 17 * m ^ 3 + 1
def cutUpd (S : Sec) (q : QV) : Sec :=
  let m := S.m
  let h : ℤ := (szQ (sqNormQ q) - 1) / 2
  let ν := pow2Q (-h)
  let G := grid m
  let pt : QV := q.map (fun x => (rnd (G * ν * x) : ℚ) / G)
  let np2 := sqNormQ pt
  let s : ℚ := if np2 ≤ 1 then 1 else if np2 ≤ 4 then 2 else 3
  let Pr : QM := pt.map (fun a => pt.map (fun b => a * b / np2))
  let Mt := addM (idQ m (aperp m)) (smulM (apar m - aperp m) Pr)
  let Mti := addM (idQ m (1 / aperp m)) (smulM (1 / apar m - 1 / aperp m) Pr)
  (S.X0, (S.Mc, (vsubQ S.c (smulQ (2 * dlt m / s) (mvQ S.B pt)),
    (mmQ m S.B Mt, (mmQ m Mti S.Bi, (S.r0, S.kc + 1))))))
def denProd (A : QM) : ℕ := (A.flatten.map Rat.den).prod
def latInt (A : QM) : ZM := A.map (fun r => r.map (fun x => (x * (denProd A : ℚ)).num))
def basisH (lll : ZM → ZM) (S : Sec) : ZM :=
  let Lr := lll (latInt S.Bi)
  (mmQ S.m S.B (castM Lr)).map (fun r => r.map (fun x => (x / (denProd S.Bi : ℚ)).num))
def tauSq (S : Sec) (H : ZM) : QV :=
  (List.range S.m).map (fun j => sqNormQ (mvQ S.Bi (castV (colZ H j))))
def hiOf (detL : ZM → ℤ) (m : ℕ) (H : ZM) : ZM :=
  (adjZ detL m H).map (fun r => r.map (detL H * ·))
def isThin (S : Sec) (H : ZM) : Bool := (tauSq S H).any (fun x => decide (sigSq S.m < x))
def argmaxQ (l : QV) : ℕ :=
  (l.zip (List.range l.length)).foldl
    (fun (acc : ℚ × ℕ) p => if acc.1 < p.1 then p else acc) ((l.headD 0), 0) |>.2
def child (n : ℕ) (S : Sec) (H Hi : ZM) (i0 : ℕ) (α : ℤ) : Sec :=
  let m := S.m
  let X0' := vaddZ S.X0 (combZ n S.Mc (smulZ α (colZ H i0)))
  let Mc' := eraseAt ((List.range m).map (fun j => combZ n S.Mc (colZ H j))) i0
  let w0 := mvQ (castM Hi) S.c
  let c' : QV := (eraseAt w0 i0).map (fun x => ((rnd x : ℤ) : ℚ))
  let rN : ℕ := (⌈sumAbsQ (eraseAt (mmQ m (castM Hi) S.B) i0).flatten⌉).toNat + m + 1
  (X0', (Mc', (c', (idQ (m - 1) (rN : ℚ), (idQ (m - 1) (1 / (rN : ℚ)), (rN, 0))))))
def brW (S : Sec) (Hi : ZM) (i0 : ℕ) : ℤ :=
  ⌊sqNormQ (mvQ (trQ S.m S.B) (castV (Hi.getD i0 [])))⌋ + 2
def children (n P : ℕ) (S : Sec) (H Hi : ZM) (i0 : ℕ) : List Sec :=
  let dv := Hi.getD i0 []
  let W : ℤ := brW S Hi i0
  let a0 : ℤ := ⌊dotQ (castV dv) S.c⌋
  (List.range (min (2 * W + 2).toNat P)).map (fun k => child n S H Hi i0 (a0 - W + (k : ℤ)))
def scaleExp (m : ℕ) (t2 : ℚ) : ℕ := (max 0 ((szQ (sigSq m / t2) - 1) / 2)).toNat
def dsOf (S : Sec) (H : ZM) : List ℤ := (tauSq S H).map (fun x => (2 : ℤ) ^ scaleExp S.m x)
def enumBox (lo : ZV) (K P : ℕ) : List ZV :=
  lo.foldl (fun acc l => (acc.flatMap (fun v => (List.range (min K P)).map (fun k => v ++ [l + (k : ℤ)]))).take P)
    [[]]
def genL (S : Sec) (H : ZM) : ZM :=
  (List.range S.m).map (fun j => smulZ ((dsOf S H).getD j 1) (colZ H j))
def latPt (S : Sec) (H : ZM) (s : ZV) : ZV :=
  (List.range S.m).map (fun i => dotZ ((genL S H).map (fun col => col.getD i 0)) s)
def enumPts (P : ℕ) (S : Sec) (H Hi : ZM) : List ZV :=
  let m := S.m
  let ds := dsOf S H
  let y0 : ZV := S.c.map rnd
  let w := mvQ (castM Hi) (vsubQ S.c (castV y0))
  let t : QV := List.zipWith (fun a (dd : ℤ) => a / (dd : ℚ)) w ds
  let lo : ZV := t.map (fun x => ⌊x⌋ - (Ym m : ℤ))
  ((enumBox lo (2 * Ym m + 1) P).map (fun s => vaddZ y0 (latPt S H s))).filter
    (fun y => decide (sqNormQ (mvQ S.Bi (vsubQ (castV y) S.c)) ≤ Rsq m))
def toOrig (n : ℕ) (S : Sec) (y : ZV) : ZV := vaddZ S.X0 (combZ n S.Mc y)
def inDom (ρ : ℕ) (x : ZV) : Bool := decide (sqNormZ x ≤ (ρ : ℤ) ^ 2)
def better (a b : Inc) : Inc := if b.2 < a.2 then b else a
def argmaxZ (l : List ℤ) : ℕ :=
  (l.zip (List.range l.length)).foldl
    (fun (acc : ℤ × ℕ) p => if acc.1 < p.1 then p else acc) ((l.headD 0), 0) |>.2
variable {β : Type}
def step (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ) (J : β × List ℤ → ℤ)
    (e : β × List Unit) (st : St) : St :=
  let n := d e.1
  let rho := ρ e.1
  let P := e.2.length
  let S := st.1.headD default
  let rest := st.1.tail
  if st.1.isEmpty then st
  else
    if S.m = 0 then
      let x := S.X0
      (rest, if inDom rho x then better st.2 (x, J (e.1, x)) else st.2)
    else
      let H := basisH lll S
      let Hi : ZM := hiOf detL S.m H
      if isThin S H then
        (children n P S H Hi (argmaxQ (tauSq S H)) ++ rest, st.2)
      else
        let pts := enumPts P S H Hi
        let iBad := pts.findIdx (fun y => !inDom rho (toOrig n S y))
        if iBad < pts.length then
          let v := toOrig n S (pts.getD iBad [])
          let g : ZV := S.Mc.map (fun col => dotZ col v)
          if g.all (· = 0) then (rest, st.2)
          else (cutUpd S (mvQ (trQ S.m S.B) (castV g)) :: rest, st.2)
        else if pts.isEmpty then (rest, st.2)
        else
          let xs := pts.map (toOrig n S)
          let vals := xs.map (fun x => J (e.1, x))
          let inc := (xs.zip vals).foldl better st.2
          let ys := pts.getD (argmaxZ vals) []
          let q := mvQ S.Bi (vsubQ (castV ys) S.c)
          if q.all (· = 0) then (rest, inc)
          else (cutUpd S q :: rest, inc)
def okZ (b : ℕ) (x : ℤ) : Bool := decide (x.natAbs.size ≤ b)
def okQ (b : ℕ) (x : ℚ) : Bool := okZ b x.num && decide (x.den.size ≤ b)
def okZV (b : ℕ) (v : ZV) : Bool := decide (v.length ≤ b) && v.all (okZ b)
def okQV (b : ℕ) (v : QV) : Bool := decide (v.length ≤ b) && v.all (okQ b)
def okZM (b : ℕ) (A : ZM) : Bool := decide (A.length ≤ b) && A.all (okZV b)
def okQM (b : ℕ) (A : QM) : Bool := decide (A.length ≤ b) && A.all (okQV b)
def okSec (b : ℕ) (S : Sec) : Bool :=
  okZV b S.X0 && okZM b S.Mc && okQV b S.c && okQM b S.B && okQM b S.Bi &&
    okZ b S.r0 && okZ b S.kc
def okSt (b : ℕ) (L : List Sec) : Bool := decide (L.length ≤ b) && L.all (okSec b)
def uL (d ρ : β → ℕ) (ctx : β) : List Unit :=
  () :: ((ρ ctx).bits.map (fun _ => ()) ++ (List.range (d ctx)).map (fun _ => ()))
def bud (d ρ : β → ℕ) (e : β × List Unit) : ℕ :=
  e.2.length ^ 2 * (uL d ρ e.1).length ^ 2
def fuel (d ρ : β → ℕ) (e : β × List Unit) : List Unit :=
  e.2.flatMap (fun _ => e.2.flatMap (fun _ =>
    (uL d ρ e.1).flatMap (fun _ => uL d ρ e.1)))
def clampStep (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ) (J : β × List ℤ → ℤ)
    (e : β × List Unit) (st : St) : St :=
  let st' := step lll detL d ρ J e st
  if okSt (bud d ρ e) st'.1 then st' else st
def root (n ρ : ℕ) : Sec :=
  (zerosZ n, (idZ n, (zerosQ n, (idQ n ((ρ : ℚ) + 1), (idQ n (1 / ((ρ : ℚ) + 1)), (ρ + 1, 0))))))
def init (d ρ : β → ℕ) (J : β × List ℤ → ℤ) (ctx : β) : St :=
  ([root (d ctx) (ρ ctx)], (zerosZ (d ctx), J (ctx, zerosZ (d ctx))))
def run (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ) (J : β × List ℤ → ℤ)
    (e : β × List Unit) : St :=
  (fuel d ρ e).foldl (fun st _ => clampStep lll detL d ρ J e st) (init d ρ J e.1)
def cvMin (lll : ZM → ZM) (detL : ZM → ℤ) (d ρ : β → ℕ) (J : β × List ℤ → ℤ)
    (e : β × List Unit) : List ℤ :=
  (run lll detL d ρ J e).2.1
end FourBlockIP350.CV
end
section
namespace FourBlockIP350.CV
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
def LLLSpec (lll : ZM → ZM) : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ), A.det ≠ 0 →
    lll (InfoLossLAR.WorstCase.RationalInverse.Native.inputRows A) =
      InfoLossLAR.WorstCase.RationalInverse.Native.inputRows (InfoLossLAR.WorstCase.NativeLLL.basis A)
def DetSpec (detL : ZM → ℤ) : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), detL (List.ofFn fun a => List.ofFn (A a)) = A.det
def toMQ (m : ℕ) (A : QM) : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => (A.getD i []).getD j 0
def toMZ (m : ℕ) (A : ZM) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => (A.getD i []).getD j 0
def IsSqM {α : Type} (m : ℕ) (A : List (List α)) : Prop := A.length = m ∧ ∀ r ∈ A, r.length = m
noncomputable def toE (m : ℕ) (v : QV) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => ((v.getD i 0 : ℚ) : ℝ))
def ucoord (S : Sec) (y : ZV) : QV := mvQ S.Bi (vsubQ (castV y) S.c)
def InEll (S : Sec) (y : ZV) : Prop := sqNormQ (ucoord S y) ≤ 1
def WF (n : ℕ) (S : Sec) : Prop :=
  S.m ≤ n ∧ S.X0.length = n ∧ S.Mc.length = S.m ∧ (∀ col ∈ S.Mc, col.length = n) ∧
    IsSqM S.m S.B ∧ IsSqM S.m S.Bi ∧ toMQ S.m S.B * toMQ S.m S.Bi = 1
def Inv (n ρ : ℕ) (f : ZV → ℤ) (zs : ZV) (st : St) : Prop :=
  st.2.1.length = n ∧ inDom ρ st.2.1 = true ∧ st.2.2 = f st.2.1 ∧ (∀ S ∈ st.1, WF n S) ∧
    (f st.2.1 ≤ f zs ∨ ∃ S ∈ st.1, ∃ y : ZV, y.length = S.m ∧ toOrig n S y = zs ∧ InEll S y)
noncomputable def rr (m : ℕ) : ℝ := 1 / (128 * (m : ℝ)) * (1 - 1 / (32768 * (m : ℝ) ^ 2))
def cmax (m r : ℕ) : ℕ := 16 * m ^ 2 * r.size
def Rch (m r : ℕ) : ℕ := m ^ 3 * 2 ^ (m ^ 2) * r * 2 ^ (cmax m r + 2) + m + 2
def Kb (m : ℕ) : ℕ := 2 ^ (2 * m ^ 2 + 45) * m ^ 16 + 6
def Steps : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, r => cmax (m + 1) r + 3 + Kb (m + 1) * Steps m (Rch (m + 1) r)
def rankS (S : Sec) : ℕ := Steps S.m S.r0 - S.kc
def rankL (L : List Sec) : ℕ := (L.map rankS).sum
def levA (n L m : ℕ) : ℕ := (2 ^ 20 * (n + 1) ^ 4) ^ (n - m) * (L + 1)
def denB (m k : ℕ) : ℕ := 2 ^ ((40 + 10 * m.size) * k)
def Good (n L : ℕ) (S : Sec) : Prop :=
  WF n S ∧ 1 ≤ S.r0 ∧ S.r0 ≤ 2 ^ levA n L S.m ∧ (S.m = 0 → S.kc = 0) ∧
    S.kc ≤ cmax S.m S.r0 + 1 ∧
    (toMQ S.m S.B).det = (S.r0 : ℚ) ^ S.m * gam S.m ^ S.kc ∧
    (∀ x ∈ S.X0, |x| ≤ 2 ^ levA n L S.m) ∧ (∀ col ∈ S.Mc, ∀ x ∈ col, |x| ≤ 2 ^ levA n L S.m) ∧
    (∃ DB : ℕ, 0 < DB ∧ DB ≤ denB S.m S.kc ∧
      (∀ r ∈ S.B, ∀ x ∈ r, x.den ∣ DB ∧ |x| ≤ 2 ^ (levA n L S.m + S.kc)) ∧
      (∀ x ∈ S.c, x.den ∣ 12288 * S.m ^ 3 * DB ∧ |x| ≤ 2 ^ (levA n L S.m + S.kc + 1))) ∧
    (∃ DBi : ℕ, 0 < DBi ∧ DBi ≤ S.r0 * denB S.m S.kc ∧
      ∀ r ∈ S.Bi, ∀ x ∈ r, x.den ∣ DBi ∧ |x| ≤ 2 ^ S.kc) ∧
    (∀ r ∈ S.B, ∀ x ∈ r, |x| ≤ (S.r0 : ℚ) * 2 ^ S.kc)
end FourBlockIP350.CV
end


