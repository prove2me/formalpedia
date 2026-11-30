-- Prove2me | Definitions.hex_ad.hex_03.Def_RSLDCap5
-- name    : RSLDCap5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:54.522052+00:00
-- url     : https://prove2.me/theorems/ad03c1eb-a644-5e3b-b469-342a7c6de083
-- title:
--   RS list decoding library, part 5
-- statement:
--   Part 5 of a library formalizing the capacity-achieving list decoder for Reed–Solomon codes: the decoding algorithm and its input/output layer.
--
--   Field elements of $\mathbb F_q$ are represented by residues $0,\dots,q-1$, polynomials by coefficient lists, and every loop of the algorithm runs over a range bounded by the length of a unary padding list, with all arithmetic reduced modulo $q$. The part defines:
--
--   1. the list decoder `decode`: parse $(n,k,q,A,\alpha,y)$ from the binary input word; build the candidate list (by exhaustive enumeration for short codes, and by interpolation plus root finding otherwise); keep the candidates of degree $<k$ whose agreement with $y$ is at least $A$; remove duplicates; and write the list in the platform's output encoding;
--   2. the interpolation linear system: the eligible monomials $X^aY_0^{b_0}\cdots Y_d^{b_d}$, the local constraint keys, and the matrix entries, computed by binomial expansion from a fixed integer table;
--   3. Gaussian elimination over $\mathbb F_q$ and a kernel vector read off the reduced pivot rows;
--   4. root finding: partial derivatives of term lists, truncated power-series arithmetic, and the coefficient-lifting recursion.
--
--   It also proves the input/output facts: the input word parses to the expected numbers, the output encoding agrees with the platform's polynomial-list encoding, the input length is at most $6n+2k+2q+2A+12+4qn$, and pruning a complete candidate list returns exactly the list of close codewords, each once.
-- source:
--   Brakensiek–Chen–Putterman–Zhang–Zheng, Algorithmic list decoding of Reed–Solomon codes up to capacity (STOC 2027 submission #565), Section 3 (Lemmas 3.1–3.12, Proposition 3.13), pp. 13–26

import Mathlib
import Definitions.hex_dd.hex_9a.Def_RSListDecodingCapacity_AllRates_Decoding
import Definitions.hex_9e.hex_0b.Def_RSListDecodingCapacity_AllRates_Encoding
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Theorems.hex_3f.hex_ee.Thm_FptBridge_fpt_of_poly
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_cf.hex_22.Def_RSLDCap4

section
namespace RSLDAlg

def rng (pad : List Unit) (s : ℕ) : List ℕ :=
  (List.range pad.length).filter (fun i => decide (i < s))

def md (q : ℕ) : ℕ := if q = 0 then 1 else q

def mm (q a b : ℕ) : ℕ := a * b % md q

def am (q a b : ℕ) : ℕ := (a + b) % md q

def nm (q a : ℕ) : ℕ := (md q - a % md q) % md q

def sumM (q : ℕ) (xs : List ℕ) : ℕ := xs.foldl (fun s x => (s + x) % md q) 0

def prodM (q : ℕ) (xs : List ℕ) : ℕ := xs.foldl (fun s x => s * x % md q) (1 % md q)

def pw (pad : List Unit) (q a e : ℕ) : ℕ :=
  (rng pad e).foldl (fun acc _ => acc * a % md q) (1 % md q)

def inv (pad : List Unit) (q a : ℕ) : ℕ :=
  ((rng pad q).filter (fun x => decide (x * a % md q = 1 % md q))).head?.getD 0

def dfac (pad : List Unit) (u s : ℕ) : ℕ := (rng pad s).foldl (fun acc t => acc * (u - t)) 1

def fac (pad : List Unit) (s : ℕ) : ℕ := (rng pad s).foldl (fun acc t => acc * (t + 1)) 1

def chs (pad : List Unit) (q u s : ℕ) : ℕ := dfac pad u s / fac pad s % md q

def zres (q : ℕ) (z : ℤ) : ℕ := if z < 0 then nm q z.natAbs else z.natAbs % md q

def vecs (xs : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => xs.flatMap (fun a => (vecs xs t).map (fun v => a :: v))

def leq (a b : List ℕ) : Bool :=
  decide (a.length = b.length) && ((a.zip b).filter (fun p => decide (p.1 ≠ p.2))).isEmpty

def lookup (tab : List (List ℕ × ℤ)) (key : List ℕ) : ℤ :=
  ((tab.filter (fun p => leq p.1 key)).head?.getD ([], 0)).2

def pairsOf (w : List Bool) : List (Bool × Bool) :=
  (List.range (w.length / 2)).map (fun i => (w[2 * i]?.getD false, w[2 * i + 1]?.getD false))

def bitsVal (bs : List Bool) : ℕ :=
  bs.reverse.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

def decStep (st : List Bool × List ℕ) (p : Bool × Bool) : List Bool × List ℕ :=
  if p.1 then ([], st.2 ++ [bitsVal st.1]) else (st.1 ++ [p.2], st.2)

def decodeNats (w : List Bool) : List ℕ := ((pairsOf w).foldl decStep ([], [])).2

def encBitsL (bs : List Bool) : List Bool := bs.flatMap (fun b => [false, b]) ++ [true, false]

def encNatL (x : ℕ) : List Bool := encBitsL x.bits

def encVecL (k : ℕ) (c : List ℕ) : List Bool := encNatL k ++ c.flatMap encNatL

def encOut (k : ℕ) (L : List (List ℕ)) : List Bool := encNatL L.length ++ L.flatMap (encVecL k)

def kf (w : List Bool) : ℕ := Nat.size ((decodeNats w)[2]?.getD 0)

def evalP (q : ℕ) (c : List ℕ) (x : ℕ) : ℕ := c.reverse.foldl (fun acc a => (acc * x + a) % md q) 0

def agreeCount (q : ℕ) (c αs ys : List ℕ) : ℕ :=
  ((αs.zip ys).filter (fun p => decide (evalP q c p.1 = p.2))).length

def keep (q k A : ℕ) (αs ys : List ℕ) (c : List ℕ) : Bool :=
  ((c.drop k).filter (fun a => decide (a ≠ 0))).isEmpty && decide (A ≤ agreeCount q c αs ys)

def fixLen (pad : List Unit) (k : ℕ) (cv : List ℕ) : List ℕ := (rng pad k).map (fun s => cv[s]?.getD 0)

def memL (L : List (List ℕ)) (c : List ℕ) : Bool := !(L.filter (fun x => leq x c)).isEmpty

def dedupStep (acc : List (List ℕ)) (c : List ℕ) : List (List ℕ) :=
  if memL acc c then acc else acc ++ [c]

def dedupL (L : List (List ℕ)) : List (List ℕ) := L.foldl dedupStep []

noncomputable def keyFinsupp (d : ℕ) (l : List ℕ) : Option (Option (Fin d)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => match v with
    | none => l[0]?.getD 0
    | some none => l[1]?.getD 0
    | some (some j) => l[j.val + 2]?.getD 0)

noncomputable def rwPoly (d t c : ℕ) : MvPolynomial (Option (Option (Fin d))) ℤ :=
  MvPolynomial.X none ^ t *
    (MvPolynomial.X (some none) +
      ∑ j : Fin d, MvPolynomial.C ((-1 : ℤ) ^ ((j : ℕ) + 2)) * MvPolynomial.X none ^ (j : ℕ) *
        MvPolynomial.X (some (some j))) ^ c

def keysOf (d m W : ℕ) : List (List ℕ) :=
  (vecs (List.range (W + 2 * m + 1)) (d + 2)).filter (fun l =>
    decide (l[0]?.getD 0 + d * l[1]?.getD 0 < m) &&
    decide (l[2]?.getD 0 ≤ 2 * m - 1) &&
    decide ((((l.drop 2).zip (List.range d)).map (fun p => p.1 * p.2)).foldl (· + ·) 0 ≤ W + m - 1))

noncomputable def tabOf (d m W : ℕ) : List (List ℕ × ℤ) :=
  (List.range m).flatMap (fun t => (List.range (t + 1)).flatMap (fun c =>
    (keysOf d m W).map (fun e => ([t, c] ++ e, (rwPoly d t c).coeff (keyFinsupp d e)))))

structure Params where
  d : ℕ
  en : ℕ
  ed : ℕ
  tn : ℕ
  td : ℕ
  n0 : ℕ
  W : ℕ
  Cc : ℕ

def mOf (P : Params) : ℕ := P.d ^ 3

def Kof (P : Params) (n : ℕ) : ℕ := (P.td - P.tn) * P.en * n / (P.td * P.ed)

def Aof (P : Params) (n : ℕ) : ℕ := (P.en * n + P.ed - 1) / P.ed

def Bof (P : Params) (n : ℕ) : ℕ := (mOf P * Aof P n + (Kof P n - 1) - 1) / (Kof P n - 1)

def wsum (l : List ℕ) (w : ℕ → ℕ) : ℕ :=
  ((l.zip (List.range l.length)).map (fun p => p.1 * w p.2)).foldl (· + ·) 0

def eligible (P : Params) (K A B : ℕ) (u : List ℕ) : Bool :=
  decide (u.tail[1]?.getD 0 ≤ mOf P) &&
  decide (wsum u.tail (fun _ => 1) ≤ B) &&
  decide (u.head?.getD 0 + (K - 1) * wsum u.tail (fun _ => 1) < mOf P * A) &&
  decide (wsum u.tail (fun j => j - 1) ≤ P.W) &&
  decide (wsum u.tail (fun j => if 2 ≤ j then 1 else 0) ≤ P.Cc)

def mons (P : Params) (pad : List Unit) (n : ℕ) : List (List ℕ) :=
  ((rng pad (mOf P * Aof P n)).flatMap (fun x =>
      (vecs (rng pad (Bof P n + 1)) (P.d + 1)).map (fun ys => x :: ys))).filter
    (eligible P (Kof P n) (Aof P n) (Bof P n))

noncomputable def entry (P : Params) (pad : List Unit) (q α y : ℕ) (e u : List ℕ) : ℕ :=
  if (((u.drop 2).zip (e.drop 2)).filter (fun p => decide (p.2 < p.1))).isEmpty then
    sumM q ((rng pad (mOf P)).flatMap (fun t => (rng pad (t + 1)).map (fun c =>
      mm q (mm q (mm q (chs pad q (u[1]?.getD 0) c) (pw pad q y (u[1]?.getD 0 - c)))
                (mm q (chs pad q (u[0]?.getD 0) (t - c)) (pw pad q α (u[0]?.getD 0 - (t - c)))))
        (zres q (lookup (tabOf P.d (mOf P) P.W)
          ([t, c] ++ e.take 2 ++ ((e.drop 2).zip (u.drop 2)).map (fun p => p.1 - p.2)))))))
  else 0

noncomputable def rows (P : Params) (pad : List Unit) (q : ℕ) (αs ys : List ℕ)
    (ms : List (List ℕ)) : List (List ℕ) :=
  (αs.zip ys).flatMap (fun p => (keysOf P.d (mOf P) P.W).map (fun e =>
    ms.map (fun u => entry P pad q p.1 p.2 e u)))

def axpy (q a : ℕ) (x y : List ℕ) : List ℕ :=
  (y.zip x).map (fun p => (p.1 + (md q - a * p.2 % md q)) % md q)

def reduceRow (q : ℕ) (piv : List (ℕ × List ℕ)) (r : List ℕ) : List ℕ :=
  piv.foldl (fun r pr => axpy q (r[pr.1]?.getD 0) pr.2 r) r

def scaleV (q a : ℕ) (x : List ℕ) : List ℕ := x.map (fun b => a * b % md q)

def gaussStep (pad : List Unit) (q : ℕ) (piv : List (ℕ × List ℕ)) (r : List ℕ) :
    List (ℕ × List ℕ) :=
  let r' := reduceRow q piv r
  let p := r'.findIdx (fun a => decide (a ≠ 0))
  if p < r'.length then
    let r'' := scaleV q (inv pad q (r'[p]?.getD 0)) r'
    (piv.map (fun pr => (pr.1, axpy q (pr.2[p]?.getD 0) r'' pr.2))) ++ [(p, r'')]
  else piv

def gauss (pad : List Unit) (q : ℕ) (M : List (List ℕ)) : List (ℕ × List ℕ) :=
  M.foldl (gaussStep pad q) []

def kernelVec (q ncols : ℕ) (piv : List (ℕ × List ℕ)) : List ℕ :=
  let c := (List.range ncols).findIdx (fun j => (piv.filter (fun pr => decide (pr.1 = j))).isEmpty)
  (List.range ncols).map (fun j =>
    if j = c then 1 % md q
    else nm q (((piv.filter (fun pr => decide (pr.1 = j))).head?.getD (0, [])).2[c]?.getD 0))

def derivE (pad : List Unit) (q : ℕ) (e : List ℕ) (G : List (List ℕ × ℕ)) :
    List (List ℕ × ℕ) :=
  G.map (fun t => (t.1.head?.getD 0 :: (t.1.tail.zip e).map (fun p => p.1 - p.2),
    mm q t.2 (prodM q ((t.1.tail.zip e).map (fun p => dfac pad p.1 p.2 % md q)))))

def unitV (d j : ℕ) : List ℕ := (List.range (d + 1)).map (fun l => if l = j then 1 else 0)

def evalAt (pad : List Unit) (q : ℕ) (G : List (List ℕ × ℕ)) (x : ℕ) (zs : List ℕ) : ℕ :=
  sumM q (G.map (fun t => mm q t.2 (mm q (pw pad q x (t.1.head?.getD 0))
    (prodM q ((t.1.tail.zip zs).map (fun p => pw pad q p.2 p.1))))))

def tmul (pad : List Unit) (q L : ℕ) (a b : List ℕ) : List ℕ :=
  (rng pad L).map (fun s => sumM q ((rng pad (s + 1)).map (fun r =>
    (a[r]?.getD 0) * (b[s - r]?.getD 0) % md q)))

def tone (pad : List Unit) (q L : ℕ) : List ℕ := (rng pad L).map (fun s => if s = 0 then 1 % md q else 0)

def tpow (pad : List Unit) (q L : ℕ) (a : List ℕ) (e : ℕ) : List ℕ :=
  (rng pad e).foldl (fun acc _ => tmul pad q L acc a) (tone pad q L)

def thasse (pad : List Unit) (q L l : ℕ) (f : List ℕ) : List ℕ :=
  (rng pad L).map (fun s => chs pad q (s + l) l * (f[s + l]?.getD 0) % md q)

def tshift (pad : List Unit) (q L α u : ℕ) : List ℕ :=
  (rng pad L).map (fun s => chs pad q u s * pw pad q α (u - s) % md q)

def tadd (q : ℕ) (a b : List ℕ) : List ℕ := (a.zip b).map (fun p => (p.1 + p.2) % md q)

def evalTrunc (pad : List Unit) (q d L α : ℕ) (f : List ℕ) (G : List (List ℕ × ℕ)) : List ℕ :=
  G.foldl (fun acc t => tadd q acc
      ((((List.range (d + 1)).zip t.1.tail).foldl
          (fun pr p => tmul pad q L pr (tpow pad q L (thasse pad q L p.1 f) p.2))
          (tshift pad q L α (t.1.head?.getD 0))).map (fun a => t.2 * a % md q)))
    ((rng pad L).map (fun _ => 0))

def liftC (pad : List Unit) (q d K : ℕ) (G : List (List ℕ × ℕ)) (j α : ℕ) (β : List ℕ) :
    List ℕ :=
  let b := evalAt pad q (derivE pad q (unitV d j) G) α β
  let f := ((rng pad K).filter (fun i => decide (j < i))).foldl (fun f i =>
      f ++ [mm q (nm q ((evalTrunc pad q d (i - j + 1) α f G)[i - j]?.getD 0))
        (inv pad q (mm q b (chs pad q i j)))]) (β.take (j + 1))
  (rng pad K).map (fun s => sumM q ((rng pad K).map (fun i =>
    mm q (mm q (f[i]?.getD 0) (chs pad q i s)) (pw pad q (nm q α) (i - s)))))

def candSmall (pad : List Unit) (q k n0 : ℕ) : List (List ℕ) :=
  (vecs (rng pad q) n0).map (fun v => v.take k)

noncomputable def interpQ (P : Params) (pad : List Unit) (q n : ℕ) (αs ys : List ℕ) :
    List (List ℕ × ℕ) :=
  let ms := mons P pad n
  ms.zip (kernelVec q ms.length (gauss pad q (rows P pad q αs ys ms)))

noncomputable def candLarge (P : Params) (pad : List Unit) (q n : ℕ) (αs ys : List ℕ) :
    List (List ℕ) :=
  let Q := interpQ P pad q n αs ys
  (vecs (rng pad (Bof P n + 1)) (P.d + 1)).flatMap (fun e =>
    (List.range (P.d + 1)).flatMap (fun j =>
      (rng pad (mOf P * Aof P n)).flatMap (fun a =>
        (vecs (rng pad q) (P.d + 1)).map (fun β =>
          liftC pad q P.d (Kof P n) (derivE pad q e Q) j a β))))

noncomputable def decode (P : Params) (inp : List Bool × List Unit) : List Bool :=
  let ns := decodeNats inp.1
  let pad := inp.2
  let n := ns[0]?.getD 0
  let k := ns[1]?.getD 0
  let q := ns[2]?.getD 0
  let A := ns[3]?.getD 0
  let αs := (ns.drop 5).take n
  let ys := (ns.drop (6 + n)).take n
  let cands := if n < P.n0 then candSmall pad q k P.n0 else candLarge P pad q n αs ys
  encOut k (dedupL ((cands.filter (keep q k A αs ys)).map (fixLen pad k)))

end RSLDAlg
end

section
namespace RSLDAlg

open Polynomial RSListDecoding

noncomputable def expF (d : ℕ) (u : List ℕ) : Option (Fin (d + 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => match v with
    | none => u[0]?.getD 0
    | some j => u[j.val + 1]?.getD 0)

noncomputable def termsPoly (q d : ℕ) (G : List (List ℕ × ℕ)) :
    MvPolynomial (Option (Fin (d + 1))) (ZMod q) :=
  (G.map (fun t => MvPolynomial.monomial (expF d t.1) (t.2 : ZMod q))).sum

noncomputable def polyOf (q : ℕ) (cv : List ℕ) : (ZMod q)[X] :=
  ∑ i : Fin cv.length, Polynomial.monomial (i : ℕ) (cv.get i : ZMod q)

noncomputable def pderivs (q d : ℕ) (e : List ℕ) (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q)) :
    MvPolynomial (Option (Fin (d + 1))) (ZMod q) :=
  (List.finRange (d + 1)).foldl
    (fun G j => (⇑(MvPolynomial.pderiv (R := ZMod q) (some j)))^[e[j.val]?.getD 0] G) Q

noncomputable def dotZ (q : ℕ) (r v : List ℕ) : ZMod q :=
  ((r.zip v).map (fun p => (p.1 : ZMod q) * (p.2 : ZMod q))).sum

noncomputable def jetPoint {q d : ℕ} (P : (ZMod q)[X]) (a : ZMod q) : Option (Fin (d + 1)) → ZMod q :=
  fun v => Option.elim v a (fun l => (Polynomial.hasseDeriv (l : ℕ) P).eval a)

noncomputable def jetList {q : ℕ} (d : ℕ) (P : (ZMod q)[X]) (a : ZMod q) : List ℕ :=
  (List.range (d + 1)).map (fun l => ((Polynomial.hasseDeriv l P).eval a).val)

def resList {q n : ℕ} (v : Fin n → ZMod q) : List ℕ := (List.ofFn v).map ZMod.val

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial RSListDecodingCapacity.AllRates

def io_pairs : List Bool → List (Bool × Bool)
  | a :: b :: w => (a, b) :: io_pairs w
  | _ => []

theorem io_pairsOf_cons (a b : Bool) (w : List Bool) :
    pairsOf (a :: b :: w) = (a, b) :: pairsOf w := by
  unfold pairsOf
  have : (a :: b :: w).length / 2 = w.length / 2 + 1 := by simp; omega
  rw [this, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.cons.injEq]
  refine ⟨by simp, List.map_congr_left ?_⟩
  intro i _
  simp only [Function.comp, show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
  simp

theorem io_pairsOf_eq (w : List Bool) : pairsOf w = io_pairs w := by
  induction w using io_pairs.induct with
  | case1 a b w ih => rw [io_pairsOf_cons, ih]; rfl
  | case2 w h =>
    match w, h with
    | [], _ => rfl
    | [a], _ => simp [pairsOf, io_pairs]
    | a :: b :: w, h => exact absurd rfl (h a b w)

theorem io_pairs_append (u v : List Bool) (hu : Even u.length) :
    io_pairs (u ++ v) = io_pairs u ++ io_pairs v := by
  induction u using io_pairs.induct with
  | case1 a b w ih =>
    simp only [List.cons_append, io_pairs, List.cons_append]
    rw [ih (by simpa [Nat.even_add_one, parity_simps] using hu)]
  | case2 w h =>
    match w, h with
    | [], _ => rfl
    | [a], _ => simp at hu
    | a :: b :: w, h => exact absurd rfl (h a b w)

theorem io_bitsVal_cons (b : Bool) (bs : List Bool) :
    bitsVal (b :: bs) = (if b then 1 else 0) + 2 * bitsVal bs := by
  unfold bitsVal
  simp [List.foldl_append]
  omega

theorem io_bitsVal_digits (l : List ℕ) (hl : ∀ x ∈ l, x < 2) :
    bitsVal (l.map fun d => decide (d = 1)) = Nat.ofDigits 2 l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, io_bitsVal_cons, Nat.ofDigits_cons, ih (fun y hy => hl y (by simp [hy]))]
    have := hl x (by simp)
    interval_cases x <;> simp

theorem io_bitsVal_encNat (x : ℕ) :
    bitsVal ((Nat.digits 2 x).map fun d => decide (d = 1)) = x := by
  rw [io_bitsVal_digits _ (fun y hy => Nat.digits_lt_base (by norm_num) hy), Nat.ofDigits_digits]

theorem io_encBits_pairs (L : List Bool) :
    io_pairs (encBits L) = L.map (fun b => (false, b)) ++ [(true, false)] := by
  unfold encBits
  induction L with
  | nil => rfl
  | cons b L ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, io_pairs, ih,
      List.map_cons]

theorem io_encNat_len (x : ℕ) : (encNat x).length = 2 * (Nat.digits 2 x).length + 2 := by
  have h : ∀ l : List ℕ, (l.flatMap (fun b => [false, decide (b = 1)])).length = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, ih]; ring
  simp only [encNat, encBits, List.flatMap_map, List.length_append, h]; simp

theorem io_fold_map (acc : List Bool) (ns : List ℕ) (L : List Bool) :
    (L.map (fun b => (false, b))).foldl decStep (acc, ns) = (acc ++ L, ns) := by
  induction L generalizing acc with
  | nil => simp
  | cons b L ih => simp [decStep, ih]

theorem io_fold_encNat (ns : List ℕ) (x : ℕ) :
    (io_pairs (encNat x)).foldl decStep ([], ns) = ([], ns ++ [x]) := by
  rw [encNat, io_encBits_pairs, List.foldl_append, io_fold_map]
  simp [decStep, io_bitsVal_encNat]

theorem io_decode_flatMap (L : List ℕ) : decodeNats (L.flatMap encNat) = L := by
  have key : ∀ (ns : List ℕ) (L : List ℕ),
      (io_pairs (L.flatMap encNat)).foldl decStep ([], ns) = ([], ns ++ L) := by
    intro ns L
    induction L generalizing ns with
    | nil => simp [io_pairs]
    | cons x L ih =>
      rw [List.flatMap_cons, io_pairs_append _ _ (by rw [io_encNat_len]; exact ⟨(Nat.digits 2 x).length + 1, by ring⟩),
        List.foldl_append, io_fold_encNat, ih]
      simp
  unfold decodeNats
  rw [io_pairsOf_eq, key]
  simp

theorem io_encList_eq {β : Type} (f : β → ℕ) (l : List β) :
    encList (fun b => encNat (f b)) l = (l.length :: l.map f).flatMap encNat := by
  simp [encList, List.flatMap_map]

theorem decodeNats_input {q n : ℕ} (k A : ℕ) (α y : Fin n → ZMod q) :
    decodeNats (encDecodingInput k A α y) = [n, k, q, A, n] ++ resList α ++ [n] ++ resList y := by
  have h : encDecodingInput k A α y =
      ([n, k, q, A, n] ++ resList α ++ [n] ++ resList y).flatMap encNat := by
    have e : ∀ v : Fin n → ZMod q,
        List.flatMap encZMod (List.ofFn v) = List.flatMap encNat (List.ofFn (ZMod.val ∘ v)) := by
      intro v; rw [← List.map_ofFn, List.flatMap_map]; rfl
    simp [encDecodingInput, encVec, encList, resList, List.flatMap_append, e, List.append_assoc]
  rw [h, io_decode_flatMap]

theorem kf_input {q n : ℕ} (k A : ℕ) (α y : Fin n → ZMod q) :
    kf (encDecodingInput k A α y) = Nat.size q := by
  simp [kf, decodeNats_input]

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial RSListDecodingCapacity.AllRates

theorem io_coeff_polyOf (q : ℕ) (cv : List ℕ) (i : ℕ) :
    (polyOf q cv).coeff i = ((cv[i]?.getD 0 : ℕ) : ZMod q) := by
  unfold polyOf
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hi : i < cv.length
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp [List.getElem?_eq_getElem hi]
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
    · simp
  · rw [Finset.sum_eq_zero]
    · rw [List.getElem?_eq_none (by omega)]; simp
    · intro b _; rw [if_neg]; intro h; have := b.2; omega

theorem io_encNatL (x : ℕ) : encNatL x = encNat x := by
  unfold encNatL encNat encBitsL encBits
  rw [Nat.digits_two_eq_bits, List.map_map]
  congr 2
  conv_lhs => rw [← List.map_id x.bits]
  apply List.map_congr_left
  intro b _; cases b <;> rfl

theorem io_mem_rng (pad : List Unit) (s i : ℕ) : i ∈ rng pad s ↔ i < pad.length ∧ i < s := by
  simp [rng]

theorem io_rng_eq (pad : List Unit) (s : ℕ) : rng pad s = List.range (min pad.length s) := by
  unfold rng
  generalize pad.length = N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : N < s
    · rw [show min (N + 1) s = min N s + 1 by omega, show min N s = N by omega, List.range_succ]
      simp [h]
    · rw [show min (N + 1) s = min N s by omega]; simp [h]

theorem io_rng_of_le (pad : List Unit) (s : ℕ) (h : s ≤ pad.length) : rng pad s = List.range s := by
  rw [io_rng_eq, Nat.min_eq_right h]

theorem io_rng_length_le (pad : List Unit) (s : ℕ) : (rng pad s).length ≤ s := by
  rw [io_rng_eq]; simp

theorem io_coeffs_val {q : ℕ} [NeZero q] (k : ℕ) (cv : List ℕ) (hlen : cv.length = k)
    (hlt : ∀ a ∈ cv, a < q) :
    (List.range k).map (fun i => ((polyOf q cv).coeff i).val) = cv := by
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, io_coeff_polyOf, List.getElem?_eq_getElem h2,
    Option.getD_some]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _ (List.getElem_mem h2))]

theorem encOut_eq {q k : ℕ} [NeZero q] (L : List (List ℕ))
    (hL : ∀ cv ∈ L, cv.length = k ∧ ∀ a ∈ cv, a < q) :
    encOut k L = encPolyList k (L.map (polyOf q)) := by
  unfold encOut encPolyList encList
  rw [io_encNatL, List.length_map, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro cv hcv
  unfold encVecL encPoly encList
  rw [io_encNatL, List.length_map, List.length_range]
  congr 1
  conv_lhs => rw [← io_coeffs_val k cv (hL cv hcv).1 (hL cv hcv).2]
  simp [List.flatMap_map, encZMod, io_encNatL]

theorem io_encNat_len_le (x : ℕ) : (encNat x).length ≤ 2 * x + 2 := by
  rw [io_encNat_len]
  have : (Nat.digits 2 x).length ≤ x :=
    (Nat.digits_length_le_iff (by norm_num) x).mpr Nat.lt_two_pow_self
  omega

theorem io_encVec_len {q n : ℕ} [NeZero q] (v : Fin n → ZMod q) :
    (encVec v).length ≤ 2 * n + 2 + 2 * q * n := by
  unfold encVec encList
  rw [List.length_append, List.length_ofFn]
  have h1 := io_encNat_len_le n
  have h2 : (List.flatMap encZMod (List.ofFn v)).length ≤ n * (2 * q) := by
    rw [List.length_flatMap]
    have : ∀ x ∈ (List.ofFn v).map (fun a => (encZMod a).length), x ≤ 2 * q := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      have := io_encNat_len_le a.val
      have := ZMod.val_lt a
      unfold encZMod; omega
    have := List.sum_le_card_nsmul _ _ this
    simpa using this
  nlinarith

theorem encDecodingInput_length {q n : ℕ} [NeZero q] (k A : ℕ) (α y : Fin n → ZMod q) :
    (encDecodingInput k A α y).length ≤ 6 * n + 2 * k + 2 * q + 2 * A + 12 + 4 * q * n := by
  unfold encDecodingInput
  simp only [List.length_append]
  have := io_encNat_len_le n
  have := io_encNat_len_le k
  have := io_encNat_len_le q
  have := io_encNat_len_le A
  have := io_encVec_len α
  have := io_encVec_len y
  nlinarith

theorem io_mem_vecs (xs : List ℕ) (t : ℕ) (v : List ℕ) :
    v ∈ vecs xs t ↔ v.length = t ∧ ∀ a ∈ v, a ∈ xs := by
  induction t generalizing v with
  | zero => cases v <;> simp [vecs]
  | succ t ih =>
    cases v with
    | nil => simp [vecs]
    | cons a v => simp [vecs, ih]; tauto

theorem io_vecs_length (xs : List ℕ) (t : ℕ) : (vecs xs t).length = xs.length ^ t := by
  induction t with
  | zero => simp [vecs]
  | succ t ih =>
    simp [vecs, List.length_flatMap, ih, pow_succ, List.map_const']
    ring

theorem io_polyOf_coeffs {q : ℕ} [NeZero q] (k : ℕ) (P : (ZMod q)[X]) (hP : P.degree < k) :
    polyOf q ((List.range k).map (fun i => (P.coeff i).val)) = P := by
  ext i
  rw [io_coeff_polyOf]
  by_cases hi : i < k
  · simp [List.getElem?_map, List.getElem?_range hi]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.getD_none, Nat.cast_zero]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hP (by exact_mod_cast (not_lt.mp hi)))).symm

theorem candSmall_complete {q k n0 : ℕ} [NeZero q] (pad : List Unit) (hq : q ≤ pad.length)
    (hk : k ≤ n0) :
    (∀ cv ∈ candSmall pad q k n0, ∀ a ∈ cv, a < q) ∧
    (∀ P : (ZMod q)[X], P.degree < k → ∃ cv ∈ candSmall pad q k n0, polyOf q cv = P) ∧
    (candSmall pad q k n0).length ≤ q ^ n0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro cv hcv a ha
    simp only [candSmall, List.mem_map] at hcv
    obtain ⟨v, hv, rfl⟩ := hcv
    have := ((io_mem_vecs _ _ _).mp hv).2 a (List.mem_of_mem_take ha)
    exact ((io_mem_rng _ _ _).mp this).2
  · intro P hP
    refine ⟨(List.range k).map (fun i => (P.coeff i).val), ?_, io_polyOf_coeffs k P hP⟩
    simp only [candSmall, List.mem_map]
    refine ⟨(List.range n0).map (fun i => (P.coeff i).val), ?_, ?_⟩
    · rw [io_mem_vecs]
      refine ⟨by simp, ?_⟩
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨i, _, rfl⟩ := ha
      rw [io_mem_rng]
      have := ZMod.val_lt (P.coeff i)
      omega
    · rw [← List.map_take, List.take_range, Nat.min_eq_left hk]
  · simp only [candSmall, List.length_map, io_vecs_length]
    exact Nat.pow_le_pow_left (io_rng_length_le _ _) _

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial RSListDecodingCapacity.AllRates

theorem io_leq_iff (a b : List ℕ) : leq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [leq]
  | cons x a ih =>
    cases b with
    | nil => simp [leq]
    | cons y b =>
      have := ih b
      simp only [leq, List.length_cons, List.zip_cons_cons, List.filter_cons] at this ⊢
      by_cases hxy : x = y
      · subst hxy; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.cons.injEq, true_and, Nat.add_right_cancel_iff]; exact this
      · simp [hxy]

theorem io_memL_iff (L : List (List ℕ)) (x : List ℕ) : memL L x = true ↔ x ∈ L := by
  simp only [memL, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff,
    io_leq_iff, not_forall, not_not, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro h; exact ⟨x, h, rfl⟩

theorem io_dedup_fold (T : List (List ℕ)) : ∀ acc : List (List ℕ),
    (∀ x, x ∈ T.foldl dedupStep acc ↔ x ∈ acc ∨ x ∈ T) ∧
    (acc.Nodup → (T.foldl dedupStep acc).Nodup) ∧
    (T.foldl dedupStep acc).length ≤ acc.length + T.length := by
  induction T with
  | nil => intro acc; simp
  | cons c T ih =>
    intro acc
    obtain ⟨h1, h2, h3⟩ := ih (dedupStep acc c)
    simp only [List.foldl_cons]
    unfold dedupStep at h1 h2 h3 ⊢
    by_cases hm : memL acc c = true
    · have hc := (io_memL_iff _ _).mp hm
      simp only [hm, ↓reduceIte] at h1 h2 h3 ⊢
      refine ⟨fun x => ?_, h2, by simp; omega⟩
      rw [h1]; simp only [List.mem_cons]
      constructor
      · rintro (h | h) <;> tauto
      · rintro (h | rfl | h) <;> tauto
    · have hc : c ∉ acc := fun h => hm ((io_memL_iff _ _).mpr h)
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢
      refine ⟨fun x => ?_, fun hn => h2 (List.nodup_append.mpr ⟨hn, by simp, ?_⟩),
        by simp at h3 ⊢; omega⟩
      · rw [h1]; simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false]; tauto
      · intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hc ha

theorem io_evalP_cons (q : ℕ) (a : ℕ) (cv : List ℕ) (x : ℕ) :
    evalP q (a :: cv) x = (evalP q cv x * x + a) % md q := by
  simp [evalP, List.foldl_append]

theorem io_polyOf_cons (q : ℕ) (a : ℕ) (cv : List ℕ) :
    polyOf q (a :: cv) = Polynomial.C (a : ZMod q) + Polynomial.X * polyOf q cv := by
  ext i
  rw [Polynomial.coeff_add, io_coeff_polyOf, Polynomial.coeff_C]
  cases i with
  | zero => simp
  | succ i => simp [Polynomial.coeff_X_mul, io_coeff_polyOf]

theorem io_md (q : ℕ) [NeZero q] : md q = q := by simp [md, NeZero.ne q]

theorem io_evalP_cast (q : ℕ) [NeZero q] (cv : List ℕ) (x : ℕ) :
    ((evalP q cv x : ℕ) : ZMod q) = (polyOf q cv).eval (x : ZMod q) := by
  induction cv with
  | nil => simp [evalP, polyOf]
  | cons a cv ih =>
    rw [io_evalP_cons, io_polyOf_cons, io_md, ZMod.natCast_mod]
    push_cast; rw [ih]; simp; ring

theorem io_evalP_lt (q : ℕ) [NeZero q] (cv : List ℕ) (x : ℕ) : evalP q cv x < q := by
  cases cv with
  | nil => simp [evalP]; exact Nat.pos_of_ne_zero (NeZero.ne q)
  | cons a cv => rw [io_evalP_cons, io_md]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))

theorem io_evalP_iff (q : ℕ) [NeZero q] (cv : List ℕ) (a b : ZMod q) :
    evalP q cv a.val = b.val ↔ (polyOf q cv).eval a = b := by
  have h := io_evalP_cast q cv a.val
  rw [ZMod.natCast_zmod_val] at h
  rw [← ZMod.val_injective q |>.eq_iff, ← h, ZMod.val_natCast, Nat.mod_eq_of_lt (io_evalP_lt q cv _)]

theorem io_agreeCount (q n : ℕ) [NeZero q] (cv : List ℕ) (α y : Fin n → ZMod q) :
    agreeCount q cv (resList α) (resList y) = agreement α y (polyOf q cv) := by
  unfold agreeCount agreement resList
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map, List.map_map, List.zip_map',
    List.filter_map, List.length_map]
  simp only [Function.comp_def, io_evalP_iff]
  rw [Fin.univ_def]
  simp only [Finset.filter, Finset.card_mk, Multiset.filter_coe, Multiset.coe_card]
  congr 1
  exact List.filter_congr (fun x _ => by simp)

end RSLDAlg
end

section
namespace RSLDAlg
open Polynomial RSListDecodingCapacity.AllRates

theorem io_fixLen_eq (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) (cv : List ℕ) :
    fixLen pad k cv = (List.range k).map (fun s => cv[s]?.getD 0) := by
  rw [fixLen, io_rng_of_le _ _ hk]

theorem io_coeff_fixLen (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) (q : ℕ) (cv : List ℕ)
    (i : ℕ) : (polyOf q (fixLen pad k cv)).coeff i = if i < k then ((cv[i]?.getD 0 : ℕ) : ZMod q)
      else 0 := by
  rw [io_coeff_polyOf, io_fixLen_eq _ _ hk]
  split_ifs with hi
  · simp [List.getElem?_map, List.getElem?_range hi]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem io_polyOf_fixLen (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) (q : ℕ) (cv : List ℕ)
    (hz : ∀ a ∈ cv.drop k, a = 0) : polyOf q (fixLen pad k cv) = polyOf q cv := by
  ext i
  rw [io_coeff_fixLen _ _ hk, io_coeff_polyOf]
  split_ifs with hi
  · rfl
  · by_cases hl : i < cv.length
    · have : cv[i] ∈ cv.drop k := by
        rw [List.mem_iff_getElem]
        refine ⟨i - k, by simp; omega, ?_⟩
        simp only [List.getElem_drop]; congr 1; omega
      rw [List.getElem?_eq_getElem hl, hz _ this]; simp
    · rw [List.getElem?_eq_none (by omega)]; simp

theorem io_degree_fixLen (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) (q : ℕ) (cv : List ℕ) :
    (polyOf q (fixLen pad k cv)).degree < k := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  rw [io_coeff_fixLen _ _ hk, if_neg (by omega)]

theorem io_polyOf_inj {q : ℕ} [NeZero q] (k : ℕ) (a b : List ℕ) (ha : a.length = k)
    (hb : b.length = k) (ha' : ∀ x ∈ a, x < q) (hb' : ∀ x ∈ b, x < q)
    (h : polyOf q a = polyOf q b) : a = b := by
  rw [← io_coeffs_val k a ha ha', ← io_coeffs_val k b hb hb', h]

theorem io_keep_iff (q k A : ℕ) (αs ys cv : List ℕ) :
    keep q k A αs ys cv = true ↔ (∀ a ∈ cv.drop k, a = 0) ∧ A ≤ agreeCount q cv αs ys := by
  simp [keep, List.filter_eq_nil_iff]

theorem prune_exact {q n k A : ℕ} [Fact q.Prime] (pad : List Unit) (hk : k ≤ pad.length)
    (α y : Fin n → ZMod q) (cands : List (List ℕ)) (hc : ∀ cv ∈ cands, ∀ a ∈ cv, a < q)
    (hcomplete : ∀ P : (ZMod q)[X], P.degree < k → A ≤ agreement α y P →
      ∃ cv ∈ cands, polyOf q cv = P) :
    (∀ cv ∈ dedupL ((cands.filter (keep q k A (resList α) (resList y))).map (fixLen pad k)),
        cv.length = k ∧ ∀ a ∈ cv, a < q) ∧
    ((dedupL ((cands.filter (keep q k A (resList α) (resList y))).map (fixLen pad k))).map
        (polyOf q)).Nodup ∧
    (∀ P : (ZMod q)[X],
      P ∈ (dedupL ((cands.filter (keep q k A (resList α) (resList y))).map (fixLen pad k))).map
          (polyOf q) ↔ (P.degree < k ∧ A ≤ agreement α y P)) ∧
    (dedupL ((cands.filter (keep q k A (resList α) (resList y))).map (fixLen pad k))).length ≤
      cands.length := by
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hq0.ne'⟩
  set S := cands.filter (keep q k A (resList α) (resList y)) with hS
  set T := S.map (fixLen pad k) with hT
  obtain ⟨hD1, hD2, hD3⟩ := io_dedup_fold T []
  have hmemD : ∀ x, x ∈ dedupL T ↔ x ∈ T := fun x => by
    rw [dedupL, hD1]; simp
  have hTspec : ∀ cv ∈ T, cv.length = k ∧ ∀ a ∈ cv, a < q := by
    intro cv hcv
    rw [hT, List.mem_map] at hcv
    obtain ⟨c0, hc0, rfl⟩ := hcv
    have hc0' : c0 ∈ cands := List.mem_of_mem_filter hc0
    rw [io_fixLen_eq _ _ hk]
    refine ⟨by simp, ?_⟩
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨s, _, rfl⟩ := ha
    cases h : c0[s]? with
    | none => simp [hq0]
    | some v => simp only [Option.getD_some]; exact hc c0 hc0' v (List.mem_of_getElem? h)
  refine ⟨fun cv hcv => hTspec cv ((hmemD cv).mp hcv), ?_, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (hD2 List.nodup_nil)
    intro a ha b hb hab
    have ha' := hTspec a ((hmemD a).mp ha)
    have hb' := hTspec b ((hmemD b).mp hb)
    exact io_polyOf_inj k a b ha'.1 hb'.1 ha'.2 hb'.2 hab
  · intro P
    rw [List.mem_map]
    constructor
    · rintro ⟨cv, hcv, rfl⟩
      have hcvT := (hmemD cv).mp hcv
      rw [hT, List.mem_map] at hcvT
      obtain ⟨c0, hc0, rfl⟩ := hcvT
      rw [hS, List.mem_filter, io_keep_iff] at hc0
      obtain ⟨_, hz, hA⟩ := hc0
      refine ⟨io_degree_fixLen _ _ hk _ _, ?_⟩
      rw [io_polyOf_fixLen _ _ hk _ _ hz, ← io_agreeCount]
      exact hA
    · rintro ⟨hdeg, hA⟩
      obtain ⟨cv, hcv, rfl⟩ := hcomplete P hdeg hA
      have hz : ∀ a ∈ cv.drop k, a = 0 := by
        intro a ha
        rw [List.mem_iff_getElem] at ha
        obtain ⟨m, hm, rfl⟩ := ha
        rw [List.getElem_drop]
        have hkm : k + m < cv.length := by simp at hm; omega
        have hlt : cv[k + m] < q := hc cv hcv _ (List.getElem_mem _)
        have h0 : (polyOf q cv).coeff (k + m) = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast (by omega)))
        rw [io_coeff_polyOf, List.getElem?_eq_getElem hkm, Option.getD_some] at h0
        have := congrArg ZMod.val h0
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at this
      refine ⟨fixLen pad k cv, (hmemD _).mpr ?_, io_polyOf_fixLen _ _ hk _ _ hz⟩
      rw [hT]
      refine List.mem_map_of_mem ?_
      rw [hS, List.mem_filter, io_keep_iff, io_agreeCount]
      exact ⟨hcv, hz, hA⟩
  · have := hD3
    simp only [List.length_nil, zero_add] at this
    calc (dedupL T).length ≤ T.length := this
      _ = S.length := by rw [hT, List.length_map]
      _ ≤ cands.length := List.length_filter_le _ _

end RSLDAlg
end


