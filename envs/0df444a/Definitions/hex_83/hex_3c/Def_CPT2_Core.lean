-- Prove2me | Definitions.hex_83.hex_3c.Def_CPT2_Core
-- name    : CPT2_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T16:05:16.620231+00:00
-- url     : https://prove2.me/theorems/833c6b37-a085-52ca-ad45-63086a3defeb
-- title:
--   Carbon pricing: ellipsoid-based minimal-price algorithm (definitions)
-- statement:
--   Algorithm-level definitions for the polynomial-time computation of the minimal carbon price (Theorem 5.2 of Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*).
--
--   An instance is a record $I=(n_V,E,\mathcal C,B)$: $n_V$ vertices, a list $E$ of edges $(u,v,\beta,\sigma,\omega,g)$ with a piecewise-affine, strictly increasing cost $c_e$ (breakpoints $\beta$, slopes $\sigma$, offsets $\omega$) and emission factor $g_e$, a list $\mathcal C$ of commodities $(s_i,t_i,d_i)$, and an emission budget $B$.
--
--   The file defines, over $\mathbb Q$:
--
--   1. the cost $c_e$, its inverse $c_e^{-1}$, the Beckmann potential $\phi_e(x)=\int_0^x c_e$ and its convex conjugate $\phi_e^*$;
--   2. Bellman–Ford shortest-path distances and the Lagrangian dual function
--   $$h(y,\mu)=\sum_i d_i\,\mathrm{dist}_i(y+\mu g)-\mu B-\sum_e \phi_e^*(y_e)$$
--   together with a supergradient;
--   3. a separation oracle for the hypograph $K=\{(y,\mu,t):0\le y\le Y,\ 0\le\mu\le M,\ T_{\rm low}\le t\le h(y,\mu)\}$ and the Grötschel–Lovász–Schrijver rounded central-cut ellipsoid method maximizing $t$ over $K$;
--   4. primal recovery $\hat\ell_e=c_e^{-1}(\tilde y_e)$ followed by exact rounding to denominators at most $\Delta$, and an exact LP whose optimal $\mu$-coordinate is the minimal price;
--   5. the top-level algorithm `core : Inp → ℚ`, its input encodings, and the real-valued objects (dual function $h$, body $K$) used in its correctness proof.
--
--   **Formalization Note** The exact LP solution is obtained from the platform theorem `IntConeFPT.lp_oracle_toolkit` (a proved polynomial-time exact LP oracle) via `Classical.choose`.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5, Theorem 5.2 (p. 32). The paper proves Theorem 5.2 by a binary search on the price; these definitions implement an alternative polynomial-time algorithm (ellipsoid method on the Lagrangian dual, exact rounding, and an LP for the minimal price).

import Mathlib
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation
import Definitions.hex_df.hex_f7.Def_ProperEqExtensive_PPADRed_RatRound
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Theorems.hex_6c.hex_ee.Thm_IntConeFPT_lp_oracle_toolkit
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic

namespace CPT2
open Turing.MultiTapeTM
section Generic
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def pieceIdx (bp : List K) (z : K) : ℕ := (bp.filter (fun s => decide (s ≤ z))).length
def ecostG (bp sl of : List K) (z : K) : K :=
  sl.getD (pieceIdx bp z) 0 * z + of.getD (pieceIdx bp z) 0
def einvG (bp sl of : List K) (y : K) : K :=
  if y ≤ ecostG bp sl of 0 then 0 else
    (y - of.getD ((bp.filter (fun s => decide (ecostG bp sl of s ≤ y))).length) 0) /
      sl.getD ((bp.filter (fun s => decide (ecostG bp sl of s ≤ y))).length) 1
def pieceIntG (bp sl of : List K) (z : K) (k : ℕ) : K :=
  if (0 :: bp).getD k 0 < (if k < bp.length then min (bp.getD k 0) z else z) then
    sl.getD k 0 * ((if k < bp.length then min (bp.getD k 0) z else z) ^ 2 -
        ((0 :: bp).getD k 0) ^ 2) / 2 +
      of.getD k 0 * ((if k < bp.length then min (bp.getD k 0) z else z) - (0 :: bp).getD k 0)
  else 0
def epotG (bp sl of : List K) (z : K) : K :=
  ((List.range (bp.length + 1)).map (pieceIntG bp sl of z)).sum
def econjG (bp sl of : List K) (y : K) : K :=
  y * einvG bp sl of y - epotG bp sl of (einvG bp sl of y)
end Generic
abbrev Edge := ℕ × ℕ × List ℚ × List ℚ × List ℚ × ℚ
abbrev Comm := ℕ × ℕ × ℚ
abbrev Inp := ℕ × List Edge × List Comm × ℚ
def Edge.tl (e : Edge) : ℕ := e.1
def Edge.hd (e : Edge) : ℕ := e.2.1
def Edge.bp (e : Edge) : List ℚ := e.2.2.1
def Edge.sl (e : Edge) : List ℚ := e.2.2.2.1
def Edge.of (e : Edge) : List ℚ := e.2.2.2.2.1
def Edge.g (e : Edge) : ℚ := e.2.2.2.2.2
def Comm.src (c : Comm) : ℕ := c.1
def Comm.snk (c : Comm) : ℕ := c.2.1
def Comm.dem (c : Comm) : ℚ := c.2.2
def Inp.nV (I : Inp) : ℕ := I.1
def Inp.E (I : Inp) : List Edge := I.2.1
def Inp.C (I : Inp) : List Comm := I.2.2.1
def Inp.B (I : Inp) : ℚ := I.2.2.2
def Inp.nE (I : Inp) : ℕ := I.E.length
def Inp.edge (I : Inp) (k : ℕ) : Edge := I.E.getD k default
def Inp.dim (I : Inp) : ℕ := I.nE + 2
def ecost (e : Edge) (z : ℚ) : ℚ := ecostG e.bp e.sl e.of z
def einv (e : Edge) (y : ℚ) : ℚ := einvG e.bp e.sl e.of y
def epot (e : Edge) (z : ℚ) : ℚ := epotG e.bp e.sl e.of z
def econj (e : Edge) (y : ℚ) : ℚ := econjG e.bp e.sl e.of y
def toInp (D : CarbonPricingTraffic.RatNetwork) (B : ℚ) : Inp :=
  (D.nV,
   List.ofFn (fun e : Fin D.nE => (((D.tail e : ℕ), (D.head e : ℕ), List.ofFn (D.bp e),
      List.ofFn (D.slope e), List.ofFn (D.offset e), D.ext e) : Edge)),
   List.ofFn (fun i : Fin D.nI => (((D.src i : ℕ), (D.snk i : ℕ), D.dem i) : Comm)),
   B)
def getV (v : List ℚ) (i : ℕ) : ℚ := v.getD i 0
def getE (M : List (List ℚ)) (i j : ℕ) : ℚ := (M.getD i []).getD j 0
def mkV (n : ℕ) (g : ℕ → ℚ) : List ℚ := (List.range n).map g
def mk (n : ℕ) (g : ℕ → ℕ → ℚ) : List (List ℚ) := (List.range n).map fun i => (List.range n).map (g i)
def optMin : Option ℚ → Option ℚ → Option ℚ
  | none, b => b
  | some a, none => some a
  | some a, some b => some (min a b)
def relax (E : List Edge) (w : List ℚ) (dist : List (Option ℚ)) (v : ℕ) : Option ℚ :=
  (List.range E.length).foldl (fun best k =>
    if (E.getD k default).hd = v then
      optMin best ((dist.getD (E.getD k default).tl none).map (fun a => a + w.getD k 0))
    else best) (dist.getD v none)
def bfStep (E : List Edge) (w : List ℚ) (dist : List (Option ℚ)) : List (Option ℚ) :=
  (List.range dist.length).map (relax E w dist)
def bfInit (nV s : ℕ) : List (Option ℚ) :=
  (List.range nV).map (fun v => if v = s then some 0 else none)
def bfRound (nV : ℕ) (E : List Edge) (w : List ℚ) (s k : ℕ) : List (Option ℚ) :=
  (bfStep E w)^[k] (bfInit nV s)
def backStep (nV : ℕ) (E : List Edge) (w : List ℚ) (s : ℕ) (st : ℕ × ℕ × List ℕ) :
    ℕ × ℕ × List ℕ :=
  if st.1 = 0 then st else
  if (bfRound nV E w s (st.1 - 1)).getD st.2.1 none = (bfRound nV E w s st.1).getD st.2.1 none then
    (st.1 - 1, st.2.1, st.2.2)
  else
    match (List.range E.length).find? (fun k =>
        decide ((E.getD k default).hd = st.2.1) &&
        decide (((bfRound nV E w s (st.1 - 1)).getD (E.getD k default).tl none).map
          (fun a => a + w.getD k 0) = (bfRound nV E w s st.1).getD st.2.1 none)) with
    | some k => (st.1 - 1, (E.getD k default).tl, k :: st.2.2)
    | none => (st.1 - 1, st.2.1, st.2.2)
def walkTo (nV : ℕ) (E : List Edge) (w : List ℚ) (s t : ℕ) : List ℕ :=
  ((backStep nV E w s)^[nV] (nV, t, [])).2.2
def distTo (nV : ℕ) (E : List Edge) (w : List ℚ) (s t : ℕ) : ℚ :=
  ((bfRound nV E w s nV).getD t none).getD 0
def wvec (I : Inp) (y : List ℚ) (μ : ℚ) : List ℚ :=
  mkV I.nE (fun k => getV y k + μ * (I.edge k).g)
def dualVal (I : Inp) (y : List ℚ) (μ : ℚ) : ℚ :=
  (I.C.map (fun c => c.dem * distTo I.nV I.E (wvec I y μ) c.src c.snk)).sum - μ * I.B -
    ((List.range I.nE).map (fun k => econj (I.edge k) (getV y k))).sum
def supgrad (I : Inp) (y : List ℚ) (μ : ℚ) : List ℚ :=
  mkV I.nE (fun k =>
      (I.C.map (fun c => c.dem * ((walkTo I.nV I.E (wvec I y μ) c.src c.snk).count k : ℚ))).sum -
        einv (I.edge k) (getV y k)) ++
    [(I.C.map (fun c => c.dem *
        ((walkTo I.nV I.E (wvec I y μ) c.src c.snk).map (fun k => (I.edge k).g)).sum)).sum - I.B]
def dsum (I : Inp) : ℚ := (I.C.map Comm.dem).sum
def cY (I : Inp) : ℚ := (I.E.map (fun e => ecost e (dsum I))).foldl max 0 + 1
def cQ (I : Inp) : ℕ := (I.E.map (fun e => e.g.den)).prod
def cM (I : Inp) : ℚ := (cQ I : ℚ) * (I.E.map (fun e => ecost e (dsum I))).sum + 1
def chmin (I : Inp) : ℚ := -((I.E.map (fun e => econj e (cY I))).sum + cM I * |I.B|)
def chmax (I : Inp) : ℚ :=
  dsum I * ((I.nE : ℚ) * cY I + cM I * (I.E.map (fun e => |e.g|)).sum) + 1
def crad (I : Inp) : ℚ := min (cY I) (cM I) / 2
def cTlow (I : Inp) : ℚ := chmin I - 2 * crad I
def ca0 (I : Inp) : List ℚ := List.replicate I.nE (cY I / 2) ++ [cM I / 2, chmin I - crad I]
def cR (I : Inp) : ℕ := (⌈(I.nE : ℚ) * cY I + cM I + (chmax I - cTlow I) + 1⌉).toNat
def cm0 (I : Inp) : ℚ := (I.E.flatMap Edge.sl).foldl min 1
def sIn (I : Inp) : ℕ :=
  ((I.E.flatMap (fun e => e.bp ++ e.sl ++ e.of ++ [e.g]) ++ I.C.map Comm.dem ++ [I.B]).map
    (fun q => q.num.natAbs.size + q.den.size)).sum
def vB (I : Inp) : ℕ := 4 * (I.C.length * I.nE + I.C.length * I.nV + I.nE + 2)
def deltaBits (I : Inp) : ℕ :=
  (I.C.length + 1) * (2 * ((vB I + 1) ^ 2 + (vB I + 1) * (4 * sIn I + 8) + 1))
def cDelta (I : Inp) : ℕ := 2 ^ deltaBits I
def cj (I : Inp) : ℕ :=
  Nat.size (⌈32 * (cR I : ℚ) ^ 2 * (cDelta I : ℚ) ^ 4 / (crad I * cm0 I) +
    8 * (cR I : ℚ) ^ 2 / crad I⌉).toNat + 1
def cN (I : Inp) : ℕ := 4 * I.dim ^ 2 * cj I
def cp (I : Inp) : ℕ := 5 * cN I
def cW (I : Inp) : ℕ := (⌈((ca0 I).map (fun v => |v|)).sum⌉).toNat + cR I ^ 2 * 2 ^ cN I + 1
def unitVec (n i : ℕ) (s : ℚ) : List ℚ := mkV n (fun j => if j = i then s else 0)
def oracle (I : Inp) (z : List ℚ) : Option (List ℚ) :=
  match (List.range I.nE).find? (fun k => decide (getV z k < 0)) with
  | some k => some (unitVec I.dim k (-1))
  | none =>
    match (List.range I.nE).find? (fun k => decide (cY I < getV z k)) with
    | some k => some (unitVec I.dim k 1)
    | none =>
      if getV z I.nE < 0 then some (unitVec I.dim I.nE (-1))
      else if cM I < getV z I.nE then some (unitVec I.dim I.nE 1)
      else if getV z (I.nE + 1) < cTlow I then some (unitVec I.dim (I.nE + 1) (-1))
      else if dualVal I (z.take I.nE) (getV z I.nE) < getV z (I.nE + 1) then
        some ((supgrad I (z.take I.nE) (getV z I.nE)).map (fun v => -v) ++ [1])
      else none
def dyRound (P : ℕ) (v : ℚ) : ℚ := (⌊v * 2 ^ P⌋ : ℚ) / 2 ^ P
def sqrtStep (n t m : ℕ) : ℕ := if (2 * t + 1) ^ 2 ≤ n / 2 ^ (2 * m) then 2 * t + 1 else 2 * t
def sqrtR (n M : ℕ) : ℕ := (List.range M).reverse.foldl (fun t m => sqrtStep n t m) 0
def sqrtFloor (P : ℕ) (v : ℚ) : ℚ :=
  (sqrtR (⌊v * 4 ^ P⌋).toNat (⌊v * 4 ^ P⌋).toNat.size : ℚ) / 2 ^ P
def clampQ (W : ℕ) (v : ℚ) : ℚ := max (-(W : ℚ)) (min (W : ℚ) v)
def mulV (n : ℕ) (A : List (List ℚ)) (a : List ℚ) : List ℚ :=
  mkV n (fun i => ((List.range n).map (fun j => getE A i j * getV a j)).sum)
def quadV (n : ℕ) (A : List (List ℚ)) (a : List ℚ) : ℚ :=
  ((List.range n).map (fun i => getV a i * getV (mulV n A a) i)).sum
def ellStep (n p W : ℕ) (x : List ℚ) (A : List (List ℚ)) (a : List ℚ) :
    List ℚ × List (List ℚ) :=
  (mkV n (fun i => clampQ W (dyRound (p + 1)
      (getV x i + (if 0 ≤ getV (mulV n A a) i then 1 else -1) *
        sqrtFloor (p + 2) (getV (mulV n A a) i ^ 2 / quadV n A a) / ((n : ℚ) + 1)))),
   mk n (fun i j => clampQ W (dyRound (p + 1)
      ((2 * (n : ℚ) ^ 2 + 3) / (2 * (n : ℚ) ^ 2) *
        (getE A i j - 2 / ((n : ℚ) + 1) *
          (getV (mulV n A a) i * getV (mulV n A a) j) / quadV n A a)))))
abbrev EState := List ℚ × List (List ℚ) × Option (List ℚ)
def cutOf (n : ℕ) (o : Option (List ℚ)) : List ℚ :=
  o.elim (unitVec n (n - 1) 1) (fun d => d.map (fun v => -v))
def bestUpd (n : ℕ) (o : Option (List ℚ)) (z : List ℚ) (best : Option (List ℚ)) :
    Option (List ℚ) :=
  if o.isSome then best else
    match best with
    | none => some z
    | some b => if getV b (n - 1) < getV z (n - 1) then some z else some b
def ellIterG (n p W : ℕ) (orc : List ℚ → Option (List ℚ)) (s : EState) : EState :=
  ((ellStep n p W s.1 s.2.1 (cutOf n (orc s.1))).1,
   (ellStep n p W s.1 s.2.1 (cutOf n (orc s.1))).2,
   bestUpd n (orc s.1) s.1 s.2.2)
def initStateG (n R : ℕ) (a0 : List ℚ) : EState :=
  (a0, mk n (fun i j => if i = j then (R : ℚ) ^ 2 else 0), none)
def ellRunG (n p N W R : ℕ) (a0 : List ℚ) (orc : List ℚ → Option (List ℚ)) : List ℚ :=
  (((ellIterG n p W orc)^[N] (initStateG n R a0)).2.2).getD a0
def ellRun (I : Inp) : List ℚ :=
  ellRunG I.dim (cp I) (cN I) (cW I) (cR I) (ca0 I) (oracle I)
def loadsHat (I : Inp) : List ℚ :=
  mkV I.nE (fun k => ProperEqExtensive.PPADRed.ratRound (einv (I.edge k) (getV (ellRun I) k))
    (cDelta I))
noncomputable def fopt : List (List ℚ × ℚ) × List ℚ → ℕ × List ℚ :=
  Classical.choose IntConeFPT.lp_oracle_toolkit
def nVar (I : Inp) : ℕ := 1 + I.C.length * I.nV
def pvar (I : Inp) (i v : ℕ) : ℕ := 1 + i * I.nV + v
def lpRows (I : Inp) (ℓ : List ℚ) : List (List ℚ × ℚ) :=
  [(mkV (nVar I) (fun j => if j = 0 then -1 else 0), 0)] ++
  ((List.range I.C.length).flatMap (fun i => (List.range I.nE).map (fun k =>
    (mkV (nVar I) (fun j =>
      (if j = pvar I i (I.edge k).hd then 1 else 0) - (if j = pvar I i (I.edge k).tl then 1 else 0) -
        (if j = 0 then (I.edge k).g else 0)),
     ecost (I.edge k) (getV ℓ k))))) ++
  ((List.range I.C.length).flatMap (fun i =>
    [(mkV (nVar I) (fun j => if j = pvar I i (I.C.getD i default).src then 1 else 0), 0),
     (mkV (nVar I) (fun j => if j = pvar I i (I.C.getD i default).src then -1 else 0), 0)])) ++
  [(mkV (nVar I) (fun j =>
      (if j = 0 then I.B else 0) -
        ((List.range I.C.length).map (fun i =>
          if j = pvar I i (I.C.getD i default).snk then (I.C.getD i default).dem else 0)).sum),
    -((List.range I.nE).map (fun k => ecost (I.edge k) (getV ℓ k) * getV ℓ k)).sum)]
def lpObj (I : Inp) : List ℚ := mkV (nVar I) (fun j => if j = 0 then -1 else 0)
noncomputable def lpLambda (I : Inp) (ℓ : List ℚ) : ℚ := getV (fopt (lpRows I ℓ, lpObj I)).2 0
noncomputable def core0 (I : Inp) : ℚ := lpLambda I (loadsHat I)
def vertsOf (I : Inp) : List ℕ :=
  I.E.flatMap (fun e => [e.tl, e.hd]) ++ I.C.flatMap (fun c => [c.src, c.snk])
def cid (I : Inp) (v : ℕ) : ℕ := (vertsOf I).idxOf v
def compress (I : Inp) : Inp :=
  ((vertsOf I).length,
   I.E.map (fun e => ((cid I e.tl, cid I e.hd, e.2.2) : Edge)),
   I.C.map (fun c => ((cid I c.src, cid I c.snk, c.2.2) : Comm)),
   I.B)
noncomputable def core (I : Inp) : ℚ := core0 (compress I)
abbrev encEdge : Edge ↪ List Bool :=
  encPair encNat (encPair encNat (encPair (encList Encoding.encRat) (encPair (encList Encoding.encRat)
    (encPair (encList Encoding.encRat) Encoding.encRat))))
abbrev encComm : Comm ↪ List Bool := encPair encNat (encPair encNat Encoding.encRat)
abbrev encInp : Inp ↪ List Bool :=
  encPair encUnary (encPair (encList encEdge) (encPair (encList encComm) Encoding.encRat))
abbrev encInpB : Inp ↪ List Bool :=
  encPair encNat (encPair (encList encEdge) (encPair (encList encComm) Encoding.encRat))
end CPT2

namespace CPT2
open CarbonPricingTraffic Matrix
noncomputable def toVec (n : ℕ) (z : List ℚ) : Fin n → ℝ := fun i => ((getV z i : ℚ) : ℝ)
variable (N : PANetwork)
noncomputable def bpL (e : Fin N.nE) : List ℝ := List.ofFn (N.bp e)
noncomputable def slL (e : Fin N.nE) : List ℝ := List.ofFn (N.slope e)
noncomputable def ofL (e : Fin N.nE) : List ℝ := List.ofFn (N.offset e)
noncomputable def cinv (e : Fin N.nE) (y : ℝ) : ℝ := einvG (bpL N e) (slL N e) (ofL N e) y
noncomputable def pot (e : Fin N.nE) (z : ℝ) : ℝ := epotG (bpL N e) (slL N e) (ofL N e) z
noncomputable def conj (e : Fin N.nE) (y : ℝ) : ℝ := econjG (bpL N e) (slL N e) (ofL N e) y
noncomputable def Dm (w : Fin N.nE → ℝ) (i : Fin N.nI) : ℝ :=
  ⨅ p : N.SPath i, (p.1.map w).sum
noncomputable def hR (B : ℝ) (y : Fin N.nE → ℝ) (μ : ℝ) : ℝ :=
  ∑ i, N.dem i * Dm N (fun e => y e + μ * N.ext e) i - μ * B - ∑ e, conj N e (y e)
def yI (e : Fin N.nE) : Fin (N.nE + 2) := Fin.castAdd 2 e
def muI : Fin (N.nE + 2) := ⟨N.nE, by omega⟩
def tI : Fin (N.nE + 2) := ⟨N.nE + 1, by omega⟩
def Kset (B Y M Tlow : ℝ) : Set (Fin (N.nE + 2) → ℝ) :=
  {z | (∀ e, 0 ≤ z (yI N e) ∧ z (yI N e) ≤ Y) ∧ 0 ≤ z (muI N) ∧ z (muI N) ≤ M ∧
    Tlow ≤ z (tI N) ∧ z (tI N) ≤ hR N B (fun e => z (yI N e)) (z (muI N))}
def KD (D : RatNetwork) (B : ℚ) : Set (Fin (D.toPANetwork.nE + 2) → ℝ) :=
  Kset D.toPANetwork (B : ℝ) (cY (toInp D B) : ℝ) (cM (toInp D B) : ℝ) (cTlow (toInp D B) : ℝ)
end CPT2


