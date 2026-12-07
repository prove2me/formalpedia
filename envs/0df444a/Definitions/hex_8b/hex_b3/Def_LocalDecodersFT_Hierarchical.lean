-- Prove2me | Definitions.hex_8b.hex_b3.Def_LocalDecodersFT_Hierarchical
-- name    : LocalDecodersFT_Hierarchical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:27.499748+00:00
-- url     : https://prove2.me/theorems/8bb39f48-6489-5991-8646-3e59bb44bb6f
-- title:
--   The hierarchical (constant-density) repetition- and toric-code streaming decoders (Algorithms 7-12)
-- statement:
--   Slice $k<K$ is the coarse lattice $\Lambda_k=\mathbb Z/(L/n^k)$ (repetition code) or $(\mathbb Z/(L/n^k))^2$ (toric code). The parent of $r=nR+a$ is $\pi_k(r)=R$, with child label $a$. Slice $k$ fires only at times $t\in n^k\mathbb Z$. A firing runs the base streaming defect and message sectors on $\Lambda_k$: timers have the fixed range $t_0$, and the top slice is untimed. The inputs are the detector events on slice $0$. On a slice $k>0$ there is one $(\mathrm{up},0)$ candidate when the arrival parity $\rho_k$ is odd; $\rho_k$ is then reset.
--
--   A defect promoted from slice $k$ at time $t$ arrives at its parent during the update from $t+n^{k+1}$. On arrival it toggles the child-to-parent bit $e_{k+1,a}$ and $\rho_{k+1}$. Each slice clock advances at its own firings. The microscopic correction expands every same-slice bit into the straight string between neighbouring coarse sites, and every child-to-parent bit into a fixed shortest string. The coarse site $r$ of slice $k$ sits at $n^kr+\lfloor n^k/2\rfloor$. Defects in any slice, odd arrival parities and promotion records still in flight all count as remaining defects.
--
--   **Formalization Note** The toric child-to-parent string runs horizontally along the child's row and then vertically, ties going toward $+x$ (a fixed translation-invariant convention, as the paper allows). The label type is `Fin (n+1)`, of which only the labels $0,\dots,n-1$ are used.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Sections 7.1-7.2, Algorithms 7-12, pp. 77-88

import Mathlib
import Definitions.hex_6d.hex_1f.Def_LocalDecodersFT_Streaming

/-!
The hierarchical (constant-resource-density) streaming decoders of Selub, Bhardwaj, Lake
(arXiv:2609.11457v2, Sections 7.1-7.2, Algorithms 7-12, pp. 77-88).

Slice `k < K` is the coarse lattice `Λ_k = ℤ/(L/n^k)ℤ` (repetition code) or `(ℤ/(L/n^k)ℤ)²`
(toric code), its sites represented by `r ∈ {0, …, L/n^k − 1}` (resp. pairs); the parent of `r` is
`π_k(r) = ⌊r/n⌋` (componentwise) and its child label is `r mod n`. Slice `k` fires only at times
`t ∈ n^k ℤ`; on a firing it runs the defect and message sectors of the base streaming rule on `Λ_k`
(timers of fixed range `t₀`, the top slice untimed) with inputs: detector events (slice `0`) or
one `(up, 0)` candidate when the arrival parity `ρ_k` is odd (slices `k > 0`, then `ρ_k` is reset).
A defect promoted from slice `k` at time `t` arrives at its parent as a record `(up, a, 0)` during
the update from `t + n^{k+1}` to `t + n^{k+1} + 1`, toggling the child-to-parent bit `e_{k+1,a}`
and `ρ_{k+1}`. Each slice has its own clock, incremented at its firings. The microscopic correction
expands every same-slice and child-to-parent bit into a fixed correction string.
-/

namespace LocalDecodersFT

/-- `L / n^k`, the linear size of slice `k`. -/
def sliceSize (L n k : ℕ) : ℕ := L / n ^ k

/-- The state of a hierarchical decoder with coarse sites `V`, child labels `C` and message
channels `Mc`: the slice data (defects, timers, same-slice corrections on coarse edges
`V × Fin 2`, messages and timers), the child-to-parent bits `e_{k,a}`, the arrival parities `ρ_k`,
the slice clocks, the in-flight promotion records (keyed by the update time at which they are
taken in, toggled mod 2), and the current time. -/
structure HState (V C Mc : Type) where
  sl : SState V (V × Fin 2) Mc
  ec : ℕ → V → C → ZMod 2
  ρ : ℕ → V → Bool
  clk : ℕ → ℕ
  pend : ℤ → ℕ → V → C → Bool
  now : ℤ

/-- Data of a hierarchy: the coarse sites of slice `k`, neighbours, parent and child label, the
microscopic geometry, the base streaming sectors on a coarse slice, and the microscopic
expansions of the coarse correction bits. -/
structure HData where
  V : Type
  C : Type
  Mc : Type
  [decV : DecidableEq V]
  [decC : DecidableEq C]
  [fC : Fintype C]
  [fMc : Fintype Mc]
  /-- The microscopic geometry (ring or torus). -/
  micro : Geometry
  /-- The coarse geometry of slice `k`. -/
  slice : ℕ → Geometry
  hV : ∀ k, (slice k).V = V
  hQ : ∀ k, (slice k).Q = (V × Fin 2)
  parent : V → V
  label : V → C
  /-- The microscopic site of a slice-`0` coarse site. -/
  toMicro0 : V → micro.V
  /-- Microscopic position of a coarse site of slice `k`. -/
  pos : ℕ → V → Z2
  /-- Microscopic string of the same-slice correction bit `(k, edge)`. -/
  sameStr : ℕ → V × Fin 2 → Finset micro.Q
  /-- Microscopic string of the child-to-parent bit `e_{k,a}(r)`. -/
  childStr : ℕ → V → C → Finset micro.Q
  /-- The defect sector (Algorithms 8, 11) on slice `k` with `Kv` slices of a one-slice view,
  timers `t₀`, clock value, inputs. -/
  dstep : ℕ → ℕ → ℕ → (V → Bool) → SState V (V × Fin 2) Mc → SState V (V × Fin 2) Mc
  /-- Candidate multisets of the defect sector. -/
  cands : ℕ → ℕ → ℕ → (V → Bool) → SState V (V × Fin 2) Mc → ℕ → V → Multiset ℕ
  /-- The message sector (Algorithms 9, 12). -/
  mstep : ℕ → ℕ → ℕ → SState V (V × Fin 2) Mc → SState V (V × Fin 2) Mc →
    SState V (V × Fin 2) Mc
  /-- Valid coarse sites of slice `k`. -/
  sites : ℕ → Finset V

attribute [instance] HData.decV HData.decC HData.fC HData.fMc

namespace HData

variable (H : HData) (n : ℕ)

/-- The one-slice view of slice `k`: slice `0` of the view is slice `k` of the hierarchy. -/
def view (st : SState H.V (H.V × Fin 2) H.Mc) (k : ℕ) : SState H.V (H.V × Fin 2) H.Mc where
  s j v := if j = 0 then st.s k v else false
  τ j v := if j = 0 then st.τ k v else 0
  e j qb := if j = 0 then st.e k qb else 0
  m j ch v := if j = 0 then st.m k ch v else false
  θ j ch v := if j = 0 then st.θ k ch v else 0

open Classical in
/-- One update of the hierarchical decoder from time `t` to `t + 1` with detector events `φ`
(Algorithms 7-9, 10-12): intake of arriving promotion records; on every firing slice the defect
sector (inputs: detector events on slice `0`, an `(up, 0)` candidate for odd `ρ_k` on slices
`k > 0`) with promotions of expiring timed defects scheduled to arrive at the parent after
`n^{k+1}` steps; then the message sector; the slice clock advances. -/
noncomputable def step (K : ℕ) (t : ℤ) (φ : H.micro.V → Bool) (hs : HState H.V H.C H.Mc) :
    HState H.V H.C H.Mc :=
  -- intake
  let ec1 : ℕ → H.V → H.C → ZMod 2 := fun k y a =>
    hs.ec k y a + if 1 ≤ k ∧ hs.pend t k y a = true then 1 else 0
  let ρ1 : ℕ → H.V → Bool := fun k y =>
    xor (hs.ρ k y) (decide (Odd ((Finset.univ.filter fun a => 1 ≤ k ∧ hs.pend t k y a = true).card)))
  let fires : ℕ → Prop := fun k => k < K ∧ ((n ^ k : ℕ) : ℤ) ∣ t
  let Kv : ℕ → ℕ := fun k => if k + 1 < K then 2 else 1
  let input : ℕ → H.V → Bool := fun k v =>
    if k = 0 then φ (H.toMicro0 v) else ρ1 k v
  let vw : ℕ → SState H.V (H.V × Fin 2) H.Mc := fun k => H.view hs.sl k
  let dk : ℕ → SState H.V (H.V × Fin 2) H.Mc := fun k =>
    H.dstep k (Kv k) (hs.clk k) (input k) (vw k)
  let mk : ℕ → SState H.V (H.V × Fin 2) H.Mc := fun k => H.mstep k (Kv k) (hs.clk k) (vw k) (dk k)
  let promoted : ℕ → H.V → Prop := fun k v =>
    fires k ∧ k + 1 < K ∧ 0 < Multiset.card (H.cands k (Kv k) (hs.clk k) (input k) (vw k) 1 v)
  { sl :=
      { s := fun k v => if fires k then (mk k).s 0 v else hs.sl.s k v
        τ := fun k v => if fires k then (mk k).τ 0 v else hs.sl.τ k v
        e := fun k qb => if fires k then (mk k).e 0 qb else hs.sl.e k qb
        m := fun k ch v => if fires k then (mk k).m 0 ch v else hs.sl.m k ch v
        θ := fun k ch v => if fires k then (mk k).θ 0 ch v else hs.sl.θ k ch v }
    ec := ec1
    ρ := fun k y => if fires k ∧ 1 ≤ k then false else ρ1 k y
    clk := fun k => if fires k then hs.clk k + 1 else hs.clk k
    pend := fun t' k y a => xor (hs.pend t' k y a)
      (decide (1 ≤ k ∧ t' = t + ((n ^ k : ℕ) : ℤ) ∧
        Odd ((H.sites (k - 1)).filter fun v =>
          promoted (k - 1) v ∧ H.parent v = y ∧ H.label v = a).card))
    now := t + 1 }

/-- The initial (time `−1`) state: all variables zero. -/
def init : HState H.V H.C H.Mc :=
  ⟨SState.zero _ _ _, fun _ _ _ => 0, fun _ _ => false, fun _ => 0, fun _ _ _ _ => false, -1⟩

open Classical in
/-- The microscopic data correction: every same-slice and child-to-parent bit of slices `k < K`
expanded into its fixed microscopic correction string, summed mod 2. -/
noncomputable def microCorr (K : ℕ) (hs : HState H.V H.C H.Mc) : H.micro.Q → ZMod 2 := fun qb =>
  ∑ k ∈ Finset.range K, ∑ v ∈ H.sites k,
    ((∑ d : Fin 2, if qb ∈ H.sameStr k (v, d) then hs.sl.e k (v, d) else 0) +
      ∑ a : H.C, if 1 ≤ k ∧ qb ∈ H.childStr k v a then hs.ec k v a else 0)

/-- A defect remains: a defect in some slice, an odd arrival parity, or a promotion record still
in flight. -/
def HasDefect (K : ℕ) (hs : HState H.V H.C H.Mc) : Prop :=
  (∃ k < K, ∃ v ∈ H.sites k, hs.sl.s k v = true ∨ hs.ρ k v = true) ∨
    ∃ t' ≥ hs.now, ∃ k < K, ∃ v ∈ H.sites k, ∃ a, hs.pend t' k v a = true

/-- The hierarchical decoder as an abstract decoder family on the microscopic geometry. -/
noncomputable def toD : DFamily where
  G := H.micro
  S := HState H.V H.C H.Mc
  init _ := H.init
  step K t φ hs := HData.step H n K t φ hs
  hasDefect K hs := H.HasDefect K hs
  corr K hs := H.microCorr K hs
  active K hs hs' :=
    {z | ∃ k < K, ∃ v ∈ H.sites k, z = H.pos k v ∧
      (hs.sl.s k v = true ∨ ∃ ch, hs.sl.m k ch v = true)} ∪
    {z | ∃ qb, z = H.micro.qpos qb ∧ H.microCorr K hs' qb ≠ H.microCorr K hs qb}

end HData

/-! ### The two hierarchies -/

/-- Microscopic string between check sites `a` and `b` of the ring `ℤ_L` (the shorter of the two
strings; ties broken toward `+x`): moving a defect from the right end to the left end flips the
qubits strictly right of the left end up to the right end. -/
noncomputable def ringString (L : ℕ) (a b : ℤ) : Finset ℤ :=
  let d : ℕ := ((b - a) % (L : ℤ)).toNat
  if 2 * d ≤ L then (Finset.Icc 1 (d : ℤ)).image fun j => (a + j) % L
  else (Finset.Icc 1 ((L : ℤ) - d)).image fun j => (b + j) % L

/-- Microscopic position of the coarse repetition site `x ∈ Λ_k`: `n^k x + ⌊n^k/2⌋` (p. 78). -/
def repMicro (n k x : ℕ) : ℤ := (n ^ k * x + n ^ k / 2 : ℕ)

/-- The coarse slice-`k` geometry of the repetition hierarchy: sites `{0, …, L/n^k − 1}`. -/
@[reducible] noncomputable def repSliceGeom (L n k : ℕ) : Geometry where
  V := ℕ
  Q := ℕ × Fin 2
  sites := Finset.range (sliceSize L n k)
  qubits := (Finset.range (sliceSize L n k)) ×ˢ {0}
  chk _ := ∅
  xgens := ∅
  vpos v := (repMicro n k v, 0)
  qpos qb := (repMicro n k qb.1, 0)
  pdist a b := cyc L a.1 b.1
  nb d v := ((((v : ℤ) + d.1) % (sliceSize L n k : ℤ)).toNat)
  qX v := (v, 0)
  qY v := (v, 1)

/-- The hierarchical repetition-code decoder (Section 7.1) on a ring of length `L` with
coarse-graining factor `n`, clock period `q` and timer range `t₀`. -/
noncomputable def repHier (L n q t0 : ℕ) [NeZero L] : HData where
  V := ℕ
  C := Fin (n + 1)
  Mc := Unit
  micro := ringGeom L
  slice k := repSliceGeom L n k
  hV _ := rfl
  hQ _ := rfl
  parent v := v / n
  label v := ⟨v % n % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  toMicro0 v := (v : ZMod L)
  pos k v := (repMicro n k v, 0)
  sameStr k e := (ringString L (repMicro n k ((e.1 + sliceSize L n k - 1) % sliceSize L n k))
    (repMicro n k e.1)).image fun j : ℤ => (j : ZMod L)
  childStr k y a := (ringString L (repMicro n (k - 1) (n * y + a.val)) (repMicro n k y)).image
    fun j : ℤ => (j : ZMod L)
  dstep k Kv _ φ st := RepStream.defectStep (repSliceGeom L n k) Kv (fun _ => t0) φ st
  cands k Kv _ φ st := RepStream.cands (repSliceGeom L n k) Kv (fun _ => t0) φ st
  mstep k Kv clk old new := RepStream.msgStep (repSliceGeom L n k) Kv (fun _ => t0) (clk % q) old new
  sites k := Finset.range (sliceSize L n k)

/-- Microscopic position of the coarse toric site `r ∈ Λ_k`: `n^k r + ⌊n^k/2⌋ (x̂ + ŷ)`. -/
def torMicro (n k : ℕ) (r : ℕ × ℕ) : Z2 :=
  ((n ^ k * r.1 + n ^ k / 2 : ℕ), (n ^ k * r.2 + n ^ k / 2 : ℕ))

/-- Horizontal microscopic string on row `y` between columns `a` and `b` (shorter way, ties
toward `+x`), as `e_x` qubits of the torus. -/
noncomputable def hString (L : ℕ) (y a b : ℤ) : Finset ((ZMod L × ZMod L) × Fin 2) :=
  (ringString L a b).image fun j : ℤ => (((j : ZMod L), (y : ZMod L)), 0)

/-- Vertical microscopic string on column `x` between rows `a` and `b`, as `e_y` qubits. -/
noncomputable def vString (L : ℕ) (x a b : ℤ) : Finset ((ZMod L × ZMod L) × Fin 2) :=
  (ringString L a b).image fun j : ℤ => (((x : ZMod L), (j : ZMod L)), 1)

/-- The coarse slice-`k` geometry of the toric hierarchy. -/
@[reducible] noncomputable def torSliceGeom (L n k : ℕ) : Geometry where
  V := ℕ × ℕ
  Q := (ℕ × ℕ) × Fin 2
  sites := Finset.range (sliceSize L n k) ×ˢ Finset.range (sliceSize L n k)
  qubits := (Finset.range (sliceSize L n k) ×ˢ Finset.range (sliceSize L n k)) ×ˢ Finset.univ
  chk _ := ∅
  xgens := ∅
  vpos r := torMicro n k r
  qpos qb := torMicro n k qb.1
  pdist a b := cyc L a.1 b.1 + cyc L a.2 b.2
  nb d r := ((((r.1 : ℤ) + d.1) % (sliceSize L n k : ℤ)).toNat,
    (((r.2 : ℤ) + d.2) % (sliceSize L n k : ℤ)).toNat)
  qX r := (r, 0)
  qY r := (r, 1)

/-- The hierarchical toric-code decoder (Section 7.2) on an `L × L` torus with coarse-graining
factor `n`, clock period `q` and timer range `t₀`. The child-to-parent string runs horizontally
along the child's row to the parent's column, then vertically to the parent (a fixed
translation-invariant tie-breaking convention). -/
noncomputable def torHier (L n q t0 : ℕ) [NeZero L] : HData where
  V := ℕ × ℕ
  C := Fin (n + 1) × Fin (n + 1)
  Mc := Chan
  micro := torusGeom L
  slice k := torSliceGeom L n k
  hV _ := rfl
  hQ _ := rfl
  parent r := (r.1 / n, r.2 / n)
  label r := (⟨r.1 % n % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩,
    ⟨r.2 % n % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
  toMicro0 r := ((r.1 : ZMod L), (r.2 : ZMod L))
  pos k r := torMicro n k r
  sameStr k e :=
    let s := sliceSize L n k
    let p := torMicro n k e.1
    if e.2 = 0 then hString L p.2 (torMicro n k ((e.1.1 + s - 1) % s, e.1.2)).1 p.1
    else vString L p.1 (torMicro n k (e.1.1, (e.1.2 + s - 1) % s)).2 p.2
  childStr k y a :=
    let c := torMicro n (k - 1) (n * y.1 + a.1.val, n * y.2 + a.2.val)
    let p := torMicro n k y
    hString L c.2 c.1 p.1 ∪ vString L p.1 c.2 p.2
  dstep k Kv clk φ st := ToricStream.defectStep (torSliceGeom L n k) Kv (fun _ => t0) (clk % q) φ st
  cands k Kv clk φ st := ToricStream.cands (torSliceGeom L n k) Kv (fun _ => t0) (clk % q) φ st
  mstep k Kv clk old new :=
    ToricStream.msgStep (torSliceGeom L n k) Kv (fun _ => t0) (clk % q) old new
  sites k := Finset.range (sliceSize L n k) ×ˢ Finset.range (sliceSize L n k)

end LocalDecodersFT


