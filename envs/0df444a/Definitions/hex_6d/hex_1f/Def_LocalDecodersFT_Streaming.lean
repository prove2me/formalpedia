-- Prove2me | Definitions.hex_6d.hex_1f.Def_LocalDecodersFT_Streaming
-- name    : LocalDecodersFT_Streaming
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:26.210731+00:00
-- url     : https://prove2.me/theorems/6d1f4037-46fd-55ae-b07a-695e3f1cc8db
-- title:
--   The four streaming decoders, phenomenological noise, transversal readout, logical failure and $k_L$
-- statement:
--   **Geometries.** The four geometries are the ring $\mathbb Z_L$ (repetition code), the open chain of $L$ qubits, the $L\times L$ torus (toric code, plaquette $X$-generators) and the unrotated $L\times L$ surface-code patch.
--
--   **Streaming decoders** (Algorithms 3-6). $K$ slices of the code-capacity decoder are stacked. In slices $k<K-1$, defects carry timers with thresholds $t_k=t_0n^k$, and messages carry timers. Slice $K-1$ (the back wall) is untimed. The detector events $\varphi(\cdot,t+1)$ enter slice $0$ as candidates with timer $0$. A defect whose incremented timer reaches $t_k$ is promoted to slice $k+1$ with timer $0$ and does not move in that step. Otherwise it moves or stays by the base rule, carrying its incremented timer. Candidates at a site resolve by parity, and the surviving timer is the minimum. Messages are rewritten from candidate timers: defect sources, persistence and growth, all below $t_k-1$. The minimum timer is kept. The clock is $c(t)=t\bmod q$; toric messages grow at $c\in\{0,1\}$ and defects move at $c=0$. The open-boundary versions perform the splitting step at $t\in q_s\mathbb Z$ before the update.
--
--   **Noise and readout.** A data fault on qubit $e$ at time $t$ flips it between rounds $t-1$ and $t$. A measurement fault at $(v,t)$ flips the outcome $\tilde s_t(v)$. The detector events are $\varphi(v,t)=\tilde s_t(v)\oplus\tilde s_{t-1}(v)$ with $\tilde s_{-1}=0$. At time $T$ a noiseless transversal readout supplies $s(E_T)$ in place of $\tilde s_T$. Then $\lceil c_rL\rceil$ cleanout steps follow with zero input. **Logical failure by time $T$** means that some slice still holds a defect, or that the residual (data correction $\oplus$ accumulated error $E_T$) is not an $X$-type stabilizer.
--
--   **Cutoff level $k_L$** (Section 6.5). This is the smallest $k$ such that some spacetime history consisting of a single cluster of diameter at most $w_k$, run alone on the decoder with $k+1$ slices, is *bad*. Bad means that a defect remains after cleanout, or that the spatial projection of its activity region contains the support of a non-trivial $X$-logical.
--
--   **Formalization Note** The noise is encoded by its $X$ part, since only $X$ errors affect $Z$ readout. The geometries and the formal reading of $k_L$ are readings of the text. A decoder family is packaged abstractly (`DFamily`), and the hierarchical decoders of Section 7 use the same failure event and $k_L$.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Sections 6.1-6.5, Algorithms 3-6, pp. 47-58

import Mathlib
import Definitions.hex_96.hex_65.Def_LocalDecodersFT_Basic
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

/-!
The four translation-invariant streaming decoders of Selub, Bhardwaj, Lake (arXiv:2609.11457v2,
Section 6.1-6.4, Algorithms 3-6, pp. 47-58), phenomenological noise, transversal readout with
cleanout, the logical-failure event, and the cutoff level `k_L` (Section 6.5, p. 58).

* A **geometry** fixes the check sites, the qubits, the `Z`-checks, the `X`-type stabilizer
  generators and spatial positions; four instances: the ring `ℤ_L` (repetition code), the open
  chain of `L` qubits (repetition code with condensing ends), the `L × L` torus (toric code) and
  the unrotated `L × L` surface-code patch (defects condensing at `±x`).
* A streaming decoder stores `K` slices `k = 0, …, K−1`; slices `k < K−1` carry defect and message
  timers with thresholds `t_k = t₀ n^k`; slice `K−1` (the back wall) is untimed. Detector events
  `φ(·, t+1)` enter slice `0` as candidates. The clock is global, `c(t) = t mod q`; the open-boundary
  versions perform the splitting step at times `t ∈ q_s ℤ` before the update (Section 6.3).
-/

namespace LocalDecodersFT

/-- The geometry of a code for the streaming decoders. Sites outside `sites` and qubits outside
`qubits` are not part of the system; channels there are kept zero and read as trivial. -/
structure Geometry where
  V : Type
  Q : Type
  [decV : DecidableEq V]
  [decQ : DecidableEq Q]
  /-- The check sites. -/
  sites : Finset V
  /-- The qubits. -/
  qubits : Finset Q
  /-- Support of the `Z`-check at a site. -/
  chk : V → Finset Q
  /-- Supports of the `X`-type stabilizer generators. -/
  xgens : Finset (Finset Q)
  /-- Spatial positions of sites and qubits (a qubit sits at the site it is associated with). -/
  vpos : V → Z2
  qpos : Q → Z2
  /-- Spatial distance on positions (`ℓ¹`, periodic for the ring and the torus). -/
  pdist : Z2 → Z2 → ℕ
  /-- Neighbouring site in direction `d ∈ {±x̂, ±ŷ}`. -/
  nb : Z2 → V → V
  /-- The qubit flipped when a defect at `v` moves one step left (`−x̂`). -/
  qX : V → Q
  /-- The qubit flipped when a defect at `v` moves one step down (`−ŷ`) (unused for the
  repetition code). -/
  qY : V → Q

attribute [instance] Geometry.decV Geometry.decQ

namespace Geometry

variable (G : Geometry)

/-- The `Z`-syndrome of an `X`-error pattern at a site. -/
def synd (u : G.Q → ZMod 2) (v : G.V) : ZMod 2 := ∑ qb ∈ G.chk v, u qb

/-- The `X`-type stabilizer group: the `𝔽₂`-span of the generator indicators. -/
def xStab : Submodule (ZMod 2) (G.Q → ZMod 2) :=
  Submodule.span (ZMod 2)
    ((fun S : Finset G.Q => fun qb => by classical exact if qb ∈ S then (1 : ZMod 2) else 0) ''
      (G.xgens : Set (Finset G.Q)))

/-- A non-trivial `X`-type logical operator: an error pattern supported on the qubits, with
trivial syndrome on every check site, that is not an `X`-type stabilizer. -/
def IsNontrivialLogical (u : G.Q → ZMod 2) : Prop :=
  (∀ qb, u qb ≠ 0 → qb ∈ G.qubits) ∧ (∀ v ∈ G.sites, G.synd u v = 0) ∧ u ∉ G.xStab

end Geometry

/-- The splitting map of an open-boundary geometry (Sections 4.3, 5.3, 6.3): after the split,
the defect at `w` comes from `defSrc w`, the message at `w` from `msgSrc w` (copies at the
central cut), and the defect at `v` is translated by flipping the qubit `flip v` (defects
translated out of the system condense). -/
structure SplitData (G : Geometry) where
  defSrc : G.V → Option G.V
  msgSrc : G.V → Option G.V
  flip : G.V → G.Q

/-! ### The four geometries -/

/-- Periodic `ℓ¹` distance on `ℤ_L` for integer coordinates. -/
def cyc (L : ℕ) (a b : ℤ) : ℕ := (((a - b : ℤ) : ZMod L).valMinAbs).natAbs

/-- The ring `ℤ_L` for the repetition code (Section 6.1 on a finite periodic system): check
`Z_i Z_{i+1}` at site `i`, qubit `i` sits at site `i`, no `X`-type stabilizers. -/
@[reducible] def ringGeom (L : ℕ) [NeZero L] : Geometry where
  V := ZMod L
  Q := ZMod L
  sites := Finset.univ
  qubits := Finset.univ
  chk v := {v, v + 1}
  xgens := ∅
  vpos v := ((v.val : ℤ), 0)
  qpos v := ((v.val : ℤ), 0)
  pdist a b := cyc L a.1 b.1
  nb d v := v + (d.1 : ZMod L)
  qX v := v
  qY v := v

/-- The open chain of `L` qubits `1, …, L` with checks `Z_i Z_{i+1}` at `i = 1, …, L−1` and
condensing ends (reading of Section 4.3). -/
@[reducible] noncomputable def chainGeom (L : ℕ) : Geometry where
  V := ℤ
  Q := ℤ
  sites := Finset.Icc 1 ((L : ℤ) - 1)
  qubits := Finset.Icc 1 (L : ℤ)
  chk v := {v, v + 1}
  xgens := ∅
  vpos v := (v, 0)
  qpos v := (v, 0)
  pdist a b := z2dist a b
  nb d v := v + d.1
  qX v := v
  qY v := v

open Classical in
/-- The splitting map of the open chain (p. 32), centre `c = ⌊L/2⌋`. -/
noncomputable def chainSplit (L : ℕ) : SplitData (chainGeom L) :=
  let c : ℤ := (L : ℤ) / 2
  let S := (chainGeom L).sites
  { defSrc := fun w => if w ∈ S ∧ w ≤ c - 1 ∧ w + 1 ∈ S then some (w + 1)
      else if w ∈ S ∧ c + 2 ≤ w ∧ w - 1 ∈ S then some (w - 1) else none
    msgSrc := fun w => if w ∉ S then none else if w ≤ c - 1 then some (w + 1)
      else if w = c ∨ w = c + 1 then some w else some (w - 1)
    flip := fun v => if v ≤ c then v else v + 1 }

/-- The `L × L` torus for the toric code (Section 6.2 on a finite periodic system): qubit
`(r, 0)` is `e_x(r)` (edge from `r − x̂` to `r`), `(r, 1)` is `e_y(r)`; the check at `r` acts on
`e_x(r), e_x(r + x̂), e_y(r), e_y(r + ŷ)`; the `X`-type generators are the plaquettes. -/
@[reducible] def torusGeom (L : ℕ) [NeZero L] : Geometry where
  V := ZMod L × ZMod L
  Q := (ZMod L × ZMod L) × Fin 2
  sites := Finset.univ
  qubits := Finset.univ
  chk r := {(r, 0), (r + (1, 0), 0), (r, 1), (r + (0, 1), 1)}
  xgens := Finset.univ.image fun r : ZMod L × ZMod L =>
    {(r + (1, 0), 0), (r + (1, 1), 0), (r + (0, 1), 1), (r + (1, 1), 1)}
  vpos r := ((r.1.val : ℤ), (r.2.val : ℤ))
  qpos qb := ((qb.1.1.val : ℤ), (qb.1.2.val : ℤ))
  pdist a b := cyc L a.1 b.1 + cyc L a.2 b.2
  nb d r := r + ((d.1 : ZMod L), (d.2 : ZMod L))
  qX r := (r, 0)
  qY r := (r, 1)

/-- The unrotated `L × L` surface-code patch (reading of Sections 5.3 and 6.3): check sites
`[1, L−1] × [1, L]`, horizontal qubits `[1, L] × [1, L]`, vertical qubits `[1, L−1] × [2, L]`,
plaquette `X`-generators (truncated at the `±x` boundaries); the decoded defects condense at
`x = 0` and `x = L`. -/
@[reducible] noncomputable def surfaceGeom (L : ℕ) : Geometry :=
  let Lz : ℤ := L
  let qx : Finset ((ℤ × ℤ) × Fin 2) := ((Finset.Icc 1 Lz) ×ˢ (Finset.Icc 1 Lz)).image (·, 0)
  let qy : Finset ((ℤ × ℤ) × Fin 2) := ((Finset.Icc 1 (Lz - 1)) ×ˢ (Finset.Icc 2 Lz)).image (·, 1)
  { V := ℤ × ℤ
    Q := (ℤ × ℤ) × Fin 2
    sites := (Finset.Icc 1 (Lz - 1)) ×ˢ (Finset.Icc 1 Lz)
    qubits := qx ∪ qy
    chk := fun r => ({(r, 0), (r + (1, 0), 0), (r, 1), (r + (0, 1), 1)} : Finset _) ∩ (qx ∪ qy)
    xgens := ((Finset.Icc 0 (Lz - 1)) ×ˢ (Finset.Icc 1 (Lz - 1))).image fun r =>
      ({(r + (1, 0), 0), (r + (1, 1), 0), (r + (0, 1), 1), (r + (1, 1), 1)} : Finset _) ∩ (qx ∪ qy)
    vpos := fun r => r
    qpos := fun qb => qb.1
    pdist := z2dist
    nb := fun d r => r + d
    qX := fun r => (r, 0)
    qY := fun r => (r, 1) }

open Classical in
/-- The splitting map of the surface-code patch (p. 45): vertical cut at `x = ⌊L/2⌋`. -/
noncomputable def surfaceSplit (L : ℕ) : SplitData (surfaceGeom L) :=
  let c : ℤ := (L : ℤ) / 2
  let S := (surfaceGeom L).sites
  { defSrc := fun w => if w ∈ S ∧ w.1 ≤ c - 1 ∧ w + (1, 0) ∈ S then some (w + (1, 0))
      else if w ∈ S ∧ c + 2 ≤ w.1 ∧ w - (1, 0) ∈ S then some (w - (1, 0)) else none
    msgSrc := fun w => if w ∉ S then none else if w.1 ≤ c - 1 then some (w + (1, 0))
      else if w.1 = c ∨ w.1 = c + 1 then some w else some (w - (1, 0))
    flip := fun v => if v.1 ≤ c then (v, 0) else (v + (1, 0), 0) }

/-! ### Streaming decoder state -/

/-- The state of a streaming decoder (Sections 6.1-6.2): for every slice `k` (only `k < K` is
used) and site: the defect channel `s_k`, the defect timer `τ_k`, the correction bits `e_k` (one
per qubit), and per message channel `ch ∈ Mc` the message `m_{ch,k}` and its timer `θ_{ch,k}`.
The clock is global and not stored. -/
@[ext]
structure SState (V Q Mc : Type) where
  s : ℕ → V → Bool
  τ : ℕ → V → ℕ
  e : ℕ → Q → ZMod 2
  m : ℕ → Mc → V → Bool
  θ : ℕ → Mc → V → ℕ

/-- The all-zero state: the initial conditions `s_k(·, −1) = e_k(·, −1) = 0`, no messages. -/
def SState.zero (V Q Mc : Type) : SState V Q Mc :=
  ⟨fun _ _ => false, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => false, fun _ _ _ => 0⟩

/-- The minimum of a set of natural numbers (`0` for the empty set). -/
noncomputable def natMin (B : Set ℕ) : ℕ := sInf B

section StreamingCommon

variable (G : Geometry) {Mc : Type}

open Classical in
/-- The splitting step applied to every slice of a streaming state (Section 6.3, p. 57-58):
defects with their timers and messages with their timers are moved by the split map, and every
translated defect flips its qubit in the correction bits of its slice. -/
noncomputable def SState.split (sd : SplitData G) (st : SState G.V G.Q Mc) : SState G.V G.Q Mc where
  s k w := (sd.defSrc w).elim false (st.s k)
  τ k w := (sd.defSrc w).elim 0 (st.τ k)
  e k qb := st.e k qb + ∑ v ∈ G.sites, if st.s k v = true ∧ sd.flip v = qb then 1 else 0
  m k ch w := (sd.msgSrc w).elim false (fun v => st.m k ch v)
  θ k ch w := (sd.msgSrc w).elim 0 (fun v => st.θ k ch v)

/-- A defect present in some slice `k < K`. -/
def SState.HasDefect (K : ℕ) (st : SState G.V G.Q Mc) : Prop :=
  ∃ k < K, ∃ v ∈ G.sites, st.s k v = true

/-- The data correction: the modulo-two sum over the `K` slices of their correction bits. -/
def SState.corr (K : ℕ) (st : SState G.V G.Q Mc) : G.Q → ZMod 2 :=
  fun qb => ∑ k ∈ Finset.range K, st.e k qb

/-- Spatial positions active during a step from `st` to `st'`: sites holding a defect or a
message in some slice `k < K`, and qubits whose correction bit changes in some slice. -/
def SState.active (K : ℕ) (st st' : SState G.V G.Q Mc) : Set Z2 :=
  {z | ∃ v ∈ G.sites, z = G.vpos v ∧ ∃ k < K, st.s k v = true ∨ ∃ ch, st.m k ch v = true} ∪
    {z | ∃ qb, z = G.qpos qb ∧ ∃ k < K, st'.e k qb ≠ st.e k qb}

end StreamingCommon

/-! ### Repetition-code streaming decoder (Algorithms 3-4) -/

namespace RepStream

variable (G : Geometry) (K : ℕ) (tk : ℕ → ℕ)

/-- Message at a site, read as trivial outside the system. -/
def msg (st : SState G.V G.Q Unit) (k : ℕ) (v : G.V) : Prop := v ∈ G.sites ∧ st.m k () v = true

/-- The defect at `(k, v)` is promoted: `k < K − 1` and its incremented timer reaches `t_k`. -/
def promotes (st : SState G.V G.Q Unit) (k : ℕ) (v : G.V) : Prop :=
  st.s k v = true ∧ k + 1 < K ∧ st.τ k v + 1 = tk k

/-- The base repetition rule moves the defect at `(k, v)` left: `λ_k(v) = [m_k(v − 1) = 1]`
(Algorithm 1, lines 4-7, in slice `k`). -/
def lam (st : SState G.V G.Q Unit) (k : ℕ) (v : G.V) : Prop := msg G st k (G.nb (-1, 0) v)

/-- The defect at `(k, v)` moves left (not promoted, base rule moves it). -/
def movesL (st : SState G.V G.Q Unit) (k : ℕ) (v : G.V) : Prop :=
  st.s k v = true ∧ k < K ∧ ¬ promotes G K tk st k v ∧ lam G st k v

/-- The defect at `(k, v)` stays (not promoted, base rule keeps it). -/
def stays (st : SState G.V G.Q Unit) (k : ℕ) (v : G.V) : Prop :=
  st.s k v = true ∧ k < K ∧ ¬ promotes G K tk st k v ∧ ¬ lam G st k v

/-- The proposed timer `τ⁺ = τ + 1` carried by a moving or staying defect (no timer in the
back wall). -/
def tplus (st : SState G.V G.Q Unit) (k : ℕ) (v : G.V) : ℕ :=
  if k + 1 < K then st.τ k v + 1 else 0

open Classical in
/-- The multiset `ℛ_k(w, t+1)` of candidate timers arriving at `(k, w)` (Algorithm 3):
environmental candidates `(env, 0)` from `φ(w, t+1) = 1` in slice `0`; promoted candidates
`(up, 0)` from slice `k − 1`; moving candidates `(move, τ⁺)` from `w + 1`; the staying candidate
`(stay, τ⁺)`. -/
noncomputable def cands (φ : G.V → Bool) (st : SState G.V G.Q Unit) (k : ℕ) (w : G.V) :
    Multiset ℕ :=
  (if k = 0 ∧ φ w = true then {0} else 0) +
  (if 1 ≤ k ∧ promotes G K tk st (k - 1) w then {0} else 0) +
  (∑ v ∈ G.sites.filter (fun v => G.nb (-1, 0) v = w ∧ movesL G K tk st k v),
    ({tplus G K st k v} : Multiset ℕ)) +
  (if stays G K tk st k w then {tplus G K st k w} else 0)

open Classical in
/-- The defect sector after the update (Algorithm 3): parity resolution of candidates, the
surviving timer being the minimum candidate timer in timed slices; corrections flipped by left
moves. Message channels are untouched here. -/
noncomputable def defectStep (φ : G.V → Bool) (st : SState G.V G.Q Unit) : SState G.V G.Q Unit :=
  let snew : ℕ → G.V → Bool := fun k w =>
    decide (w ∈ G.sites ∧ k < K ∧ Odd (Multiset.card (cands G K tk φ st k w)))
  { s := snew
    τ := fun k w => if snew k w = true ∧ k + 1 < K then
        natMin {u | u ∈ cands G K tk φ st k w} else 0
    e := fun k qb => st.e k qb +
      ∑ v ∈ G.sites, if movesL G K tk st k v ∧ G.qX v = qb then 1 else 0
    m := st.m
    θ := st.θ }

open Classical in
/-- The message sector (Algorithm 4), computed after the defect sector: `old` is the state at time
`t` (after splitting, if any), `new` its defect-sector update; `clk = c(t)`. In timed slices the
candidate timers are the new defect's timer, the old non-promoted defect's `τ + 1`, persistence
`θ(x) + 1` (if `m(x) = m(x−1) = 1` and `θ(x) < t_k − 1`) and growth `θ(x−1) + 1` (if
`m(x−1) = 1`, `c = 0`, `θ(x−1) < t_k − 1`); a message is written iff some candidate exists, with
the minimum timer. The back wall uses the same rule without timers. -/
noncomputable def msgStep (clk : ℕ) (old new : SState G.V G.Q Unit) : SState G.V G.Q Unit :=
  let B : ℕ → G.V → Set ℕ := fun k x =>
    {u | new.s k x = true ∧ u = new.τ k x} ∪
    {u | old.s k x = true ∧ old.τ k x + 1 < tk k ∧ u = old.τ k x + 1} ∪
    {u | msg G old k x ∧ msg G old k (G.nb (-1, 0) x) ∧ old.θ k () x < tk k - 1 ∧
      u = old.θ k () x + 1} ∪
    {u | msg G old k (G.nb (-1, 0) x) ∧ clk = 0 ∧ old.θ k () (G.nb (-1, 0) x) < tk k - 1 ∧
      u = old.θ k () (G.nb (-1, 0) x) + 1}
  let mnew : ℕ → G.V → Bool := fun k x =>
    if x ∈ G.sites ∧ k + 1 < K then decide (B k x).Nonempty
    else if x ∈ G.sites ∧ k + 1 = K then
      decide (new.s k x = true ∨ old.s k x = true ∨
        (msg G old k x ∧ msg G old k (G.nb (-1, 0) x)) ∨ (msg G old k (G.nb (-1, 0) x) ∧ clk = 0))
    else false
  { new with
    m := fun k _ x => mnew k x
    θ := fun k _ x => if mnew k x = true ∧ k + 1 < K then natMin (B k x) else 0 }

end RepStream

/-! ### Toric-code streaming decoder (Algorithms 5-6) -/

namespace ToricStream

variable (G : Geometry) (K : ℕ) (tk : ℕ → ℕ)

/-- Message of channel `ch` at a site, read as trivial outside the system. -/
def msg (st : SState G.V G.Q Chan) (k : ℕ) (ch : Chan) (v : G.V) : Prop :=
  v ∈ G.sites ∧ st.m k ch v = true

/-- The two growth sources `N_{ij}(r) = {r + (−1)^{i+1} x̂, r + (−1)^{j+1} ŷ}` of channel `ch`. -/
def src (ch : Chan) (r : G.V) : G.V × G.V :=
  (G.nb (if ch.i = 0 then (-1, 0) else (1, 0)) r, G.nb (if ch.j = 0 then (0, -1) else (0, 1)) r)

open Classical in
/-- `ToomVote(i, j, k, r)` in slice `k`, with outside sites read as trivial. -/
noncomputable def toom (st : SState G.V G.Q Chan) (k : ℕ) (ch : Chan) (r : G.V) : Prop :=
  (msg G st k ch r ∧ msg G st k ch (src G ch r).1) ∨ (msg G st k ch r ∧ msg G st k ch (src G ch r).2) ∨
    (msg G st k ch (src G ch r).1 ∧ msg G st k ch (src G ch r).2)

/-- Promotion of the defect at `(k, r)`. -/
def promotes (st : SState G.V G.Q Chan) (k : ℕ) (r : G.V) : Prop :=
  st.s k r = true ∧ k + 1 < K ∧ st.τ k r + 1 = tk k

/-- `λ^x_k(r) = [c = 0 ∧ ∃ j, m_{0j,k}(r − x̂) = 1]` (p. 54). -/
def lamX (clk : ℕ) (st : SState G.V G.Q Chan) (k : ℕ) (r : G.V) : Prop :=
  clk = 0 ∧ (msg G st k .c00 (G.nb (-1, 0) r) ∨ msg G st k .c01 (G.nb (-1, 0) r))

/-- `λ^y_k(r) = [c = 0 ∧ ∃ i, m_{i0,k}(r − ŷ) = 1] ∧ ¬λ^x_k(r)` (p. 54). -/
def lamY (clk : ℕ) (st : SState G.V G.Q Chan) (k : ℕ) (r : G.V) : Prop :=
  clk = 0 ∧ (msg G st k .c00 (G.nb (0, -1) r) ∨ msg G st k .c10 (G.nb (0, -1) r)) ∧
    ¬ lamX G clk st k r

/-- The defect at `(k, r)` moves left. -/
def movesL (clk : ℕ) (st : SState G.V G.Q Chan) (k : ℕ) (r : G.V) : Prop :=
  st.s k r = true ∧ k < K ∧ ¬ promotes G K tk st k r ∧ lamX G clk st k r

/-- The defect at `(k, r)` moves down. -/
def movesD (clk : ℕ) (st : SState G.V G.Q Chan) (k : ℕ) (r : G.V) : Prop :=
  st.s k r = true ∧ k < K ∧ ¬ promotes G K tk st k r ∧ lamY G clk st k r

/-- The defect at `(k, r)` stays. -/
def stays (clk : ℕ) (st : SState G.V G.Q Chan) (k : ℕ) (r : G.V) : Prop :=
  st.s k r = true ∧ k < K ∧ ¬ promotes G K tk st k r ∧ ¬ lamX G clk st k r ∧ ¬ lamY G clk st k r

/-- Proposed timer `τ⁺`. -/
def tplus (st : SState G.V G.Q Chan) (k : ℕ) (r : G.V) : ℕ :=
  if k + 1 < K then st.τ k r + 1 else 0

open Classical in
/-- Candidate multiset `ℛ_k(w, t+1)` of Algorithm 5. -/
noncomputable def cands (clk : ℕ) (φ : G.V → Bool) (st : SState G.V G.Q Chan) (k : ℕ)
    (w : G.V) : Multiset ℕ :=
  (if k = 0 ∧ φ w = true then {0} else 0) +
  (if 1 ≤ k ∧ promotes G K tk st (k - 1) w then {0} else 0) +
  (∑ r ∈ G.sites.filter (fun r => G.nb (-1, 0) r = w ∧ movesL G K tk clk st k r),
    ({tplus G K st k r} : Multiset ℕ)) +
  (∑ r ∈ G.sites.filter (fun r => G.nb (0, -1) r = w ∧ movesD G K tk clk st k r),
    ({tplus G K st k r} : Multiset ℕ)) +
  (if stays G K tk clk st k w then {tplus G K st k w} else 0)

open Classical in
/-- The defect sector (Algorithm 5). -/
noncomputable def defectStep (clk : ℕ) (φ : G.V → Bool) (st : SState G.V G.Q Chan) :
    SState G.V G.Q Chan :=
  let snew : ℕ → G.V → Bool := fun k w =>
    decide (w ∈ G.sites ∧ k < K ∧ Odd (Multiset.card (cands G K tk clk φ st k w)))
  { s := snew
    τ := fun k w => if snew k w = true ∧ k + 1 < K then
        natMin {u | u ∈ cands G K tk clk φ st k w} else 0
    e := fun k qb => st.e k qb +
      (∑ r ∈ G.sites, if movesL G K tk clk st k r ∧ G.qX r = qb then 1 else 0) +
      (∑ r ∈ G.sites, if movesD G K tk clk st k r ∧ G.qY r = qb then 1 else 0)
    m := st.m
    θ := st.θ }

open Classical in
/-- The message sector (Algorithm 6): defect-source candidates, the clock-gated growth candidate
`1 + min_{r' ∈ V_{ij}} θ(r')` (growth when `c ∈ {0, 1}`), and the persistence candidate
`θ(r) + 1` when `θ(r) < t_k − 1` and (Toom vote or coupling `C_k`); the back wall uses the same
rule without timers. (Adding `θ(r') + 1` for every valid source leaves the minimum unchanged.) -/
noncomputable def msgStep (clk : ℕ) (old new : SState G.V G.Q Chan) : SState G.V G.Q Chan :=
  let C : ℕ → G.V → Prop := fun k r => msg G old k .c00 r ∧ toom G old k .c00 r
  let valid : ℕ → Chan → G.V → G.V → Prop := fun k ch r r' =>
    (r' = (src G ch r).1 ∨ r' = (src G ch r).2) ∧ msg G old k ch r' ∧ old.θ k ch r' < tk k - 1
  let B : ℕ → Chan → G.V → Set ℕ := fun k ch r =>
    {u | new.s k r = true ∧ u = new.τ k r} ∪
    {u | old.s k r = true ∧ old.τ k r + 1 < tk k ∧ u = old.τ k r + 1} ∪
    {u | clk ≤ 1 ∧ ∃ r', valid k ch r r' ∧ u = old.θ k ch r' + 1} ∪
    {u | msg G old k ch r ∧ old.θ k ch r < tk k - 1 ∧ (toom G old k ch r ∨ C k r) ∧
      u = old.θ k ch r + 1}
  let mnew : ℕ → Chan → G.V → Bool := fun k ch r =>
    if r ∈ G.sites ∧ k + 1 < K then decide (B k ch r).Nonempty
    else if r ∈ G.sites ∧ k + 1 = K then
      decide (new.s k r = true ∨ old.s k r = true ∨
        (clk ≤ 1 ∧ (msg G old k ch (src G ch r).1 ∨ msg G old k ch (src G ch r).2)) ∨
        (msg G old k ch r ∧ (toom G old k ch r ∨ C k r)))
    else false
  { new with
    m := mnew
    θ := fun k ch r => if mnew k ch r = true ∧ k + 1 < K then natMin (B k ch r) else 0 }

end ToricStream

/-! ### The four streaming decoders -/

/-- The clock value `c(t) = t mod q` (as a natural number) for an integer time `t`. -/
def clockVal (q : ℕ) (t : ℤ) : ℕ := (t % (q : ℤ)).toNat

/-- A streaming decoder family (parametrized by the number of slices `K`): its geometry, its
message channels, the clock period `q`, the splitting map and period `q_s` (open-boundary
versions), and its defect sector (`dstep K clk φ st`, with candidate multisets `cands`) and
message sector (`mstep K clk old new`). -/
structure SFamily where
  G : Geometry
  Mc : Type
  q : ℕ
  qs : ℕ
  split : Option (SplitData G)
  cands : ℕ → ℕ → (G.V → Bool) → SState G.V G.Q Mc → ℕ → G.V → Multiset ℕ
  dstep : ℕ → ℕ → (G.V → Bool) → SState G.V G.Q Mc → SState G.V G.Q Mc
  mstep : ℕ → ℕ → SState G.V G.Q Mc → SState G.V G.Q Mc → SState G.V G.Q Mc

open Classical in
/-- The update from time `t` (an integer, `−1` for the very first update) to `t + 1` with
detector events `φ = φ(·, t+1)` (Sections 6.1-6.3): the splitting step first if the decoder has
open boundaries and `t ∈ q_s ℤ`, then the defect sector, then the message sector, with clock
value `c(t) = t mod q`. -/
noncomputable def SFamily.step (F : SFamily) (K : ℕ) (t : ℤ) (φ : F.G.V → Bool)
    (st : SState F.G.V F.G.Q F.Mc) : SState F.G.V F.G.Q F.Mc :=
  let st' := match F.split with
    | some sd => if t % (F.qs : ℤ) = 0 then st.split F.G sd else st
    | none => st
  F.mstep K (clockVal F.q t) st' (F.dstep K (clockVal F.q t) φ st')

/-- The four streaming decoders of Theorem 6.1. -/
inductive Which
  | repRing
  | repChain
  | toric
  | surface
  deriving DecidableEq

/-- The repetition-code streaming family on a geometry (Algorithms 3-4). -/
@[reducible] noncomputable def repFamily (G : Geometry) (q qs : ℕ) (sp : Option (SplitData G))
    (tk : ℕ → ℕ) : SFamily where
  G := G
  Mc := Unit
  q := q
  qs := qs
  split := sp
  cands := fun K _ φ st => RepStream.cands G K tk φ st
  dstep := fun K _ φ st => RepStream.defectStep G K tk φ st
  mstep := fun K clk old new => RepStream.msgStep G K tk clk old new

/-- The toric-code streaming family on a geometry (Algorithms 5-6). -/
@[reducible] noncomputable def toricFamily (G : Geometry) (q qs : ℕ) (sp : Option (SplitData G))
    (tk : ℕ → ℕ) : SFamily where
  G := G
  Mc := Chan
  q := q
  qs := qs
  split := sp
  cands := fun K clk φ st => ToricStream.cands G K tk clk φ st
  dstep := fun K clk φ st => ToricStream.defectStep G K tk clk φ st
  mstep := fun K clk old new => ToricStream.msgStep G K tk clk old new

/-- The streaming decoder `w` on system size `L` with clock period `q`, splitting period `q_s`
(open-boundary versions only) and timers `t_k = t₀ n^k` (Sections 6.1-6.3). -/
noncomputable def streamingDecoder (w : Which) (L q qs t0 n : ℕ) [NeZero L] : SFamily :=
  let tk : ℕ → ℕ := fun k => t0 * n ^ k
  match w with
  | .repRing => repFamily (ringGeom L) q qs none tk
  | .repChain => repFamily (chainGeom L) q qs (some (chainSplit L)) tk
  | .toric => toricFamily (torusGeom L) q qs none tk
  | .surface => toricFamily (surfaceGeom L) q qs (some (surfaceSplit L)) tk

/-! ### Phenomenological noise, memory experiment, failure, `k_L` -/

/-- An abstract streaming decoder family (parametrized by the number of slices `K`) on a
geometry: a state type, the all-zero initial conditions (time `−1`), the update from time `t` to
`t + 1` with detector events `φ(·, t+1)`, the presence of a defect, the microscopic data
correction, and the spatial positions active during a step. -/
structure DFamily where
  G : Geometry
  S : Type
  init : ℕ → S
  step : ℕ → ℤ → (G.V → Bool) → S → S
  hasDefect : ℕ → S → Prop
  corr : ℕ → S → G.Q → ZMod 2
  active : ℕ → S → S → Set Z2

/-- The slice-stack streaming decoders as abstract decoder families. -/
@[reducible] noncomputable def SFamily.toD (F : SFamily) : DFamily where
  G := F.G
  S := SState F.G.V F.G.Q F.Mc
  init _ := SState.zero _ _ _
  step := F.step
  hasDefect K st := st.HasDefect F.G K
  corr K st := st.corr F.G K
  active K st st' := SState.active F.G K st st'

namespace DFamily

variable (F : DFamily)

/-- Spacetime fault locations (Section 6.1, 6.2): a bit flip on data qubit `qb` between rounds
`t − 1` and `t` (`inl (qb, t)`), or a faulty measurement of the check at `v` in round `t`
(`inr (v, t)`). -/
abbrev Loc := ({qb // qb ∈ F.G.qubits} × ℕ) ⊕ ({v // v ∈ F.G.sites} × ℕ)

/-- Spacetime position of a fault location. -/
def locPos : F.Loc → Z2 × ℕ
  | .inl (qb, t) => (F.G.qpos qb.1, t)
  | .inr (v, t) => (F.G.vpos v.1, t)

/-- Spacetime (`ℓ¹`) distance between fault locations. -/
def locDist (a b : F.Loc) : ℕ :=
  F.G.pdist (F.locPos a).1 (F.locPos b).1 + Nat.dist (F.locPos a).2 (F.locPos b).2

open Classical in
/-- Accumulated data error `E_t(qb) = ⊕_{t' ≤ t} [data fault on qb at t']`. -/
noncomputable def dataErr (ω : F.Loc → Bool) (t : ℕ) : F.G.Q → ZMod 2 := fun qb =>
  if h : qb ∈ F.G.qubits then
    ∑ t' ∈ Finset.range (t + 1), if ω (.inl (⟨qb, h⟩, t')) = true then 1 else 0
  else 0

open Classical in
/-- Measured syndrome `s̃_t(v) = s(E_t)(v) ⊕ [measurement fault at (v, t)]`. -/
noncomputable def measSynd (ω : F.Loc → Bool) (t : ℕ) (v : F.G.V) : ZMod 2 :=
  F.G.synd (F.dataErr ω t) v +
    if h : v ∈ F.G.sites then (if ω (.inr (⟨v, h⟩, t)) = true then 1 else 0) else 0

/-- Detector events of a syndrome-extraction history without readout:
`φ(v, t) = s̃_t(v) ⊕ s̃_{t−1}(v)`, `s̃_{−1} = 0`. -/
noncomputable def histEvents (ω : F.Loc → Bool) (t : ℕ) (v : F.G.V) : Bool :=
  decide (F.measSynd ω t v + (if t = 0 then 0 else F.measSynd ω (t - 1) v) = 1)

/-- Detector events of the memory experiment of length `T` (Sections 6.1-6.4): rounds
`t < T` as in `histEvents`; at `t = T` the noiseless transversal readout gives the reconstructed
syndrome `s(E_T)`, compared with `s̃_{T−1}`; all later inputs (cleanout) are zero. -/
noncomputable def memEvents (ω : F.Loc → Bool) (T t : ℕ) (v : F.G.V) : Bool :=
  if t < T then F.histEvents ω t v
  else if t = T then
    decide (F.G.synd (F.dataErr ω T) v + (if T = 0 then 0 else F.measSynd ω (T - 1) v) = 1)
  else false

/-- The decoder state at time `t` for detector-event inputs `φ(·, t)`: the state at time `0`
is obtained by applying the update (from time `−1`) to the all-zero initial conditions. -/
noncomputable def run (K : ℕ) (φ : ℕ → F.G.V → Bool) : ℕ → F.S
  | 0 => F.step K (-1) (φ 0) (F.init K)
  | t + 1 => F.step K t (φ (t + 1)) (run K φ t)

/-- **Logical failure by time `T`** (Sections 6.4-6.5): run the decoder with `K` slices on
`T` syndrome-extraction rounds, insert the transversal-readout detector events at time `T`, run
`⌈c_r L⌉` cleanout steps with zero input; failure iff some slice still holds a defect, or the
residual (data correction ⊕ accumulated data error `E_T`) is not an `X`-type stabilizer. -/
def Fail (K : ℕ) (cr : ℝ) (L T : ℕ) (ω : F.Loc → Bool) : Prop :=
  let fin := F.run K (F.memEvents ω T) (T + ⌈cr * L⌉₊)
  F.hasDefect K fin ∨ F.corr K fin + F.dataErr ω T ∉ F.G.xStab

open Classical in
/-- The indicator of a finite fault set. -/
noncomputable def ind (S : Finset F.Loc) : F.Loc → Bool := fun a => decide (a ∈ S)

/-- The latest time coordinate of a finite fault set. -/
def maxTime (S : Finset F.Loc) : ℕ := S.sup fun a => (F.locPos a).2

/-- A single-cluster history `S` is **bad** for the decoder with `K` slices: in its memory
experiment of length `maxTime S + 1` (readout and `⌈c_r L⌉` cleanout steps), either a defect
remains after cleanout, or the spatial projection of its activity region (positions of its own
faults, and of all defects, messages and correction flips during the run) contains the support
of a non-trivial `X`-type logical operator. -/
def BadCluster (K : ℕ) (cr : ℝ) (L : ℕ) (S : Finset F.Loc) : Prop :=
  let T := F.maxTime S + 1
  let φ := F.memEvents (F.ind S) T
  let N := T + ⌈cr * L⌉₊
  let region : Set Z2 := {z | ∃ a ∈ S, z = (F.locPos a).1} ∪
    ⋃ t ∈ Finset.range N, F.active K (F.run K φ t) (F.run K φ (t + 1))
  F.hasDefect K (F.run K φ N) ∨
    ∃ u, F.G.IsNontrivialLogical u ∧ ∀ qb, u qb ≠ 0 → F.G.qpos qb ∈ region

/-- The **cutoff level** `k_L` (Section 6.5, p. 58; reading): the smallest `k` such that some
spacetime history consisting of a single cluster of diameter at most `w_k`, run alone on the
decoder with `k + 1` slices (slice `k` as back wall), is bad (`⊤` if there is none). -/
noncomputable def cutoff (cr : ℝ) (L : ℕ) (β : ℝ) (n : ℕ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ S : Finset F.Loc, S.Nonempty ∧ (diam F.locDist S : ℝ) ≤ wScale β n k ∧
      F.BadCluster (k + 1) cr L S), (k : ℕ∞)

end DFamily


namespace SFamily

variable (F : SFamily)

/-- Spacetime fault locations of a slice-stack decoder. -/
abbrev Loc := F.toD.Loc
/-- Spacetime positions. -/
noncomputable abbrev locPos := F.toD.locPos
/-- Spacetime distance. -/
noncomputable abbrev locDist := F.toD.locDist
/-- Accumulated data error. -/
noncomputable abbrev dataErr := F.toD.dataErr
/-- Measured syndrome. -/
noncomputable abbrev measSynd := F.toD.measSynd
/-- Detector events without readout. -/
noncomputable abbrev histEvents := F.toD.histEvents
/-- Detector events of the memory experiment. -/
noncomputable abbrev memEvents := F.toD.memEvents
/-- Indicator of a finite fault set. -/
noncomputable abbrev ind := F.toD.ind
/-- Run of the decoder. -/
noncomputable abbrev run (K : ℕ) (φ : ℕ → F.G.V → Bool) : ℕ → SState F.G.V F.G.Q F.Mc :=
  F.toD.run K φ
/-- Logical failure by time `T`. -/
abbrev Fail := F.toD.Fail
/-- The cutoff level `k_L`. -/
noncomputable abbrev cutoff := F.toD.cutoff

end SFamily

/-- The conclusion of Theorem 6.1 for given constants (stretched-exponential lifetime): for all
four streaming decoders with clock period `q`, splitting period `q_s`, timers `t_k = t₀ n^k`, every
system size `L`, every `0 < p < p*/2`, every `p`-bounded law of the spacetime faults, every
`K ≥ k_L` and every `T ≥ 1`: `P[logical failure by time T] ≤ T C' exp(−c L^α)`. -/
def LifetimeBound (pstar c cr C' α : ℝ) (t0 : ℕ) (β : ℝ) (n q qs : ℕ) : Prop :=
  ∀ (w : Which) (L : ℕ) [NeZero L] (p : ℝ), 0 < p → p < pstar / 2 →
    ∀ μ : MeasureTheory.Measure ((streamingDecoder w L q qs t0 n).Loc → Bool), IsPBounded μ p →
      ∀ K : ℕ, (streamingDecoder w L q qs t0 n).cutoff cr L β n ≤ (K : ℕ∞) →
        ∀ T : ℕ, 1 ≤ T →
          μ {ω | (streamingDecoder w L q qs t0 n).Fail K cr L T ω} ≤
            ENNReal.ofReal (T * C' * Real.exp (-c * (L : ℝ) ^ α))

end LocalDecodersFT


