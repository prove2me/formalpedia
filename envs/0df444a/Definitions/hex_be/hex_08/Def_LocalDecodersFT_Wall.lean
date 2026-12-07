-- Prove2me | Definitions.hex_be.hex_08.Def_LocalDecodersFT_Wall
-- name    : LocalDecodersFT_Wall
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:09.150499+00:00
-- url     : https://prove2.me/theorems/be08db37-abba-58f1-a3bd-0820f5e69535
-- title:
--   Rising absorbing walls: state preparation and surface-code state injection (Definitions 6.4-6.5, 6.7-6.8)
-- statement:
--   **Absorbing region.** During the update from $t$ to $t+1$, a defect candidate written to a slice-site that is inactive at time $t+1$ is absorbed. Absorbing sites hold nothing. The parity of absorptions at a frame site flips its frame interpretation $\psi$, which starts as $\psi(i,0)=\tilde s_0(i)$. While the final slice is temporarily timed, expiring defects there are promoted into an auxiliary absorbing layer.
--
--   **State preparation** (Section 6.6). Let $T_k=\lfloor M\sum_{j<k}t_j\rfloor$. Slice $k$ becomes active at $T_k$, every site is a frame site, the first round is not used as detector events ($\varphi(\cdot,0)=0$), and $T_{\mathrm{prep}}=T_K$.
--
--   **State injection** (Section 6.7, surface code). Let $q_\star=e_x(1,L)$, let $\bar X$ be the top row of horizontal qubits and $\bar Z$ the left column. $Q_X$ consists of the qubits on or beyond the diagonal through $q_\star$ on the side of $\bar X$. A check is deterministic ($\mathcal Z_{\det}$) if its support lies in $Q_Z$, and is a frame check otherwise. $\mathrm{Act}_k(t)=\mathcal Z_{\det}\cup(\mathcal Z_{\mathrm{fr}}$ if $t\ge T_k)$. First-round detector events are used only on $\mathcal Z_{\det}$. A uniform drift $D(i)=i+\hat y$, toward the frame region, runs every $q_d$ steps. An absorption at a deterministic check raises the rejection flag, and $\psi_{\mathrm{inj}}=\psi(\cdot,T_{\mathrm{inj}})$.
--
--   **Diagnostics** (Definitions 6.4-6.5, 6.7-6.8). A cluster *occurs before removal* if it has a fault at a time $\le T_w$. It is *wall-interacting* (*injection-affected*) if it occurs before removal and either its run alone absorbs a defect or message at a frame site, or it contains a first-round fault at the frame region. For such a cluster $C$, $E_C$ is its data error and $F_C$ the final correction of its run alone, and $R_C=E_C\oplus F_C$. The residual is $R=\bigoplus_CR_C$. *Failure* means non-termination, or $F_a\oplus E_a$ not an $X$-stabilizer, with $E_a=E\oplus\bigoplus_CE_C$ and $F_a=F\oplus\bigoplus_CF_C$.
--
--   **Formalization Note** The injection geometry is Fig. 15 reflected in the diagonal through $q_\star$, so that the decoded defects condense at $\pm x$. When two defects coincide under the drift they are resolved by parity. Both of these are readings.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Section 6.6, pp. 62-65, Definitions 6.4-6.5; Section 6.7, pp. 68-72, Definitions 6.7-6.8

import Mathlib
import Definitions.hex_6d.hex_1f.Def_LocalDecodersFT_Streaming

/-!
Rising absorbing walls: local state preparation (Selub, Bhardwaj, Lake, arXiv:2609.11457v2,
Section 6.6, pp. 62-65, Definitions 6.4-6.5) and surface-code state injection (Section 6.7,
pp. 68-72, Definitions 6.7-6.8).

Both procedures modify a streaming decoder by an absorbing region: during the update from `t` to
`t + 1`, every defect candidate written to a slice-site `(k, i)` that is not active at the output
time `t + 1` is discarded (absorbed); absorbing sites hold no defects, messages or timers; the
absorbed-candidate parity at a frame site `i` flips the frame interpretation `ψ(i)`; an absorption
at a non-frame site raises the rejection flag. While the final slice is "temporarily timed", the
update runs with `K + 1` slices whose slice `K` (the auxiliary absorbing layer) is never active.
-/

namespace LocalDecodersFT

namespace SState

variable {V Q Mc : Type}

open Classical in
/-- Clear defects, timers and messages at the slice-sites that are not active. -/
noncomputable def mask (act : ℕ → V → Prop) (st : SState V Q Mc) : SState V Q Mc where
  s k v := st.s k v && decide (act k v)
  τ k v := if act k v then st.τ k v else 0
  e := st.e
  m k ch v := st.m k ch v && decide (act k v)
  θ k ch v := if act k v then st.θ k ch v else 0

end SState

/-- The specification of an absorbing-region procedure on a streaming decoder family with `K`
slices (Sections 6.6-6.7):
* `active out k i`: slice-site `(k, i)`, `k < K`, is active at output time `out`;
* `frame i`: absorption at site `i` updates the frame interpretation (otherwise it raises the
  rejection flag);
* `topTimed t`: during the update from `t`, the final slice is treated as a timed slice whose
  expiring defects are promoted into the auxiliary absorbing layer;
* `firstUsed i`: the first-round measurement at `i` is used as a detector event `φ(i, 0) = s̃₀(i)`
  (otherwise `φ(i, 0) = 0` and `ψ(i, 0) = s̃₀(i)`);
* `drift`: the optional uniform drift (period `q_d`, map `D`, the qubit flipped by moving a
  defect from `i` to `D(i)`), applied during updates with `driftOn t`. -/
structure WallSpec (F : SFamily) where
  active : ℕ → ℕ → F.G.V → Prop
  frame : F.G.V → Prop
  topTimed : ℤ → Prop
  firstUsed : F.G.V → Prop
  qd : ℕ
  driftOn : ℤ → Prop
  D : F.G.V → F.G.V
  dflip : F.G.V → F.G.Q

/-- State of a decoder running an absorbing-region procedure: the streaming state, the frame
interpretations `ψ`, the rejection flag, and a bookkeeping flag recording whether any defect
candidate or message has been absorbed at a frame site so far. -/
structure WState (F : SFamily) where
  st : SState F.G.V F.G.Q F.Mc
  ψ : F.G.V → ZMod 2
  reject : Bool
  absorbed : Bool

namespace WallSpec

variable {F : SFamily} (W : WallSpec F) (K : ℕ)

open Classical in
/-- One update from time `t` to `t + 1` of the absorbing-region procedure (Section 6.6, p. 63-64;
Section 6.7, stages 1-3, p. 70-71). Stage 1: if `t ∈ q_s ℤ` and the decoder has open boundaries,
the splitting step, defects translated into absorbing sites being absorbed. Stage 2: if
`t ∈ q_d ℤ` and the drift is on, every defect at an active site `i` is moved to `D(i)` (flipping
`dflip i` if `D(i) ≠ i`; coinciding defects resolved by parity, timer the minimum), messages are
moved by `D` (combined by OR, timer the minimum), defects landing on absorbing sites absorbed.
Stage 3: the ordinary update with `K` slices, or `K + 1` slices while the final slice is timed;
candidates arriving at absorbing slice-sites are absorbed. -/
noncomputable def step (t : ℤ) (φ : F.G.V → Bool) (ws : WState F) : WState F :=
  let out : ℕ := (t + 1).toNat
  let act : ℕ → F.G.V → Prop := fun k v => k < K ∧ v ∈ F.G.sites ∧ W.active out k v
  -- stage 1: splitting
  let s1raw : SState F.G.V F.G.Q F.Mc := match F.split with
    | some sd => if t % (F.qs : ℤ) = 0 then ws.st.split F.G sd else ws.st
    | none => ws.st
  let abs1 : F.G.V → ℕ := fun w =>
    ((Finset.range K).filter fun k => s1raw.s k w = true ∧ ¬ act k w).card
  let s1 := s1raw.mask act
  -- stage 2: drift
  let doDrift : Prop := W.driftOn t ∧ t % (W.qd : ℤ) = 0
  let s2raw : SState F.G.V F.G.Q F.Mc :=
    if doDrift then
      { s := fun k w => decide (Odd ((F.G.sites.filter fun i => s1.s k i = true ∧ W.D i = w).card))
        τ := fun k w => natMin {u | ∃ i ∈ F.G.sites, s1.s k i = true ∧ W.D i = w ∧ u = s1.τ k i}
        e := fun k qb => s1.e k qb +
          ∑ i ∈ F.G.sites, if s1.s k i = true ∧ W.D i ≠ i ∧ W.dflip i = qb then 1 else 0
        m := fun k ch w => decide (∃ i ∈ F.G.sites, s1.m k ch i = true ∧ W.D i = w)
        θ := fun k ch w =>
          natMin {u | ∃ i ∈ F.G.sites, s1.m k ch i = true ∧ W.D i = w ∧ u = s1.θ k ch i} }
    else s1
  let abs2 : F.G.V → ℕ := fun w => if doDrift then
      ((Finset.range K).filter fun k => s2raw.s k w = true ∧ ¬ act k w).card else 0
  let s2 := s2raw.mask act
  -- stage 3: ordinary update
  let Keff : ℕ := if W.topTimed t then K + 1 else K
  let clk := clockVal F.q t
  let abs3 : F.G.V → ℕ := fun w =>
    ∑ k ∈ Finset.range Keff, if act k w then 0 else Multiset.card (F.cands Keff clk φ s2 k w)
  let d := (F.dstep Keff clk φ s2).mask act
  let s3raw := F.mstep Keff clk s2 d
  let s3 := s3raw.mask act
  let absTot : F.G.V → ℕ := fun w => abs1 w + abs2 w + abs3 w
  let msgLost : Prop := ∃ k < K, ∃ w ∈ F.G.sites, W.frame w ∧ ¬ act k w ∧
    ∃ ch, s1raw.m k ch w = true ∨ s2raw.m k ch w = true ∨ s3raw.m k ch w = true
  { st := s3
    ψ := fun w => ws.ψ w + if W.frame w ∧ Odd (absTot w) then 1 else 0
    reject := ws.reject || decide (∃ w ∈ F.G.sites, ¬ W.frame w ∧ 0 < absTot w)
    absorbed := ws.absorbed || decide ((∃ w ∈ F.G.sites, W.frame w ∧ 0 < absTot w) ∨ msgLost) }

end WallSpec

namespace SFamily

variable (F : SFamily)

open Classical in
/-- The faults of `ω` relevant to a diagnostic with readout at time `T`: data faults at times
`≤ T` and measurement faults at times `< T`. -/
noncomputable def faultsUpTo (ω : F.Loc → Bool) (T : ℕ) : Finset F.Loc :=
  Finset.filter (fun a => ω a = true)
    (((Finset.univ ×ˢ Finset.range (T + 1)).image fun x => (Sum.inl x : F.Loc)) ∪
      ((Finset.univ ×ˢ Finset.range T).image fun x => (Sum.inr x : F.Loc)))

/-- Detector events of a diagnostic experiment with an absorbing-region procedure (Sections
6.6-6.7): `φ(i, 0) = s̃₀(i)` at sites whose first-round outcome is used and `0` elsewhere; for
`1 ≤ t < T` the usual differences; at `t = T` the noiseless transversal readout; zero during
cleanout. -/
noncomputable def diagEvents (used : F.G.V → Prop) (ω : F.Loc → Bool) (T t : ℕ) (v : F.G.V) :
    Bool :=
  by classical exact
    if t = 0 ∧ 0 < T then decide (used v) && decide (F.measSynd ω 0 v = 1)
    else F.memEvents ω T t v

open Classical in
/-- The run of the absorbing-region procedure `W` with `K` slices on the diagnostic with readout
at `T`: the state at time `0` is the first update of the all-zero configuration, with
`ψ(i, 0) = s̃₀(i)` on frame sites. -/
noncomputable def wallRun (W : WallSpec F) (K : ℕ) (ω : F.Loc → Bool) (T : ℕ) : ℕ → WState F
  | 0 =>
    let ws := W.step K (-1) (F.diagEvents W.firstUsed ω T 0)
      ⟨SState.zero _ _ _, fun _ => 0, false, false⟩
    { ws with ψ := fun v => if W.frame v ∧ ¬ W.firstUsed v then F.measSynd ω 0 v else 0 }
  | t + 1 => W.step K t (F.diagEvents W.firstUsed ω T (t + 1)) (wallRun W K ω T t)

open Classical in
/-- Accumulated data error of a fault set over all times up to `T`, `E(qb) = ⊕_t [fault]`. -/
noncomputable def faultErr (S : Finset F.Loc) : F.G.Q → ZMod 2 := fun qb =>
  ∑ a ∈ S, match a with
    | .inl (x, _) => if x.1 = qb then 1 else 0
    | .inr _ => 0

/-- The ideal first-round frame with first-round faults removed (Theorems 6.6, 6.9): `s̃₀`
minus the parity-check pattern of first-round faults (data flips before round `0` and
measurement faults in round `0`). In the diagnostic experiments, whose ideal frame is trivial,
this is `0`. -/
noncomputable def psiTrue (ω : F.Loc → Bool) : F.G.V → ZMod 2 := fun v =>
  F.measSynd ω 0 v - (F.G.synd (F.dataErr ω 0) v +
    if h : v ∈ F.G.sites then (if ω (.inr (⟨v, h⟩, 0)) = true then 1 else 0) else 0)

end SFamily

/-- The data of an absorbing-region diagnostic (Definitions 6.4-6.5 and 6.7-6.8): for the fault
history `ω`, readout time `T`, and the removal time `Tw` of the absorbing region
(`T_prep` or `T_inj`). -/
structure WallDiag (F : SFamily) where
  W : WallSpec F
  K : ℕ
  cr : ℝ
  L : ℕ
  Tw : ℕ

namespace WallDiag

variable {F : SFamily} (Δ : WallDiag F)

/-- Final state after readout at `T` and `⌈c_r L⌉` cleanout steps. -/
noncomputable def final (ω : F.Loc → Bool) (T : ℕ) : WState F :=
  F.wallRun Δ.W Δ.K ω T (T + ⌈Δ.cr * Δ.L⌉₊)

/-- The clusters of the diagnostic history (Definition 2.3 on spacetime fault locations). -/
noncomputable def clusters (F : SFamily) (β γ : ℝ) (n : ℕ) (ω : F.Loc → Bool) (T k : ℕ) :
    Finset (Finset F.Loc) :=
  kClusters F.locDist β γ n (F.faultsUpTo ω T) k

/-- A cluster occurs before the removal of the absorbing region: it contains a fault location
with time coordinate `≤ T_w`. -/
def Early (C : Finset F.Loc) : Prop := ∃ a ∈ C, (F.locPos a).2 ≤ Δ.Tw

/-- `ℬ`: the diagnostic history contains a cluster of level at least `k_L` occurring before the
removal of the absorbing region (`ℬ_wall` of Theorem 6.6, `ℬ_inj` of Theorem 6.9). -/
def Bad (kL : ℕ∞) (β γ : ℝ) (n : ℕ) (ω : F.Loc → Bool) (T : ℕ) : Prop :=
  ∃ k : ℕ, kL ≤ (k : ℕ∞) ∧ ∃ C ∈ WallDiag.clusters F β γ n ω T k, Δ.Early C

/-- The frame-interpretation change `A_C = ψ_C(·, T_w) ⊕ ψ_C(·, 0)` of the run on a single
cluster `C` alone: the parity pattern of absorptions sourced by `C`. -/
noncomputable def absorb (C : Finset F.Loc) (T : ℕ) : F.G.V → ZMod 2 := fun v =>
  (F.wallRun Δ.W Δ.K (F.ind C) T Δ.Tw).ψ v - (F.wallRun Δ.W Δ.K (F.ind C) T 0).ψ v

/-- The run on `C` alone has some defect candidate or message absorbed at a frame site of the
absorbing region before its removal (by time `T_w`). -/
def Absorbs (C : Finset F.Loc) (T : ℕ) : Prop :=
  (F.wallRun Δ.W Δ.K (F.ind C) T Δ.Tw).absorbed = true

/-- `C` contains a first-round fault on the initial time boundary intersecting the frame region:
a data fault at time `0` on a qubit of some frame check, or a measurement fault at time `0` at a
frame site. -/
def FirstRound (C : Finset F.Loc) : Prop :=
  ∃ a ∈ C, (F.locPos a).2 = 0 ∧ match a with
    | .inl (x, _) => ∃ v ∈ F.G.sites, Δ.W.frame v ∧ x.1 ∈ F.G.chk v
    | .inr (v, _) => Δ.W.frame v.1

/-- The wall-interacting (injection-affected) clusters (Definitions 6.4, 6.7): clusters of the
history occurring before removal that either have an absorption in their single-cluster run, or
contain a first-round fault at the frame region. -/
noncomputable def interacting (β γ : ℝ) (n : ℕ) (ω : F.Loc → Bool) (T : ℕ) :
    Finset (Finset F.Loc) :=
  have : DecidablePred fun C : Finset F.Loc => (∃ k, C ∈ WallDiag.clusters F β γ n ω T k) ∧
      Δ.Early C ∧ (Δ.Absorbs C T ∨ Δ.FirstRound C) := Classical.decPred _
  Finset.filter (fun C => (∃ k, C ∈ WallDiag.clusters F β γ n ω T k) ∧ Δ.Early C ∧
      (Δ.Absorbs C T ∨ Δ.FirstRound C)) (F.faultsUpTo ω T).powerset

/-- `F_C`: the correction-bit flips due to `C`, i.e. the final data correction of the run on `C`
alone. -/
noncomputable def corrOf (C : Finset F.Loc) (T : ℕ) : F.G.Q → ZMod 2 :=
  (Δ.final (F.ind C) T).st.corr F.G Δ.K

/-- The residual wall (injection) error `R = ⊕_{C interacting} (E_C ⊕ F_C)` (Definitions 6.4,
6.7). -/
noncomputable def residual (β γ : ℝ) (n : ℕ) (ω : F.Loc → Bool) (T : ℕ) : F.G.Q → ZMod 2 :=
  ∑ C ∈ Δ.interacting β γ n ω T, (F.faultErr C + Δ.corrOf C T)

/-- Logical failure after the procedure (Definitions 6.5, 6.8): the decoder has not terminated
by the end of cleanout, or `F_a ⊕ E_a` is not an `X`-type stabilizer, where
`E_a = E ⊕ ⊕_C E_C` and `F_a = F ⊕ ⊕_C F_C` over the interacting clusters. -/
def Fail (β γ : ℝ) (n : ℕ) (ω : F.Loc → Bool) (T : ℕ) : Prop :=
  (Δ.final ω T).st.HasDefect F.G Δ.K ∨
    ((Δ.final ω T).st.corr F.G Δ.K + F.dataErr ω T + Δ.residual β γ n ω T) ∉ F.G.xStab

/-- The reading of "all notions are well defined" (Theorems 6.6, 6.9): the frame change of the
full run during the procedure is the sum of the absorption patterns of the single-cluster runs of
the interacting clusters. -/
def Decouples (β γ : ℝ) (n : ℕ) (ω : F.Loc → Bool) (T : ℕ) : Prop :=
  ∀ v, (F.wallRun Δ.W Δ.K ω T Δ.Tw).ψ v - (F.wallRun Δ.W Δ.K ω T 0).ψ v =
    ∑ C ∈ Δ.interacting β γ n ω T, Δ.absorb C T v

end WallDiag

/-! ### State preparation (Section 6.6) -/

/-- The wall times `T_k = ⌊M ∑_{j<k} t_j⌋`, `t_j = t₀ n^j` (p. 63). -/
noncomputable def wallTime (M : ℝ) (t0 n k : ℕ) : ℕ :=
  ⌊M * ∑ j ∈ Finset.range k, ((t0 * n ^ j : ℕ) : ℝ)⌋₊

/-- The rising absorbing wall of state preparation (p. 63-64) with `K` slices: slice `k` is active
from time `T_k` on (slice `0` always); every site is a frame site; the final slice is timed during
updates with `t + 1 < T_K`; no first-round detector events; no drift. -/
noncomputable def prepWall (F : SFamily) (M : ℝ) (t0 n K : ℕ) : WallSpec F where
  active out k _ := k = 0 ∨ wallTime M t0 n k ≤ out
  frame _ := True
  topTimed t := t + 1 < (wallTime M t0 n K : ℤ)
  firstUsed _ := False
  qd := 1
  driftOn _ := False
  D v := v
  dflip v := F.G.qX v

/-! ### State injection (Section 6.7) -/

/-- The injection qubit `q⋆ = e_x(1, L)` of the surface-code patch (reading of Fig. 15, see
`injQX`). -/
def injQubit (L : ℕ) : (ℤ × ℤ) × Fin 2 := ((1, (L : ℤ)), 0)

/-- Drawing coordinates of the patch qubits (Fig. 15): `e_x(x, y) ↦ (2x − 2, 2y − 2)`,
`e_y(x, y) ↦ (2x − 1, 2y − 3)`. -/
def injCoord (qb : (ℤ × ℤ) × Fin 2) : ℤ × ℤ :=
  if qb.2 = 0 then (2 * qb.1.1 - 2, 2 * qb.1.2 - 2) else (2 * qb.1.1 - 1, 2 * qb.1.2 - 3)

/-- The region `Q_X` (prepared in `|+⟩`) of the injection geometry (p. 69, reading): the qubits
other than `q⋆` lying on the diagonal through `q⋆` or on the side of it containing the support
`γ_X` of the logical `X̄ = X_{q⋆} X_{γ_X}` (the top row `e_x(x, L)`); the logical `Z̄ = Z_{q⋆} Z_{γ_Z}`
is the left column `e_x(1, y)`, `γ_Z ⊆ Q_Z`. (Fig. 15 is this geometry reflected in the
diagonal.) -/
def injQX (L : ℕ) : Set ((ℤ × ℤ) × Fin 2) :=
  {qb | qb ≠ injQubit L ∧ 2 * (L : ℤ) - 2 ≤ (injCoord qb).1 + (injCoord qb).2}

/-- The deterministic `Z`-checks `𝒵_det = {i : supp(i) ⊆ Q_Z}` (p. 69); the others are the frame
checks `𝒵_fr`. -/
noncomputable def injDet (L : ℕ) (v : ℤ × ℤ) : Prop :=
  ∀ qb ∈ (surfaceGeom L).chk v, qb ≠ injQubit L ∧ qb ∉ injQX L

/-- Support of the logical `Z̄ = Z_{q⋆} Z_{γ_Z}`: the left column `e_x(1, y)`, `1 ≤ y ≤ L`. -/
def injZbar (L : ℕ) : Set ((ℤ × ℤ) × Fin 2) := {qb | qb.2 = 0 ∧ qb.1.1 = 1 ∧ 1 ≤ qb.1.2 ∧ qb.1.2 ≤ L}

/-- The rising absorbing region of state injection (p. 70-71) for the surface-code streaming
family with `K` slices and drift period `q_d`: `Act_k(t) = 𝒵_det ∪ (𝒵_fr if t ≥ T_k)`; absorption
at frame checks flips `ψ`, elsewhere raises the rejection flag; the final slice is timed during
updates with `t < T_inj − 1`; first-round events only at deterministic checks; uniform drift
`D(i) = i + v̂` (`v̂ = ŷ`, from `𝒵_det` toward `𝒵_fr`, normal to `x̂`) if `i + v̂` is a check, flipping
the vertical qubit `e_y(i + ŷ)`, during the updates `t < T_inj`. -/
noncomputable def injWall (L : ℕ) (q qs : ℕ) (tk : ℕ → ℕ) (M : ℝ) (t0 n K qd : ℕ) :
    WallSpec (toricFamily (surfaceGeom L) q qs (some (surfaceSplit L)) tk) where
  active out k v := injDet L v ∨ wallTime M t0 n k ≤ out
  frame v := ¬ injDet L v
  topTimed t := t + 1 < (wallTime M t0 n K : ℤ)
  firstUsed v := injDet L v
  qd := qd
  driftOn t := t + 1 ≤ (wallTime M t0 n K : ℤ)
  D v := by classical exact if v + (0, 1) ∈ (surfaceGeom L).sites then v + (0, 1) else v
  dflip v := (v + (0, 1), 1)

/-! ### The conclusions of Theorems 6.6 and 6.9 -/

/-- The conclusions of Theorem 6.6 for given constants (state preparation with a rising absorbing
wall, rising-wall constant `M`, decay constant `c_w`): for all four streaming decoders, every `L`,
every `p`-bounded law with `0 < p < p*/2`, `K = k_L` and every diagnostic time `T ≥ T_prep`:
1. `P[ℬ_wall] ≤ C' exp(−c_w L^α)`;
2. on `ℬ_wall^c` the notions of Definitions 6.4-6.5 are well defined (reading: the frame change
   of the full run decomposes over the wall-interacting clusters) and
   `∂R_w = ψ_true ⊕ ψ(·, T_prep)`;
3. `P[ℬ_wall^c ∩ Fail_sp(T)] ≤ T C' exp(−c_w L^α)`. -/
def PrepBound (pstar cr C' α : ℝ) (t0 : ℕ) (β γ : ℝ) (n q qs : ℕ) (M cw : ℝ) : Prop :=
  ∀ (w : Which) (L : ℕ) [NeZero L] (p : ℝ), 0 < p → p < pstar / 2 →
    ∀ μ : MeasureTheory.Measure ((streamingDecoder w L q qs t0 n).Loc → Bool), IsPBounded μ p →
      ∀ K : ℕ, (K : ℕ∞) = (streamingDecoder w L q qs t0 n).cutoff cr L β n →
        ∀ T : ℕ, wallTime M t0 n K ≤ T →
          let F := streamingDecoder w L q qs t0 n
          let Δ : WallDiag F := ⟨prepWall F M t0 n K, K, cr, L, wallTime M t0 n K⟩
          let kL := F.cutoff cr L β n
          μ {ω | Δ.Bad kL β γ n ω T} ≤ ENNReal.ofReal (C' * Real.exp (-cw * (L : ℝ) ^ α)) ∧
          (∀ ω, ¬ Δ.Bad kL β γ n ω T → Δ.Decouples β γ n ω T ∧
            ∀ v ∈ F.G.sites, F.G.synd (Δ.residual β γ n ω T) v =
              F.psiTrue ω v + (F.wallRun Δ.W K ω T Δ.Tw).ψ v) ∧
          μ {ω | ¬ Δ.Bad kL β γ n ω T ∧ Δ.Fail β γ n ω T} ≤
            ENNReal.ofReal (T * C' * Real.exp (-cw * (L : ℝ) ^ α))

/-- The surface-code streaming family with clock period `q`, splitting period `q_s` and timers
`t_k = t₀ n^k`. -/
@[reducible] noncomputable def surfFamily (L q qs t0 n : ℕ) : SFamily :=
  toricFamily (surfaceGeom L) q qs (some (surfaceSplit L)) fun k => t0 * n ^ k

/-- The injection diagnostic (Section 6.7) with `K` slices, cleanout constant `c_r`, rising-region
constant `M` and drift period `q_d`; the region is removed at `T_inj = T_K`. -/
noncomputable def injDiag (L q qs t0 n : ℕ) (cr M : ℝ) (K qd : ℕ) : WallDiag (surfFamily L q qs t0 n) :=
  ⟨injWall L q qs (fun k => t0 * n ^ k) M t0 n K qd, K, cr, L, wallTime M t0 n K⟩

/-- The conclusions of Theorem 6.9 for given constants (state injection with a rising absorbing
region): for the surface-code streaming decoder running the injection protocol in the `Z`-type
sector, every `L`, every `p`-bounded law with `0 < p < p*/2`, `K = k_L` and every diagnostic time
`T ≥ T_inj`:
1. `P[ℬ_inj] ≤ C' exp(−c_inj L^α)`;
2. on `ℬ_inj^c`, no rejection flag is raised, Definitions 6.7-6.8 are well defined (reading:
   decomposition of the frame change over the injection-affected clusters) and
   `∂R_inj = ψ_true ⊕ ψ_inj` on the frame checks, `ψ_inj = ψ(·, T_inj)`;
3. `P[ℬ_inj^c ∩ Fail_inj(T)] ≤ T C' exp(−c_inj L^α)`. -/
def InjectionBound (pstar cr C' α : ℝ) (t0 : ℕ) (β γ : ℝ) (n q qs qd : ℕ) (M cinj : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (p : ℝ), 0 < p → p < pstar / 2 →
    ∀ μ : MeasureTheory.Measure ((surfFamily L q qs t0 n).Loc → Bool), IsPBounded μ p →
      ∀ K : ℕ, (K : ℕ∞) = (surfFamily L q qs t0 n).cutoff cr L β n →
        ∀ T : ℕ, wallTime M t0 n K ≤ T →
          let F := surfFamily L q qs t0 n
          let Δ := injDiag L q qs t0 n cr M K qd
          let kL := F.cutoff cr L β n
          μ {ω | Δ.Bad kL β γ n ω T} ≤ ENNReal.ofReal (C' * Real.exp (-cinj * (L : ℝ) ^ α)) ∧
          (∀ ω, ¬ Δ.Bad kL β γ n ω T →
            (F.wallRun Δ.W K ω T Δ.Tw).reject = false ∧ Δ.Decouples β γ n ω T ∧
            ∀ v ∈ F.G.sites, Δ.W.frame v → F.G.synd (Δ.residual β γ n ω T) v =
              F.psiTrue ω v + (F.wallRun Δ.W K ω T Δ.Tw).ψ v) ∧
          μ {ω | ¬ Δ.Bad kL β γ n ω T ∧ Δ.Fail β γ n ω T} ≤
            ENNReal.ofReal (T * C' * Real.exp (-cinj * (L : ℝ) ^ α))

open Classical in
/-- `Wrong_inj` (Theorem 6.10, reading): in the injection diagnostic read out at `T_inj`, the
injection residual `R_inj` has odd overlap with the support of the logical `Z̄ = Z_{q⋆} Z_{γ_Z}`,
i.e. it flips the logical `Z` value relative to the injected `|0⟩`. -/
noncomputable def WrongInj (L q qs t0 n : ℕ) (cr M : ℝ) (K qd : ℕ) (β γ : ℝ) (ω : (surfFamily L q qs t0 n).Loc → Bool) : Prop :=
  let Δ := injDiag L q qs t0 n cr M K qd
  (∑ qb ∈ (surfaceGeom L).qubits.filter (· ∈ injZbar L),
      Δ.residual β γ n ω (wallTime M t0 n K) qb) = 1

end LocalDecodersFT


