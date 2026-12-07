-- Prove2me | Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder
-- name    : LocalDecodersFT_CADecoder
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:22.525575+00:00
-- url     : https://prove2.me/theorems/7264b823-ec6c-513f-9d27-ef130899c6f8
-- title:
--   Cellular-automaton decoders and the linear erosion properties (Definitions 3.3-3.11)
-- statement:
--   A **translation-invariant geometrically local CSS code** on $\Lambda=\mathbb Z_L^D$ has $n_e$ qubits per site and one $Z$-check $s(x)$ per site. The check at $x$ acts on the qubits $(x+n,j)$ for $(n,j)$ in a fixed finite pattern, all within distance $d_0>0$. Translation-invariant $X$-type generators commute with every check. The syndrome of an $X$-error pattern $u\in\mathbb F_2^{\Lambda_e}$ is $s(x)=\sum_{(n,j)}u(x+n,j)$. A non-trivial $X$-logical has trivial syndrome and does not lie in the $\mathbb F_2$-span of the $X$-generators. The logical diameter $d_X$ is the smallest diameter of the support of a non-trivial $X$-logical.
--
--   A **cellular-automaton decoder** (Section 2.1) is a synchronous translation-invariant local rule $\mathcal A$ with neighbourhood $\mathcal N\subset\mathbb Z^D$. Each site carries correction channels $e_j$, a syndrome channel $s$, message channels $m_1,\dots,m_{n_m}$ and a clock channel $c\in\mathbb Z_q$. Started from the default configuration (corrections, messages and clocks zero, syndromes those of the initial errors $E$), the rule satisfies:
--   1. the clock increments by one each step;
--   2. **defect-gated flips**: $e_j(x)$ changes only if some defect lies within distance $d_1$;
--   3. **syndrome consistency**: $s(t)$ is the syndrome of $E+e(t)$;
--   4. correction channels are read only through syndromes;
--   5. trivial messages stay trivial at a site whose neighbourhood has trivial syndromes and messages.
--
--   **Erosion properties.** *Linear defect erosion* with constant $a$ (Definition 3.3): if the initial errors lie in $B_r(x)$, $r\ge1$, then all defects are gone by some time $t\le ar$, and corrections and syndromes stay in $B_{ar}(x)$. *Linear message erosion* with constant $b$ (Definition 3.4): if syndromes are trivial from $t_0$ on and $\operatorname{supp}m(t_0)\subseteq B_r(x)$, then messages vanish from $t_0+br$ on and stay in $B_{br}(x)$. *Linear cluster erosion* with constant $\lambda$ (Definition 3.5): syndromes and messages are confined to $B_{\lambda r}(x)\times[0,\lambda r]$, and corrections stay in $B_{\lambda r}(x)$ and are constant after time $\lambda r$. The **net correction** $\Delta\zeta=\lim_t e(t)$ is Definition 3.7. **Cluster decoupling** with constant $\mu$ (Definition 3.8): if no error lies in $B_{\mu r}(x)\setminus B_r(x)$, then $\Delta\zeta=\Delta\zeta_{\mathrm{in}}+\Delta\zeta_{\mathrm{out}}$. The **cutoff level** $k_L$ (Definition 3.11) is the largest $k$ with $2\lambda w_j<d_X$ for all $j<k$.
--
--   **Formalization Note** The rule is a function of the whole neighbourhood configuration, required to depend only on $\mathcal N$, and $0\in\mathcal N$ (reading: the site reads its own state, which axioms 1 and 5 need). Axiom 4 is formalized as: the message output and the correction flips are unchanged when only the correction channels of the input differ. Axioms 2 and 3 are imposed along every trajectory from a default configuration. $d_X$ and $k_L$ take values in $\mathbb N\cup\{\infty\}$; $d_X=\infty$ if there is no non-trivial logical, and $k_L=\infty$ if every $k$ qualifies. If $e(t)$ never stabilizes, `netCorr` returns $0$; under linear cluster erosion it always stabilizes.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Section 2.1, pp. 18-20; Definitions 3.1, 3.3-3.5, 3.7, 3.8, 3.11, pp. 23-26

import Mathlib
import Definitions.hex_96.hex_65.Def_LocalDecodersFT_Basic

/-!
Cellular-automaton decoders and the linear erosion properties (Selub, Bhardwaj, Lake,
arXiv:2609.11457v2, Section 2.1, pp. 18-20, and Section 3, Definitions 3.1-3.11, pp. 23-26).

A translation-invariant geometrically local CSS code on `Λ = ℤ_L^D` has one `Z`-type check
`s(x)` per site and `n_e` qubits per site; only the `X`-error / `Z`-check sector is decoded.
A CA decoder is a synchronous translation-invariant local rule whose site state consists of
correction, syndrome, message and clock channels and which satisfies the axioms of Section 2.1.
-/

namespace LocalDecodersFT

/-- A translation-invariant geometrically local CSS code on `ℤ^D` (Section 2.1, p. 18-19),
described by translation-invariant patterns. The `Z`-check at site `x` acts on the qubits
`(x + n, j)` for `(n, j) ∈ P`, all within distance `d₀ > 0` of the check; the `X`-type stabilizer
generators of type `a` at site `y` act on the qubits `(y + n, j)` for `(n, j) ∈ PX a`. Every
`Z`-check commutes with every `X`-generator on `ℤ^D` (even overlap). -/
structure TICode (D ne : ℕ) where
  /-- Support pattern of the `Z`-check at the origin. -/
  P : Finset ((Fin D → ℤ) × Fin ne)
  /-- Check locality: each check involves only qubits within distance `d₀`. -/
  d0 : ℕ
  d0_pos : 0 < d0
  local_check : ∀ nj ∈ P, l1norm nj.1 ≤ d0
  /-- Number of `X`-type stabilizer generators per unit cell. -/
  nx : ℕ
  /-- Support pattern of the `X`-type generator of type `a` at the origin. -/
  PX : Fin nx → Finset ((Fin D → ℤ) × Fin ne)
  /-- CSS commutation on `ℤ^D`: the check at the origin and the generator of type `a`
  translated by `v` overlap on an even number of qubits. -/
  commute : ∀ (a : Fin nx) (v : Fin D → ℤ),
    Even (P.filter fun nj => (fun i => nj.1 i - v i, nj.2) ∈ PX a).card

/-- The qubits `Λ_e = Λ × J` of a code with `n_e` qubits per site (p. 18). -/
abbrev Qb (D L ne : ℕ) := Site D L × Fin ne

namespace TICode

variable {D ne : ℕ} (C : TICode D ne) {L : ℕ}

/-- The `Z`-syndrome `s(x)` of an `X`-error pattern `u ∈ 𝔽₂^{Λ_e}` (p. 18): the parity of `u`
on the support of the check at `x`. -/
def synd (u : Qb D L ne → ZMod 2) (x : Site D L) : ZMod 2 :=
  ∑ nj ∈ C.P, u (shift x nj.1, nj.2)

/-- The `X`-type stabilizer generator of type `a` at site `y`, as a vector in `𝔽₂^{Λ_e}`
(multiplicities taken mod 2 on small tori). -/
def xGen (y : Site D L) (a : Fin C.nx) : Qb D L ne → ZMod 2 := fun q =>
  ∑ nj ∈ C.PX a, if (shift y nj.1, nj.2) = q then 1 else 0

/-- The `X`-type stabilizer group: the `𝔽₂`-span of all `X`-type generators. -/
def xStab : Submodule (ZMod 2) (Qb D L ne → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun ya : Site D L × Fin C.nx => C.xGen ya.1 ya.2)

/-- A **non-trivial `X`-type logical operator**: an `X`-error pattern with trivial
`Z`-syndrome that is not an `X`-type stabilizer. -/
def IsNontrivialXLogical (u : Qb D L ne → ZMod 2) : Prop :=
  C.synd u = 0 ∧ u ∉ C.xStab

open Classical in
/-- The **logical diameter** `d_X` (Definition 3.11, p. 26): the minimum diameter of the
support of a non-trivial `X`-type logical operator (`⊤` if there is none). -/
noncomputable def dX [NeZero L] : ℕ∞ :=
  ⨅ (u : Qb D L ne → ZMod 2) (_ : C.IsNontrivialXLogical u),
    (diam (fun a b : Qb D L ne => tdist a.1 b.1) (Finset.univ.filter fun q => u q ≠ 0) : ℕ∞)

end TICode

/-- The state of one site (p. 20): correction channels `e_j ∈ {0,1}` (`j ∈ J`), the syndrome
channel `s`, message channels `m_1, …, m_{n_m}` and the clock channel `c ∈ {0, …, q−1}`. -/
@[ext]
structure Cell (ne nm q : ℕ) where
  e : Fin ne → ZMod 2
  s : ZMod 2
  m : Fin nm → ZMod 2
  c : ZMod q

/-- A synchronous translation-invariant cellular automaton for a code (p. 19): a neighborhood
`𝒩 ⊂ ℤ^D` and a local rule `𝒜 : 𝒮^𝒩 → 𝒮` (written as a function of the whole neighborhood
configuration that depends only on `𝒩`, see `IsCADecoder.local_rule`), together with the
defect-gating distance `d₁ > 0` of Section 2.1. -/
structure CARule (D ne nm q : ℕ) where
  code : TICode D ne
  N : Finset (Fin D → ℤ)
  rule : ((Fin D → ℤ) → Cell ne nm q) → Cell ne nm q
  d1 : ℕ
  d1_pos : 0 < d1

namespace CARule

variable {D ne nm q : ℕ} (A : CARule D ne nm q) {L : ℕ}

/-- The interaction range `R = max_{n ∈ 𝒩} ‖n‖₁` (p. 19). -/
def range : ℕ := A.N.sup l1norm

/-- The default initial configuration (p. 20) for the initial `X`-error configuration `E`:
all correction, message and clock channels zero, syndromes those of `E`. -/
def initCfg (E : Qb D L ne → ZMod 2) : Site D L → Cell ne nm q := fun x =>
  { e := 0, s := A.code.synd E x, m := 0, c := 0 }

/-- The trajectory `ζ(x, t)` of the CA from the default configuration with initial errors `E`
(p. 19): `ζ(x, t+1) = 𝒜((ζ(x + n, t))_{n ∈ 𝒩})`, addition mod `L`. -/
def traj (E : Qb D L ne → ZMod 2) : ℕ → Site D L → Cell ne nm q
  | 0 => A.initCfg E
  | t + 1 => fun x => A.rule fun n => traj E t (shift x n)

/-- The correction configuration `e(t) ∈ 𝔽₂^{Λ_e}`. -/
def corr (E : Qb D L ne → ZMod 2) (t : ℕ) : Qb D L ne → ZMod 2 := fun qb =>
  (A.traj E t qb.1).e qb.2

/-- `X`-error pattern supported (as sites) in a set of sites. -/
def SuppIn (u : Qb D L ne → ZMod 2) (B : Set (Site D L)) : Prop := ∀ qb, u qb ≠ 0 → qb.1 ∈ B

/-- Restriction of an error configuration to the qubits at sites of `B`. -/
noncomputable def restrict (u : Qb D L ne → ZMod 2) (B : Set (Site D L)) : Qb D L ne → ZMod 2 :=
  by classical exact fun qb => if qb.1 ∈ B then u qb else 0

end CARule

/-- **Cellular-automaton decoder** (Section 2.1, pp. 19-20): the CA satisfies, on `Λ = ℤ_L^D`,
1. locality: the rule reads only the neighborhood `𝒩`, which contains the site itself;
2. the clock channel increments by one modulo `q` at each step;
3. defect-gated flips: `e_j(x)` changes from `t` to `t+1` only if some defect `s(y,t) = 1` has
   `d(x, y) ≤ d₁`;
4. syndrome consistency: `s(t)` is the syndrome of the initial errors plus the current
   corrections;
5. correction bits are read only through syndromes: the message output and the correction
   flips do not depend on the correction channels;
6. trivial messages remain trivial at a site whose neighborhood has trivial syndromes and
   messages.
Conditions 3 and 4 are required along every trajectory from the default configuration. -/
structure IsCADecoder {D ne nm q : ℕ} (A : CARule D ne nm q) (L : ℕ) : Prop where
  zero_mem : (0 : Fin D → ℤ) ∈ A.N
  local_rule : ∀ f g : (Fin D → ℤ) → Cell ne nm q, (∀ n ∈ A.N, f n = g n) → A.rule f = A.rule g
  clock : ∀ f, (A.rule f).c = (f 0).c + 1
  defect_gated : ∀ (E : Qb D L ne → ZMod 2) (t : ℕ) (x : Site D L) (j : Fin ne),
    (A.traj E (t + 1) x).e j ≠ (A.traj E t x).e j →
      ∃ y, tdist x y ≤ A.d1 ∧ (A.traj E t y).s = 1
  syndrome_consistent : ∀ (E : Qb D L ne → ZMod 2) (t : ℕ) (x : Site D L),
    (A.traj E t x).s = A.code.synd (E + A.corr E t) x
  corrections_via_syndromes : ∀ f g : (Fin D → ℤ) → Cell ne nm q,
    (∀ n, (f n).s = (g n).s ∧ (f n).m = (g n).m ∧ (f n).c = (g n).c) →
      (A.rule f).m = (A.rule g).m ∧ ∀ j, (A.rule f).e j - (f 0).e j = (A.rule g).e j - (g 0).e j
  trivial_messages : ∀ f : (Fin D → ℤ) → Cell ne nm q, (f 0).m = 0 →
    (∀ n ∈ A.N, (f n).s = 0 ∧ (f n).m = 0) → (A.rule f).m = 0

namespace CARule

variable {D ne nm q : ℕ} (A : CARule D ne nm q) (L : ℕ)

/-- Linear defect erosion with constant `a` (Definition 3.3, p. 23): for every `r ≥ 1`, site
`x` and initial error configuration supported in `B_r(x)`, (1) all defects are eliminated by
some time `t ≤ a r`, and (2) for all `t ≥ 0` the correction and syndrome configurations are
supported in `B_{a r}(x)`. -/
def DefectErosionWith (a : ℝ) : Prop :=
  ∀ (r : ℝ), 1 ≤ r → ∀ (x : Site D L) (E : Qb D L ne → ZMod 2), CARule.SuppIn E (ball x r) →
    (∃ t : ℕ, (t : ℝ) ≤ a * r ∧ ∀ y, (A.traj E t y).s = 0) ∧
    ∀ t : ℕ, CARule.SuppIn (A.corr E t) (ball x (a * r)) ∧
      ∀ y, (A.traj E t y).s ≠ 0 → y ∈ ball x (a * r)

/-- Linear message erosion with constant `b` (Definition 3.4, p. 24): for every time `t₀`,
radius `r ≥ 1` and site `x`, whenever the syndrome configuration is trivial for all `t ≥ t₀`
and `supp m(t₀) ⊆ B_r(x)`: (1) `supp m(t) = ∅` for `t ≥ t₀ + b r`, and (2)
`supp m(t) ⊆ B_{b r}(x)` for `t ≥ t₀`. -/
def MessageErosionWith (b : ℝ) : Prop :=
  ∀ (t0 : ℕ) (r : ℝ), 1 ≤ r → ∀ (x : Site D L) (E : Qb D L ne → ZMod 2),
    (∀ t, t0 ≤ t → ∀ y, (A.traj E t y).s = 0) →
    (∀ y, (A.traj E t0 y).m ≠ 0 → y ∈ ball x r) →
    (∀ t : ℕ, (t0 : ℝ) + b * r ≤ t → ∀ y, (A.traj E t y).m = 0) ∧
    ∀ t, t0 ≤ t → ∀ y, (A.traj E t y).m ≠ 0 → y ∈ ball x (b * r)

/-- Linear cluster erosion with constant `λ` (Definition 3.5, p. 24): for every `r ≥ 1`, site
`x` and initial error configuration supported in `B_r(x)`: (1) the spacetime region where the
syndrome and message configurations may be non-trivial is contained in
`B_{λ r}(x) × [0, λ r]`; (2) the correction configuration is supported in `B_{λ r}(x)` for all
`t ≥ 0` and remains constant for all `t ≥ λ r`. -/
def ClusterErosionWith (lam : ℝ) : Prop :=
  ∀ (r : ℝ), 1 ≤ r → ∀ (x : Site D L) (E : Qb D L ne → ZMod 2), CARule.SuppIn E (ball x r) →
    (∀ (t : ℕ) (y : Site D L), ((A.traj E t y).s ≠ 0 ∨ (A.traj E t y).m ≠ 0) →
      y ∈ ball x (lam * r) ∧ (t : ℝ) ≤ lam * r) ∧
    (∀ t : ℕ, CARule.SuppIn (A.corr E t) (ball x (lam * r))) ∧
    ∀ t t' : ℕ, lam * r ≤ t → t ≤ t' → A.corr E t' = A.corr E t

/-- Linear defect erosion (Definition 3.3): `∃ a ≥ 1`. -/
def IsLinearDefectErosion : Prop := ∃ a : ℝ, 1 ≤ a ∧ A.DefectErosionWith L a

/-- Linear message erosion (Definition 3.4): `∃ b ≥ 1`. -/
def IsLinearMessageErosion : Prop := ∃ b : ℝ, 1 ≤ b ∧ A.MessageErosionWith L b

/-- Linear cluster erosion (Definition 3.5): `∃ λ ≥ 1`. -/
def IsLinearClusterErosion : Prop := ∃ lam : ℝ, 1 ≤ lam ∧ A.ClusterErosionWith L lam

open Classical in
/-- The **net correction** `Δζ = lim_{t→∞} e(t)` (Definition 3.7, p. 24): the eventual value of
the correction configuration. It is well defined when the decoder eventually stops flipping
bits (as under linear cluster erosion); otherwise this definition returns `0`. -/
noncomputable def netCorr (E : Qb D L ne → ZMod 2) : Qb D L ne → ZMod 2 :=
  if h : ∃ t0, ∀ t, t0 ≤ t → A.corr E t = A.corr E t0 then A.corr E h.choose else 0

/-- Cluster decoupling with constant `μ` (Definition 3.8, p. 24): for every `r ≥ 1`, site `x`
and initial error configuration with no errors in the annulus `B_{μ r}(x) ∖ B_r(x)`, the net
correction is the sum of the net corrections of the trajectories started from the restrictions
of the errors to `B_r(x)` and to `Λ ∖ B_{μ r}(x)`. (Error configurations on the finite torus
are automatically finite.) -/
def ClusterDecouplingWith (mu : ℝ) : Prop :=
  ∀ (r : ℝ), 1 ≤ r → ∀ (x : Site D L) (E : Qb D L ne → ZMod 2),
    (∀ qb, E qb ≠ 0 → qb.1 ∉ ball x (mu * r) \ ball x r) →
    A.netCorr L E = A.netCorr L (CARule.restrict E (ball x r)) +
      A.netCorr L (CARule.restrict E (ball x (mu * r))ᶜ)

/-- Cluster decoupling (Definition 3.8): `∃ μ ≥ 1`. -/
def IsClusterDecoupling : Prop := ∃ mu : ℝ, 1 ≤ mu ∧ A.ClusterDecouplingWith L mu

end CARule

/-- The distance between two qubits: the distance between their sites (p. 19). -/
def qdist {D L ne : ℕ} (a b : Qb D L ne) : ℕ := tdist a.1 b.1

/-- `x < d` for a real `x` and `d ∈ ℕ ∪ {∞}`. -/
def RealLtENat (x : ℝ) (d : ℕ∞) : Prop := d = ⊤ ∨ x < (d.toNat : ℝ)

/-- The **cutoff level** `k_L` (Definition 3.11, p. 26): the largest `k ≥ 0` such that
`2 λ w_j < d_X` for all `j < k` (`⊤` if every `k` qualifies). -/
noncomputable def cutoffLevel (lam β : ℝ) (n : ℕ) (dX : ℕ∞) : ℕ∞ :=
  sSup ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ j < k, RealLtENat (2 * lam * wScale β n j) dX})

/-- The indicator `𝔽₂`-vector of a finite set of qubits. -/
noncomputable def indicator {α : Type*} (S : Finset α) : α → ZMod 2 :=
  by classical exact fun a => if a ∈ S then 1 else 0

end LocalDecodersFT


