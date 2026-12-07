-- Prove2me | Definitions.hex_cd.hex_fe.Def_CityLMW25
-- name    : CityLMW25
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-05T20:21:05.224547+00:00
-- url     : https://prove2.me/theorems/cdfec507-4198-569c-bcab-7fedccdaebdc
-- title:
--   Two-round passive-server SK-DEPIR relative to an oracle, and split-key schemes
-- statement:
--   Information-theoretic model of two-round passive-server secret-key DEPIR (Lin–Mook–Wichs 2025, §§4.2 and 5) and of the Canetti–Holmgren–Richelson bounds it adapts.
--
--   **Probability.** All randomness is uniform over finite types: $\Pr_\Omega[E]=|\{\omega:E(\omega)\}|/|\Omega|$ (and $0$ if $\Omega=\emptyset$). For $X:\Omega\to\alpha$, $p_X(a)=\Pr[X=a]$; $\mathrm{sd}(X,Y)=\tfrac12\sum_a|p_X(a)-p_Y(a)|$; $\mathrm{entropy}(X)=-\sum_a p_X(a)\log_2 p_X(a)$; $h$ is the binary entropy function in bits; $\mathrm{weight}(x)$ is the Hamming weight.
--
--   **Oracle algorithms.** $\mathrm{OA}(X,Y,\alpha)$ is the type of adaptive decision trees that query an oracle $X\to Y$ and return a value in $\alpha$; $\mathrm{run}_O$ executes against $O$, $\mathrm{inline}_B$ replaces each query $x$ by the subprogram $B(x)$, and $\mathrm{QB}(t)$ says every path makes at most $t$ queries. A *crypto oracle* is $x\mapsto\mathrm{run}_R(B(x))$ for a deterministic oracle program $B$ and uniform $R:D\to\{0,1\}$; the *secret random function* (SRF) model is $B=\mathrm{srfOracle}$, i.e. the oracle is $R$ itself.
--
--   **Schemes relative to an oracle.** $\mathrm{OScheme}(N,M,\ell,X,Y)$ has a finite key type $K$, finite coin types, and oracle algorithms $\mathrm{keygen}$, $\mathrm{prep}$ (an $N$-bit database to $M$ bits), $\mathrm{query}$ (index $i$ to $\ell$ positions in $[M]$ plus a decoding state) and $\mathrm{dec}$. $\mathrm{QBounds}(t_K,t_P,t_Q)$ bounds the oracle calls of key generation, preprocessing and each query. $\mathrm{Correct}(B,\varepsilon)$: for every database $db$ and index $i$, decoding outputs $db_i$ with probability $\ge1-\varepsilon$ over $R$ and all coins. $\mathrm{view}(B,db,u)$ is the preprocessed database together with the positions read by $B_q$ queries to $u_1,\dots,u_{B_q}$ (one key, independent query coins). $\mathrm{Secure}(B,B_q,\delta)$: for every $db$ and all $u,v\in[N]^{B_q}$ differing in at most one coordinate, $\mathrm{sd}(\mathrm{view}(u),\mathrm{view}(v))\le\delta$. The adversary never queries the oracle.
--
--   **Split-key schemes (LMW25 Def 5.4).** $\mathrm{SplitScheme}(N,M,\ell)$ is oracle-free: key generation outputs $(sk_{prp},sk_{qry})$ with $sk_{qry}\in K_q$ finite, and $sk_{rnd}\in K_r$ is uniform and independent; preprocessing is a deterministic function of $sk_{prp}$ and $db$; queries see $(sk_{qry},sk_{rnd})$; decoding sees all keys. Correctness, views and $B_q$-query security ($\mathrm{SKSecure}$) are as above. $\mathrm{pkView}(db,i)$ additionally publishes $sk_{qry}$ for a single query to $i$; $\mathrm{pkDist}(db,i_0,i_1)=\mathrm{sd}(\mathrm{pkView}(db,i_0),\mathrm{pkView}(db,i_1))$, and $\mathrm{PKSecure}(\delta)$ bounds it by $\delta$ for all $db,i_0,i_1$ (LMW25 Def 5.9).
--
--   **Formalization Note** Security is statistical, non-adaptive and oracle-free, which is weaker than LMW25's notion, so every impossibility proved against it is stronger.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Black Box Crypto is Useless for Doubly Efficient PIR, https://eprint.iacr.org/2025/552 (Def 5.4, Lemmas 4.5, 5.5, 5.6, 5.8, 5.10, Thm 5.1, Cor 5.2); R. Canetti, J. Holmgren, S. Richelson, Towards Doubly Efficient Private Information Retrieval, TCC 2017, https://eprint.iacr.org/2017/568 (§4.4, Claim 4, Thms 2–3)

import Mathlib

/-!
# Two-round passive-server secret-key DEPIR, and its impossibility from black-box crypto

Information-theoretic model of the schemes in Lin–Mook–Wichs, *Black Box Crypto is Useless for
Doubly Efficient PIR* (eprint 2025/552, §§4.2 and 5), and of the bounds of Canetti–Holmgren–
Richelson (eprint 2017/568, §4.4) that it adapts.

* All randomness is uniform over finite types (`prob`); `sd` is statistical distance and
  `entropy` is Shannon entropy in bits of a random variable defined on uniform coins.
* `OA X Y α` is an adaptive oracle algorithm that queries an oracle `X → Y` and returns `α`;
  `OA.QB t` says it makes at most `t` queries on every path.
* An oracle `O : X → Y` is a *crypto oracle* `B^R` when `O x = (B x).run R` for a deterministic
  oracle program `B : X → OA D Bool Y` and a uniformly random function `R : D → Bool`
  (LMW25 Def 3.1). The *secret random function* (SRF) model is the case `B = srfOracle D`,
  i.e. `O = R`.
* `OScheme N M ℓ X Y` is a two-round passive-server SK-DEPIR relative to an oracle `X → Y`:
  the database has `N` bits, the preprocessed database `M` bits, and each query reads `ℓ`
  positions of it (locality `ℓ`). Security (`OScheme.Secure`) is statistical, against
  adversaries who see the preprocessed database and the positions read by `B` queries but have
  no access to the oracle; this is weaker than LMW25's security notion, which makes the
  impossibility theorems stronger.
* `SplitScheme N M ℓ` is a split-key SK-DEPIR (LMW25 Def 5.4): key generation outputs
  `(sk_prp, sk_qry)` together with an independent uniform `sk_rnd`; preprocessing sees only
  `sk_prp`, queries only `(sk_qry, sk_rnd)`. `pkDist` is the distinguishing distance when
  `sk_qry` is published (LMW25 Def 5.9).

Indices are `Fin N` and databases are `Fin N → Bool`. Security is non-adaptive (a fixed database
and fixed index sequences), again a weakening that strengthens the lower bounds.
-/

namespace CityLMW25

/-! ### Probability, statistical distance and entropy -/

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Probability that the random variable `X` (on uniform coins) takes the value `a`. -/
noncomputable def pmass {Ω α : Type*} [Fintype Ω] (X : Ω → α) (a : α) : ℝ :=
  prob fun ω => X ω = a

/-- Statistical (total variation) distance between the distributions of `X` and `Y`. -/
noncomputable def sd {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    (X : Ω₁ → α) (Y : Ω₂ → α) : ℝ :=
  (1 / 2) * ∑ a, |pmass X a - pmass Y a|

/-- Shannon entropy, in bits, of the random variable `X`. -/
noncomputable def entropy {Ω α : Type*} [Fintype Ω] [Fintype α] (X : Ω → α) : ℝ :=
  (∑ a, Real.negMulLog (pmass X a)) / Real.log 2

/-- Binary entropy function in bits, `h(p) = -p log₂ p - (1-p) log₂ (1-p)`. -/
noncomputable def hb (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- Hamming weight of a bit string. -/
def weight {N : ℕ} (x : Fin N → Bool) : ℕ := (Finset.univ.filter fun j => x j = true).card

/-! ### Oracle algorithms -/

/-- An adaptive oracle algorithm querying an oracle `X → Y` and returning a value in `α`. -/
inductive OA (X Y : Type) (α : Type) : Type
  | pure : α → OA X Y α
  | query : X → (Y → OA X Y α) → OA X Y α

namespace OA

variable {X Y D Z α β : Type}

/-- Run an oracle algorithm against the oracle `O`. -/
def run (O : X → Y) : OA X Y α → α
  | pure a => a
  | query x k => run O (k (O x))

/-- Sequential composition. -/
def bind : OA X Y α → (α → OA X Y β) → OA X Y β
  | pure a, f => f a
  | query x k, f => query x fun y => bind (k y) f

/-- Replace every oracle call `x` by the oracle program `B x`. -/
def inline (B : X → OA D Z Y) : OA X Y α → OA D Z α
  | pure a => pure a
  | query x k => bind (B x) fun y => inline B (k y)

/-- `A.QB t`: on every execution path `A` makes at most `t` oracle queries. -/
def QB : OA X Y α → ℕ → Prop
  | pure _, _ => True
  | query _ _, 0 => False
  | query _ k, t + 1 => ∀ y, QB (k y) t

end OA

/-- The secret random function oracle program: query `R` directly. -/
def srfOracle (D : Type) : D → OA D Bool Bool := fun x => OA.query x OA.pure

/-! ### Two-round passive-server SK-DEPIR relative to an oracle -/

/-- A two-round passive-server secret-key DEPIR relative to an oracle `X → Y`, for `N`-bit
databases, `M`-bit preprocessed databases and locality `ℓ`. Each algorithm takes uniform coins
from a finite type and may query the oracle adaptively.
* `keygen` samples the client key `k : K`;
* `prep k DB` outputs the preprocessed database;
* `query k i` outputs the `ℓ` positions to read and a decoding state;
* `dec k st i a` decodes the answer `a` (the bits at the requested positions). -/
structure OScheme (N M ℓ : ℕ) (X Y : Type) where
  K : Type
  St : Type
  CK : Type
  CP : Type
  CQ : Type
  CD : Type
  [instK : Fintype K]
  [instCK : Fintype CK]
  [instCP : Fintype CP]
  [instCQ : Fintype CQ]
  [instCD : Fintype CD]
  keygen : CK → OA X Y K
  prep : K → (Fin N → Bool) → CP → OA X Y (Fin M → Bool)
  query : K → Fin N → CQ → OA X Y ((Fin ℓ → Fin M) × St)
  dec : K → St → Fin N → (Fin ℓ → Bool) → CD → OA X Y Bool

attribute [instance] OScheme.instK OScheme.instCK OScheme.instCP OScheme.instCQ OScheme.instCD

namespace OScheme

variable {N M ℓ : ℕ} {X Y D : Type} [Fintype D] [DecidableEq D]

/-- Query bounds: key generation, preprocessing and each query make at most `tK`, `tP` and `tQ`
oracle calls respectively (decoding is unrestricted). -/
def QBounds (S : OScheme N M ℓ X Y) (tK tP tQ : ℕ) : Prop :=
  (∀ c, (S.keygen c).QB tK) ∧ (∀ k db c, (S.prep k db c).QB tP) ∧
    ∀ k i c, (S.query k i c).QB tQ

/-- `ε`-correctness relative to the crypto oracle `x ↦ (B x).run R`, `R : D → Bool` uniform:
for every database and index, the client outputs the right bit with probability `≥ 1 - ε`. -/
def Correct (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) (ε : ℝ) : Prop :=
  ∀ (db : Fin N → Bool) (i : Fin N),
    1 - ε ≤ prob fun w : (D → Bool) × S.CK × S.CP × S.CQ × S.CD =>
      let O : X → Y := fun x => (B x).run w.1
      let k := (S.keygen w.2.1).run O
      let dbt := (S.prep k db w.2.2.1).run O
      let qs := (S.query k i w.2.2.2.1).run O
      (S.dec k qs.2 i (fun j => dbt (qs.1 j)) w.2.2.2.2).run O = db i

/-- The server's view of `B` independent queries to the indices `u`: the preprocessed database
and the positions read by each query (the answers are determined by these). -/
def view (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) (db : Fin N → Bool) {Bq : ℕ}
    (u : Fin Bq → Fin N) :
    (D → Bool) × S.CK × S.CP × (Fin Bq → S.CQ) → (Fin M → Bool) × (Fin Bq → Fin ℓ → Fin M) :=
  fun w =>
    let O : X → Y := fun x => (B x).run w.1
    let k := (S.keygen w.2.1).run O
    ((S.prep k db w.2.2.1).run O, fun j => ((S.query k (u j) (w.2.2.2 j)).run O).1)

/-- `Bq`-query statistical `δ`-security: for every database, the views of two index sequences
of length `Bq` that differ in at most one position are `δ`-close. (Equivalently: `Bq - 1`
learning queries and one challenge query.) -/
def Secure (S : OScheme N M ℓ X Y) (B : X → OA D Bool Y) (Bq : ℕ) (δ : ℝ) : Prop :=
  ∀ (db : Fin N → Bool) (u v : Fin Bq → Fin N),
    (∀ j j', u j ≠ v j → u j' ≠ v j' → j = j') → sd (S.view B db u) (S.view B db v) ≤ δ

end OScheme

/-! ### Split-key SK-DEPIR -/

/-- A two-round passive-server split-key SK-DEPIR (LMW25 Def 5.4). Key generation outputs
`(sk_prp, sk_qry)`; `sk_rnd : Kr` is sampled uniformly and independently (non-correlation).
`prep` sees only `sk_prp`; `query` sees `(sk_qry, sk_rnd)`; `dec` sees all keys. -/
structure SplitScheme (N M ℓ : ℕ) where
  Kp : Type
  Kq : Type
  Kr : Type
  St : Type
  CK : Type
  CQ : Type
  CD : Type
  [instKq : Fintype Kq]
  [instKr : Fintype Kr]
  [instCK : Fintype CK]
  [instCQ : Fintype CQ]
  [instCD : Fintype CD]
  keygen : CK → Kp × Kq
  prep : Kp → (Fin N → Bool) → Fin M → Bool
  query : Kq → Kr → Fin N → CQ → (Fin ℓ → Fin M) × St
  dec : Kp → Kq → Kr → St → Fin N → (Fin ℓ → Bool) → CD → Bool

attribute [instance] SplitScheme.instKq SplitScheme.instKr SplitScheme.instCK
  SplitScheme.instCQ SplitScheme.instCD

namespace SplitScheme

variable {N M ℓ : ℕ}

/-- `ε`-correctness of a split-key scheme. -/
def Correct (S : SplitScheme N M ℓ) (ε : ℝ) : Prop :=
  ∀ (db : Fin N → Bool) (i : Fin N),
    1 - ε ≤ prob fun w : S.CK × S.Kr × S.CQ × S.CD =>
      let k := S.keygen w.1
      let qs := S.query k.2 w.2.1 i w.2.2.1
      S.dec k.1 k.2 w.2.1 qs.2 i (fun j => S.prep k.1 db (qs.1 j)) w.2.2.2 = db i

/-- Server view of `Bq` queries to the indices `u` (one key, fresh query coins per query). -/
def view (S : SplitScheme N M ℓ) (db : Fin N → Bool) {Bq : ℕ} (u : Fin Bq → Fin N) :
    S.CK × S.Kr × (Fin Bq → S.CQ) → (Fin M → Bool) × (Fin Bq → Fin ℓ → Fin M) :=
  fun w =>
    let k := S.keygen w.1
    (S.prep k.1 db, fun j => (S.query k.2 w.2.1 (u j) (w.2.2 j)).1)

/-- `Bq`-query statistical `δ`-security of a split-key scheme. -/
def SKSecure (S : SplitScheme N M ℓ) (Bq : ℕ) (δ : ℝ) : Prop :=
  ∀ (db : Fin N → Bool) (u v : Fin Bq → Fin N),
    (∀ j j', u j ≠ v j → u j' ≠ v j' → j = j') → sd (S.view db u) (S.view db v) ≤ δ

/-- The public-key view of one query to `i` (LMW25 Def 5.9): `sk_qry` is published together
with the preprocessed database and the positions read. -/
def pkView (S : SplitScheme N M ℓ) (db : Fin N → Bool) (i : Fin N) :
    S.CK × S.Kr × S.CQ → S.Kq × (Fin M → Bool) × (Fin ℓ → Fin M) :=
  fun w =>
    let k := S.keygen w.1
    (k.2, S.prep k.1 db, (S.query k.2 w.2.1 i w.2.2).1)

/-- Distinguishing distance between one query to `i₀` and one to `i₁` when `sk_qry` is public. -/
noncomputable def pkDist (S : SplitScheme N M ℓ) (db : Fin N → Bool) (i₀ i₁ : Fin N) : ℝ :=
  sd (S.pkView db i₀) (S.pkView db i₁)

/-- Statistical `δ`-security of the public-key (released `sk_qry`) variant. -/
def PKSecure (S : SplitScheme N M ℓ) (δ : ℝ) : Prop :=
  ∀ (db : Fin N → Bool) (i₀ i₁ : Fin N), S.pkDist db i₀ i₁ ≤ δ

end SplitScheme

end CityLMW25


