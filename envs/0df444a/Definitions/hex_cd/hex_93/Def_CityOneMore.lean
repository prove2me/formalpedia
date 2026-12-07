-- Prove2me | Definitions.hex_cd.hex_93.Def_CityOneMore
-- name    : CityOneMore
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:40:47.262743+00:00
-- url     : https://prove2.me/theorems/cd935f45-3258-5dcc-9a76-5cff11a3ecd3
-- title:
--   One-more games in the ROM: chosen-/known-target inversion, blind FDH signatures, 2HashDH, ROS, and their fixed reductions
-- statement:
--   The model shared by every statement of the mission. Probabilities are uniform averages over finite types (`prob`). The secret-key operation is an automorphism $\varphi$ of a finite commutative group $G$ ($\varphi=f^{-1}$ with $f(x)=x^e$ for RSA; $\varphi(u)=u^k$ in a group of prime order). Adversaries are adaptive oracle computations (`OComp`, a free monad) with finite nonempty coins, run against stateful oracles (`OComp.run`); they are computationally unbounded and query budgets are enforced by the oracles (over-budget queries get `none`). The one-more oracle `omO` answers at most $m$ evaluations of $\varphi$ and, when `gap = true`, unlimited checks $[\varphi(a)=b]$. The file defines the chosen-target and known-target one-more games (`advCT`, `advKT`); Chaum's blinding and unblinding (`chaumBlind`, `chaumUnblind`) and the blindness game against a malicious concurrent signer (`blindWins`); the one-more unforgeability game of the blind FDH signature $\sigma=\varphi(H(M))$ with a uniform random oracle $H$ (`advOMUF`); the 2HashDH function $F(x)=H_2(x,\varphi(H_1(x)))$ and its one-more unpredictability game (`advOPRF`); the ROS problem (`rosValid`), the explicit attack `rosAttack` with query counting (`OComp.count`), Schnorr verification and the concurrent blind-Schnorr forger (`forgerChal`, `forgerOut`); and the fixed reductions `omufRed`, `ctktRed`, `ktAsCt`, `oprfRed`, defined before any adversary.
-- source:
--   M. Bellare, C. Namprempre, D. Pointcheval, M. Semanko, The One-More-RSA-Inversion Problems and the Security of Chaum's Blind Signature Scheme, J. Cryptology 16(3), 2003, https://eprint.iacr.org/2001/002; D. Chaum, Blind Signatures for Untraceable Payments, CRYPTO 1982, https://doi.org/10.1007/978-1-4757-0602-4_18; A. Boldyreva, Threshold Signatures, Multisignatures and Blind Signatures Based on the Gap-Diffie-Hellman-Group Signature Scheme, PKC 2003, https://doi.org/10.1007/3-540-36288-6_3; S. Jarecki, A. Kiayias, H. Krawczyk, Round-Optimal Password-Protected Secret Sharing and T-PAKE in the Password-Only Model, ASIACRYPT 2014, https://eprint.iacr.org/2014/650; C. P. Schnorr, Security of Blind Discrete Log Signatures against Interactive Attacks, ICICS 2001, https://doi.org/10.1007/3-540-45600-7_1; F. Benhamouda, T. Lepoint, J. Loss, M. Orrù, M. Raykova, On the (in)security of ROS, EUROCRYPT 2021, https://eprint.iacr.org/2020/945

import Mathlib

/-!
# One-more assumptions in the random-oracle model

* The secret map is an automorphism `φ : G ≃* G` of a finite commutative group. For RSA,
  `φ = f⁻¹` is the inverse of `f x = x ^ e` on `(ZMod N)ˣ`; for a group of prime order `p`
  with secret key `k`, `φ x = x ^ k`.
* The one-more oracle `omO` answers at most `m` evaluations of `φ` and, in a gap group
  (`gap = true`), unboundedly many checks `φ a = b`.
* Chosen-target (`advCT`) and known-target (`advKT`) one-more games (BNPS).
* Chaum's blinding, the blindness game against a malicious signer, and the one-more
  unforgeability game of the blind full-domain-hash signature `σ = φ(H(M))` (Chaum's blind
  RSA signature; Boldyreva's blind BLS signature when `gap = true`).
* The 2HashDH function `F(x) = H₂(x, φ(H₁(x)))` (JKK) and its one-more unpredictability game.
* The ROS problem over `ZMod p` and the attack of Benhamouda–Lepoint–Loss–Orrù–Raykova as
  an explicit oracle algorithm, with its use against concurrent blind Schnorr signing.
* Fixed reductions, defined before any adversary: `omufRed`, `ctktRed`, `ktAsCt`, `oprfRed`.

All randomness is uniform over finite types (`prob`); random oracles are uniformly random
functions between finite types; adversaries are computationally unbounded with finite
nonempty coin sets; query budgets are enforced by the game oracles (over-budget queries get
`none`).
-/

namespace CityOneMore

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle computations -/

/-- A computation with adaptive access to an oracle with queries `Q` and answers `R`. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

/-- Sequential composition. -/
def OComp.bind {Q R α β : Type} : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | .ret a, f => f a
  | .query q k, f => .query q (fun r => (k r).bind f)

/-- Run a computation against a stateful oracle `O`; returns the result and final state. -/
def OComp.run {Q R α S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => OComp.run O (k (O s q).1) (O s q).2

/-- Simulate the oracle of a computation by a stateful handler that may itself query an
outer oracle (used by reductions). -/
def OComp.sim {Q R Q' R' α S : Type} (h : S → Q → OComp Q' R' (R × S)) :
    OComp Q R α → S → OComp Q' R' (α × S)
  | .ret a, s => .ret (a, s)
  | .query q k, s => (h s q).bind (fun rs => OComp.sim h (k rs.1) rs.2)

/-- Run `f` on each element of a list, in order, and collect the results. -/
def OComp.mapL {Q R A B : Type} (f : A → OComp Q R B) : List A → OComp Q R (List B)
  | [] => .ret []
  | a :: as => (f a).bind fun b => (OComp.mapL f as).bind fun bs => .ret (b :: bs)

/-- An oracle adversary with finite nonempty coins `Ω`, input `I`, queries `Q`, answers `R`
and output `O`. -/
structure OAdv (I Q R O : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  comp : Ω → I → OComp Q R O

attribute [instance] OAdv.fintypeΩ OAdv.nonemptyΩ

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ## One-more games -/

/-- One-more queries: `.inl a` asks for `φ a`; `.inr (a, b)` asks whether `φ a = b`. -/
abbrev OMQ (G : Type) := G ⊕ (G × G)
/-- One-more answers: a value of `φ` (`none` past the budget), or a check bit. -/
abbrev OMR (G : Type) := Option G ⊕ Bool

/-- The one-more oracle. State = number of evaluations answered so far. At most `m`
evaluations of `φ` are answered. Check queries are answered truthfully iff `gap = true`
(always `false` otherwise) and are not counted. -/
def omO (gap : Bool) (φ : G ≃* G) (m : ℕ) : ℕ → OMQ G → OMR G × ℕ
  | c, .inl a => if c < m then (.inl (some (φ a)), c + 1) else (.inl none, c)
  | c, .inr (a, b) => (.inr (gap && decide (φ a = b)), c)

/-- Chosen-target adversary: input `n` targets; output an index map `π` and values `x`. -/
abbrev CTAdv (G : Type) (n m : ℕ) :=
  OAdv (Fin n → G) (OMQ G) (OMR G) ((Fin (m + 1) → Fin n) × (Fin (m + 1) → G))

/-- The chosen-target adversary wins: it outputs `φ` on `m + 1` distinct targets of its
choice among the `n` given ones (having obtained at most `m` evaluations of `φ`). -/
def ctWins (gap : Bool) (φ : G ≃* G) (n m : ℕ) (A : CTAdv G n m)
    (w : A.Ω × (Fin n → G)) : Prop :=
  let out := ((A.comp w.1 w.2).run (omO gap φ m) 0).1
  Function.Injective out.1 ∧ ∀ i, out.2 i = φ (w.2 (out.1 i))

/-- Chosen-target one-more advantage with `n` uniform targets and `m` evaluations
(BNPS: RSA-CTI; with `gap = true`, Boldyreva's chosen-target CDH in a gap group). -/
noncomputable def advCT (gap : Bool) (φ : G ≃* G) (n m : ℕ) (A : CTAdv G n m) : ℝ :=
  prob (ctWins gap φ n m A)

/-- Known-target adversary: input `m + 1` targets; output a value for each. -/
abbrev KTAdv (G : Type) (m : ℕ) := OAdv (Fin (m + 1) → G) (OMQ G) (OMR G) (Fin (m + 1) → G)

/-- The known-target adversary wins: it outputs `φ` on all `m + 1` targets. -/
def ktWins (gap : Bool) (φ : G ≃* G) (m : ℕ) (A : KTAdv G m)
    (w : A.Ω × (Fin (m + 1) → G)) : Prop :=
  ∀ i, ((A.comp w.1 w.2).run (omO gap φ m) 0).1 i = φ (w.2 i)

/-- Known-target one-more advantage with `m + 1` uniform targets and `m` evaluations
(BNPS: RSA-KTI[m]). -/
noncomputable def advKT (gap : Bool) (φ : G ≃* G) (m : ℕ) (A : KTAdv G m) : ℝ :=
  prob (ktWins gap φ m A)

/-- A known-target adversary used as a chosen-target adversary on `m + 1` targets. -/
def ktAsCt {m : ℕ} (A : KTAdv G m) : CTAdv G (m + 1) m where
  Ω := A.Ω
  comp w y := (A.comp w y).bind fun x => .ret (id, x)

/-! ### Chosen-target to known-target (BNPS), for `φ⁻¹ x = x ^ e`

Given known targets `ȳ₀, …, ȳ_m`, the reduction hands the chosen-target adversary the
targets `y_j = (∏ₖ ȳₖ ^ ρ j k) * (r j) ^ e` for uniform exponents `ρ j k ∈ {0, …, e-1}` and
uniform `r j ∈ G`, forwards all oracle queries, and solves the resulting linear system in
the exponent. -/

/-- The chosen targets built from the known targets `ybar`. -/
def ctktTargets (e : ℕ) {n m : ℕ} (ρ : Fin n → Fin (m + 1) → Fin e) (r : Fin n → G)
    (ybar : Fin (m + 1) → G) : Fin n → G :=
  fun j => (∏ k, ybar k ^ (ρ j k).val) * r j ^ e

/-- Solving step. With `C i k = ρ (π i) k` (an integer matrix), `d = det C` and
`z i = x i * (r (π i))⁻¹`, set `w k = ∏ᵢ (z i) ^ (adj C) k i` and output
`(w k) ^ a * (ybar k) ^ b` where `a * d + b * e = gcd d e` (Bézout). -/
def ctktSolve (e : ℕ) {n m : ℕ} (ρ : Fin n → Fin (m + 1) → Fin e) (r : Fin n → G)
    (ybar : Fin (m + 1) → G) (out : (Fin (m + 1) → Fin n) × (Fin (m + 1) → G)) :
    Fin (m + 1) → G :=
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun i k => ((ρ (out.1 i) k).val : ℤ)
  let d : ℤ := C.det
  fun k => (∏ i, (out.2 i * (r (out.1 i))⁻¹) ^ (C.adjugate k i)) ^ (Int.gcdA d e) *
    ybar k ^ (Int.gcdB d e)

/-- **The BNPS reduction** from the chosen-target to the known-target problem. Coins: the
adversary's coins, the exponents `ρ` and the blinding values `r`. Uses only the public
direction `x ↦ x ^ e`; oracle queries are forwarded one for one. -/
def ctktRed (e n m : ℕ) [NeZero e] (A : CTAdv G n m) : KTAdv G m where
  Ω := A.Ω × (Fin n → Fin (m + 1) → Fin e) × (Fin n → G)
  nonemptyΩ := ⟨(Classical.arbitrary _, fun _ _ => 0, fun _ => 1)⟩
  comp w ybar :=
    (A.comp w.1 (ctktTargets e w.2.1 w.2.2 ybar)).bind fun out =>
      .ret (ctktSolve e w.2.1 w.2.2 ybar out)

/-! ## Blind full-domain-hash signatures

Public key: `f = φ⁻¹` (RSA) with a random oracle `H : M → G`; the signature on `M` is
`φ (H M)`. Chaum's protocol: the user sends `z = H(M) * f r` for uniform `r`, the signer
returns `s = φ z`, the user outputs `s * r⁻¹`. From the signer's side the protocol is one
evaluation of `φ`. -/

/-- Chaum's blinding of the hash value `h` with randomness `r` (`f` is the public map). -/
def chaumBlind (f : G ≃* G) (h r : G) : G := h * f r

/-- Chaum's unblinding of the signer's reply `s`. -/
def chaumUnblind (s r : G) : G := s * r⁻¹

/-- A malicious signer in the blindness game: from its coins and the two blinded messages
it produces two replies, and later guesses from the users' outputs. -/
structure Signer (G : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  sign : Ω → G × G → G × G
  guess : Ω → G × G → Option (G × G) → Bool

attribute [instance] Signer.fintypeΩ Signer.nonemptyΩ

/-- Blindness game for Chaum's protocol with public map `f` and hash values `h0`, `h1` of
the two messages. Coins: the signer's coins, a bit `b` and blinding values `r0`, `r1`.
Session 1 is run on message `b`, session 2 on message `1 - b` (concurrently: the signer
sees both blinded messages before replying). If both unblinded signatures verify, the
signer receives them ordered by message (`σ(m₀), σ(m₁)`), otherwise `none`. The signer wins
if it guesses `b`. -/
def blindWins (f : G ≃* G) (h0 h1 : G) (S : Signer G) (w : S.Ω × Bool × G × G) : Prop :=
  let b := w.2.1
  let hb := if b then h1 else h0
  let hb' := if b then h0 else h1
  let z : G × G := (chaumBlind f hb w.2.2.1, chaumBlind f hb' w.2.2.2)
  let s := S.sign w.1 z
  let σ : G × G := (chaumUnblind s.1 w.2.2.1, chaumUnblind s.2 w.2.2.2)
  let res : Option (G × G) :=
    if f σ.1 = hb ∧ f σ.2 = hb' then some (if b then (σ.2, σ.1) else σ) else none
  S.guess w.1 z res = b

section BlindFDH

variable {M : Type} [Fintype M] [DecidableEq M]

/-- Blind-signature queries: `.inl M` asks `H(M)`; `.inr (.inl z)` is a signing session on
the blinded message `z`; `.inr (.inr (a, b))` is a check query (gap groups only). -/
abbrev BSQ (M G : Type) := M ⊕ OMQ G

/-- One-more-forgery oracle. State = (number of hash queries, number of signing sessions).
At most `qH` hash queries and `m` signing sessions are answered. -/
def bsO (gap : Bool) (φ : G ≃* G) (qH m : ℕ) (H : M → G) :
    ℕ × ℕ → BSQ M G → OMR G × (ℕ × ℕ)
  | (a, c), .inl x => if a < qH then (.inl (some (H x)), (a + 1, c)) else (.inl none, (a, c))
  | (a, c), .inr q => ((omO gap φ m c q).1, (a, (omO gap φ m c q).2))

/-- One-more forger: no input; outputs `m + 1` message-signature pairs. -/
abbrev OMUFAdv (M G : Type) (m : ℕ) := OAdv Unit (BSQ M G) (OMR G) (Fin (m + 1) → M × G)

/-- The one-more forger wins: `m + 1` valid signatures on distinct messages. -/
def omufWins (gap : Bool) (φ : G ≃* G) (qH m : ℕ) (A : OMUFAdv M G m)
    (w : A.Ω × (M → G)) : Prop :=
  let out := ((A.comp w.1 ()).run (bsO gap φ qH m w.2) (0, 0)).1
  Function.Injective (fun i => (out i).1) ∧ ∀ i, (out i).2 = φ (w.2 (out i).1)

/-- One-more unforgeability advantage against the blind FDH signature with at most `qH`
hash queries and `m` signing sessions, over the forger's coins and a uniform random oracle
`H : M → G`. -/
noncomputable def advOMUF (gap : Bool) (φ : G ≃* G) (qH m : ℕ) (A : OMUFAdv M G m) : ℝ :=
  prob (omufWins gap φ qH m A)

/-- Insert into a duplicate-free table (keeps first occurrences). -/
def ins {K : Type} [DecidableEq K] (T : List K) (x : K) : List K :=
  if x ∈ T then T else T ++ [x]

/-- Targets as a function on `ℕ` (`1` outside the range). -/
def tgt {n : ℕ} (y : Fin n → G) (j : ℕ) : G := if h : j < n then y ⟨j, h⟩ else 1

/-- Handler of `omufRed`. State = (table of distinct hashed messages, number of hash
queries). The `j`-th distinct hashed message gets the target `y j`; signing and check
queries are forwarded. -/
def omufH (qH : ℕ) (y : ℕ → G) :
    List M × ℕ → BSQ M G → OComp (OMQ G) (OMR G) (OMR G × (List M × ℕ))
  | (T, a), .inl x =>
    if a < qH then .ret (.inl (some (y ((ins T x).idxOf x))), (ins T x, a + 1))
    else .ret (.inl none, (T, a))
  | st, .inr q => .query q fun r => .ret (r, st)

/-- **The BNPS reduction** from the chosen-target problem with `qH + m + 1` targets to
one-more forgery. It runs the forger with `omufH`; then it hashes the `m + 1` output
messages itself and outputs their target indices together with the forged signatures. -/
def omufRed (qH m : ℕ) (A : OMUFAdv M G m) : CTAdv G (qH + m + 1) m where
  Ω := A.Ω
  comp w y :=
    ((A.comp w ()).sim (omufH qH (tgt y)) ([], 0)).bind fun r =>
      let T := (List.ofFn fun i => (r.1 i).1).foldl ins r.2.1
      .ret (fun i => ⟨T.idxOf (r.1 i).1 % (qH + m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
        fun i => (r.1 i).2)

end BlindFDH

/-! ## 2HashDH

`F(x) = H₂(x, φ(H₁(x)))` with random oracles `H₁ : X → G` and `H₂ : X × G → Y`
(JKK: `φ u = u ^ k` in a group of prime order). In the oblivious evaluation protocol the
client sends `a = H₁(x) ^ r`, the server returns `φ a`, the client unblinds with `r⁻¹`. A
malicious client therefore has an oracle for `φ`. -/

section OPRF

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- 2HashDH queries: `.inl x` asks `H₁(x)`; `.inr (.inl (x, u))` asks `H₂(x, u)`;
`.inr (.inr a)` is an evaluation session on the blinded element `a`. -/
abbrev OPQ (X G : Type) := X ⊕ (X × G) ⊕ G
/-- 2HashDH answers: a group element (`none` past the budget) or a value of `H₂`. -/
abbrev OPR (G Y : Type) := Option G ⊕ Y

/-- Oracle of the malicious client. State = (number of `H₁` queries, number of evaluation
sessions). At most `q1` queries to `H₁` and `m` sessions are answered; `H₂` is free. -/
def oprfO (φ : G ≃* G) (q1 m : ℕ) (H1 : X → G) (H2 : X × G → Y) :
    ℕ × ℕ → OPQ X G → OPR G Y × (ℕ × ℕ)
  | (a, c), .inl x => if a < q1 then (.inl (some (H1 x)), (a + 1, c)) else (.inl none, (a, c))
  | st, .inr (.inl p) => (.inr (H2 p), st)
  | (a, c), .inr (.inr u) =>
    if c < m then (.inl (some (φ u)), (a, c + 1)) else (.inl none, (a, c))

/-- Malicious client: no input; outputs `m + 1` input-output pairs. -/
abbrev OPRFAdv (X G Y : Type) (m : ℕ) := OAdv Unit (OPQ X G) (OPR G Y) (Fin (m + 1) → X × Y)

/-- The malicious client wins: correct values of `F` on `m + 1` distinct inputs. -/
def oprfWins (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m)
    (w : A.Ω × (X → G) × (X × G → Y)) : Prop :=
  let out := ((A.comp w.1 ()).run (oprfO φ q1 m w.2.1 w.2.2) (0, 0)).1
  Function.Injective (fun i => (out i).1) ∧
    ∀ i, (out i).2 = w.2.2 ((out i).1, φ (w.2.1 (out i).1))

/-- One-more unpredictability advantage of 2HashDH with at most `q1` queries to `H₁` and
`m` evaluation sessions, over the client's coins and uniform random oracles `H₁`, `H₂`. -/
noncomputable def advOPRF (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m) : ℝ :=
  prob (oprfWins φ q1 m A)

/-- Handler of `oprfRed`. State = (table of distinct `H₁` inputs, number of `H₁` queries,
list of `H₂` queries). `H₁` is programmed with the targets as in `omufH`; `H₂` is answered
with the reduction's own table `h2` and recorded; evaluation sessions are forwarded. -/
def oprfH (q1 : ℕ) (y : ℕ → G) (h2 : X × G → Y) :
    List X × ℕ × List (X × G) → OPQ X G →
      OComp (OMQ G) (OMR G) (OPR G Y × (List X × ℕ × List (X × G)))
  | (T, a, L), .inl x =>
    if a < q1 then .ret (.inl (some (y ((ins T x).idxOf x))), (ins T x, a + 1, L))
    else .ret (.inl none, (T, a, L))
  | (T, a, L), .inr (.inl p) => .ret (.inr (h2 p), (T, a, L ++ [p]))
  | st, .inr (.inr u) =>
    .query (.inl u) fun r =>
      match r with
      | .inl o => .ret (.inl o, st)
      | .inr _ => .ret (.inl none, st)

/-- Search the candidates for `φ t` with the check oracle (`1` if none passes). -/
def findChecked (t : G) : List G → OComp (OMQ G) (OMR G) G
  | [] => .ret 1
  | u :: us =>
    .query (.inr (t, u)) fun r =>
      match r with
      | .inr true => .ret u
      | _ => findChecked t us

/-- **Reduction** from the chosen-target gap problem with `q1 + m + 1` targets to one-more
prediction of 2HashDH. Coins: the client's coins and a table `h2` for `H₂`. It runs the
client with `oprfH`, programs `H₁` on the `m + 1` output inputs, and for each output input
`x` searches the recorded `H₂` queries `(x, u)` for one with `φ(H₁ x) = u`, using its
check oracle. -/
def oprfRed [Nonempty Y] (q1 m : ℕ) (A : OPRFAdv X G Y m) : CTAdv G (q1 + m + 1) m where
  Ω := A.Ω × (X × G → Y)
  comp w y :=
    ((A.comp w.1 ()).sim (oprfH q1 (tgt y) w.2) ([], 0, [])).bind fun r =>
      let T := (List.ofFn fun i => (r.1 i).1).foldl ins r.2.1
      (OComp.mapL (fun i : Fin (m + 1) =>
          findChecked (tgt y (T.idxOf (r.1 i).1))
            ((r.2.2.2.filter fun p => decide (p.1 = (r.1 i).1)).map Prod.snd))
        (List.finRange (m + 1))).bind fun us =>
      .ret (fun i => ⟨T.idxOf (r.1 i).1 % (q1 + m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
        fun i => us.getD i.val 1)

end OPRF

/-! ## ROS and concurrent blind Schnorr signatures -/

/-- Vectors of length `ℓ` over `ZMod p`. -/
abbrev RVec (p ℓ : ℕ) := Fin ℓ → ZMod p

/-- A solution of the ROS problem in dimension `ℓ` for the function `h`: `ℓ + 1` distinct
vectors `ρ i` and one vector `c` with `h (ρ i) = ⟨ρ i, c⟩` for all `i`. -/
def rosValid {p ℓ : ℕ} (h : RVec p ℓ → ZMod p) (ρ : Fin (ℓ + 1) → RVec p ℓ)
    (c : RVec p ℓ) : Prop :=
  Function.Injective ρ ∧ ∀ i, h (ρ i) = ∑ j, ρ i j * c j

/-- **The ROS attack** (Benhamouda–Lepoint–Loss–Orrù–Raykova) as an oracle algorithm.
Query `h (e_j)` and `h (2 e_j)` for every `j`, giving `c⁰ j = h (e_j)` and
`c¹ j = h (2 e_j) / 2`. If `c⁰ j = c¹ j` for some `j`, output `e_0, …, e_{ℓ-1}, 2 e_j` and
`c⁰`. Otherwise query `ρ* = (2 ^ j / (c¹ j - c⁰ j))_j`, let
`y = h ρ* - ∑ⱼ 2 ^ j * c⁰ j / (c¹ j - c⁰ j)` with binary digits `bⱼ`, and output the
vectors `(1 + bⱼ) e_j`, `ρ*` and `c j = c^{bⱼ} j`. -/
def rosAttack (p ℓ : ℕ) :
    OComp (RVec p ℓ) (ZMod p) ((Fin (ℓ + 1) → RVec p ℓ) × RVec p ℓ) :=
  (OComp.mapL (fun j : Fin ℓ => OComp.query (Pi.single j 1) OComp.ret)
    (List.finRange ℓ)).bind fun as =>
  (OComp.mapL (fun j : Fin ℓ => OComp.query (Pi.single j 2) OComp.ret)
    (List.finRange ℓ)).bind fun bs =>
  let c0 : RVec p ℓ := fun j => as.getD j.val 0
  let c1 : RVec p ℓ := fun j => bs.getD j.val 0 * (2 : ZMod p)⁻¹
  match (List.finRange ℓ).find? (fun j => decide (c0 j = c1 j)) with
  | some j0 =>
    .ret (fun i => if h : i.val < ℓ then Pi.single ⟨i.val, h⟩ 1 else Pi.single j0 2, c0)
  | none =>
    let ρs : RVec p ℓ := fun j => 2 ^ j.val * (c1 j - c0 j)⁻¹
    .query ρs fun t =>
      let y : ZMod p := t - ∑ j, 2 ^ j.val * c0 j * (c1 j - c0 j)⁻¹
      .ret (fun i => if h : i.val < ℓ then
            Pi.single ⟨i.val, h⟩ (if y.val.testBit i.val then 2 else 1) else ρs,
        fun j => if y.val.testBit j.val then c1 j else c0 j)

/-- Run an oracle algorithm on the function `h`, counting its queries. -/
def OComp.count {Q R α : Type} (h : Q → R) (c : OComp Q R α) : α × ℕ :=
  c.run (fun (s : ℕ) q => (h q, s + 1)) 0

/-- Schnorr verification in a group with base `g` and public key `X`: the signature
`(R, s)` on `msg` is valid iff `g ^ s = R * X ^ Hs(R, msg)`. -/
def schnorrVerify {p : ℕ} {M : Type} (g X : G) (Hs : G × M → ZMod p) (msg : M)
    (sig : G × ZMod p) : Prop :=
  g ^ sig.2.val = sig.1 * X ^ (Hs (sig.1, msg)).val

/-- The combined commitment `∏ⱼ (R j) ^ (ρ j)`. -/
def rosComb {p ℓ : ℕ} (R : Fin ℓ → G) (ρ : RVec p ℓ) : G := ∏ j, R j ^ (ρ j).val

/-- The ROS function induced by `ℓ` open signing sessions with commitments `R`: the vector
`ρ` is mapped to the Schnorr hash of the combined commitment and the message `μ ρ`. -/
def rosOracle {p ℓ : ℕ} {M : Type} (Hs : G × M → ZMod p) (μ : RVec p ℓ → M)
    (R : Fin ℓ → G) (ρ : RVec p ℓ) : ZMod p :=
  Hs (rosComb R ρ, μ ρ)

/-- Challenges sent by the concurrent forger in the `ℓ` open sessions, computed from the
signer's commitments `R` only. -/
def forgerChal {p ℓ : ℕ} {M : Type} (Hs : G × M → ZMod p) (μ : RVec p ℓ → M)
    (R : Fin ℓ → G) : RVec p ℓ :=
  ((rosAttack p ℓ).count (rosOracle Hs μ R)).1.2

/-- The `ℓ + 1` forgeries output by the concurrent forger from the signer's responses `s`:
message `μ (ρ i)` with signature `(∏ⱼ (R j) ^ (ρ i j), ∑ⱼ ρ i j * s j)`. -/
def forgerOut {p ℓ : ℕ} {M : Type} (Hs : G × M → ZMod p) (μ : RVec p ℓ → M)
    (R : Fin ℓ → G) (s : RVec p ℓ) : Fin (ℓ + 1) → M × (G × ZMod p) :=
  fun i =>
    let ρ := ((rosAttack p ℓ).count (rosOracle Hs μ R)).1.1 i
    (μ ρ, (rosComb R ρ, ∑ j, ρ j * s j))

end CityOneMore


