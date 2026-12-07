-- Prove2me | Definitions.hex_94.hex_83.Def_CityEDL
-- name    : CityEDL
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T22:24:12.350755+00:00
-- url     : https://prove2.me/theorems/9483efd1-32c5-5feb-8383-9f7a4a698cf3
-- title:
--   EDL signatures and the Goh–Jarecki reduction to CDH
-- statement:
--   EDL signatures (Goh–Jarecki 2003) in the random-oracle model over $G=\langle g\rangle$ of order $p$, with salts uniform on a nonempty finite type $R$.
--
--   - `EDLProg`: an adaptive forger program with $H_1(m,\rho)$ queries, $H_2(h,Y,u,v)$ queries, signing queries and a final forgery $(m,(\rho,Y,u,v,s))$; `Within q₁ q₂ qS` bounds the queries on every branch.
--   - `h1Query`, `h2Query`: lazily sampled oracles $H_1:M\times R\to G$ (fresh answer $g^t$, $t\leftarrow\mathbb Z_p$) and $H_2:G^4\to C$, from tables shared by the forger, the signer and verification.
--   - `runReal`: signing $m$ with key $x$: $\rho\leftarrow R$, $h=H_1(m,\rho)$, $Y=h^x$, $r\leftarrow\mathbb Z_p$, $e=H_2(h,Y,g^r,h^r)$, signature $(\rho,Y,g^r,h^r,r+ex)$.
--   - `edlEUFGame`: $x\leftarrow\mathbb Z_p$, $X=g^x$; win iff the forgery passes the Chaum–Pedersen check `cpAccepts g h X Y u v e s` with $h=H_1(m,\rho)$, $e=H_2(h,Y,u,v)$, and $m$ was never signed.
--   - `runSim` on a CDH input $(A,B)$: fresh $H_1$ answers $Bg^t$ (recording $t$); a signing query samples $\rho,t,e,s$, sets $h=g^t$, $Y=A^t$, $u=g^sA^{-e}$, $v=h^sY^{-e}$ and programs $H_1(m,\rho):=g^t$ and $H_2(h,Y,u,v):=e$ unless already set.
--   - `edlSimRun`, `edlSimGame`: the simulated game on public key $X=A$.
--   - `edlRed`: the CDH adversary that on $(A,B)$ runs the simulation and, on a valid forgery whose $H_1$ entry is $Bg^t$, outputs $YA^{-t}$ (otherwise $1$).
-- source:
--   Goh–Jarecki, EUROCRYPT 2003; https://cryptology.city/Reductions/prime-order-cdh-to-edl-signature-gj03

import Definitions.hex_cd.hex_b3.Def_CityKW

/-!
# EDL signatures: a tight reduction from CDH (Goh–Jarecki 2003)

Built on `Definitions.Def_CityKW` (Chaum–Pedersen verifier `cpAccepts`) and the conventions of
`Definitions.Def_CryptologyCity_DLogGames`: one fixed group `G` with generator `g` of order `p`,
exponents in `ZMod p`, `g^x` is `g ^ x.val`, adversaries are arbitrary `PMF`-valued functions,
challenges uniform on a nonempty finite set `C ⊆ ℤ_p`. Salts are uniform on a nonempty finite
type `R`.

* Secret key `x`, public key `X = g^x`. Two random oracles, both lazily sampled from tables
  shared by the forger and the signing oracle: `H₁ : M × R → G` (a fresh answer is `g^t` for
  `t ← ℤ_p`) and `H₂ : G⁴ → C`.
* Signing `m`: `ρ ← R`, `h = H₁(m, ρ)`, `Y = h^x`, `r ← ℤ_p`, `(u, v) = (g^r, h^r)`,
  `e = H₂(h, Y, u, v)`, `s = r + e x`; the signature is `(ρ, Y, u, v, s)`.
* Verification of `(ρ, Y, u, v, s)` on `m`: `h = H₁(m, ρ)`, `e = H₂(h, Y, u, v)` and
  `cpAccepts g h X Y u v e s` (a Chaum–Pedersen proof that `log_g X = log_h Y`).
* `edlRed`: the fixed reduction to CDH. On `(A, B)` it runs the forger on `X = A` with a
  simulated signing oracle (`EDLProg.runSim`): fresh `H₁` answers are `B g^t` (recording `t`),
  a signing query picks a fresh salt, programs `H₁(m, ρ) := g^t` and `H₂` (Chaum–Pedersen
  simulator), and sets `Y = A^t`. On a valid forgery whose `H₁` value is `B g^t` it outputs
  `Y (A^t)⁻¹`.
-/

open scoped ENNReal

universe u v w

namespace CityEDL

open CryptologyCity CityKW

variable {G : Type u} [Group G]

/-- A deterministic forger program. `hash₁ m ρ k` asks `H₁(m, ρ)`; `hash₂ h Y u v k` asks
`H₂(h, Y, u, v)`; `sign m k` asks for a signature on `m`; `done m ρ Y u v s` outputs the forgery
`(m, (ρ, Y, u, v, s))`. -/
inductive EDLProg (G : Type u) (M : Type v) (R : Type w) (p : ℕ) : Type (max u v w)
  | done (m : M) (ρ : R) (Y u' w' : G) (s : ZMod p) : EDLProg G M R p
  | hash₁ (m : M) (ρ : R) (k : G → EDLProg G M R p) : EDLProg G M R p
  | hash₂ (h Y u' w' : G) (k : ZMod p → EDLProg G M R p) : EDLProg G M R p
  | sign (m : M) (k : R × G × G × G × ZMod p → EDLProg G M R p) : EDLProg G M R p

namespace EDLProg

variable {M : Type v} {R : Type w} {p : ℕ}

/-- `P.Within q₁ q₂ qS`: on every branch, at most `q₁` `H₁` queries, `q₂` `H₂` queries and
`qS` signing queries. -/
def Within : EDLProg G M R p → ℕ → ℕ → ℕ → Prop
  | done .., _, _, _ => True
  | hash₁ _ _ k, q₁, q₂, qS => 0 < q₁ ∧ ∀ h, (k h).Within (q₁ - 1) q₂ qS
  | hash₂ _ _ _ _ k, q₁, q₂, qS => 0 < q₂ ∧ ∀ e, (k e).Within q₁ (q₂ - 1) qS
  | sign _ k, q₁, q₂, qS => 0 < qS ∧ ∀ σ, (k σ).Within q₁ q₂ (qS - 1)

end EDLProg

variable {M : Type v} {R : Type w}

/-- `H₂` table: points `(h, Y, u, v)` with their answers. -/
abbrev H2Table (G : Type u) (p : ℕ) := List ((G × G × G × G) × ZMod p)

/-- One lazily sampled `H₂` query. -/
noncomputable def h2Query [DecidableEq G] {p : ℕ} (C : Finset (ZMod p)) (hC : C.Nonempty)
    (T : H2Table G p) (y : G × G × G × G) : PMF (ZMod p × H2Table G p) :=
  match T.lookup y with
  | some e => PMF.pure (e, T)
  | none => (PMF.uniformOfFinset C hC).map fun e => (e, (y, e) :: T)

/-- `H₁` table of the real game: points `(m, ρ)` with their answers. -/
abbrev H1Table (G : Type u) (M : Type v) (R : Type w) := List ((M × R) × G)

/-- One lazily sampled `H₁` query in the real game: a fresh answer is `g^t`, `t ← ℤ_p`. -/
noncomputable def h1Query [DecidableEq M] [DecidableEq R] (g : G) (p : ℕ) [NeZero p]
    (T : H1Table G M R) (y : M × R) : PMF (G × H1Table G M R) :=
  match T.lookup y with
  | some h => PMF.pure (h, T)
  | none => (PMF.uniformOfFintype (ZMod p)).map fun t => (g ^ t.val, (y, g ^ t.val) :: T)

/-- State of a real execution: both tables and the signed messages. -/
abbrev RealState (G : Type u) (M : Type v) (R : Type w) (p : ℕ) :=
  H1Table G M R × H2Table G p × List M

/-- Real execution with secret key `x`. A signing query on `m` samples `ρ ← R`, queries
`h = H₁(m, ρ)`, sets `Y = h^x`, samples `r ← ℤ_p`, queries `e = H₂(h, Y, g^r, h^r)` and answers
`(ρ, Y, g^r, h^r, r + e x)`. Returns the forgery and the final state. -/
noncomputable def EDLProg.runReal [DecidableEq G] [DecidableEq M] [DecidableEq R] [Fintype R]
    [Nonempty R] (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (x : ZMod p) :
    EDLProg G M R p → RealState G M R p → PMF ((M × R × G × G × G × ZMod p) × RealState G M R p)
  | .done m ρ Y u' w' s, S => PMF.pure ((m, ρ, Y, u', w', s), S)
  | .hash₁ m ρ k, S => (h1Query g p S.1 (m, ρ)).bind fun hT =>
      (k hT.1).runReal g p C hC x (hT.2, S.2)
  | .hash₂ h Y u' w' k, S => (h2Query C hC S.2.1 (h, Y, u', w')).bind fun eT =>
      (k eT.1).runReal g p C hC x (S.1, eT.2, S.2.2)
  | .sign m k, S => (PMF.uniformOfFintype R).bind fun ρ =>
      (h1Query g p S.1 (m, ρ)).bind fun hT =>
        (PMF.uniformOfFintype (ZMod p)).bind fun r =>
          (h2Query C hC S.2.1 (hT.1, hT.1 ^ x.val, g ^ r.val, hT.1 ^ r.val)).bind fun eT =>
            (k (ρ, hT.1 ^ x.val, g ^ r.val, hT.1 ^ r.val, r + eT.1 * x)).runReal g p C hC x
              (hT.2, eT.2, m :: S.2.2)

/-- A forger: on the public key `X`, a distribution over forger programs. -/
abbrev EDLForger (G : Type u) (M : Type v) (R : Type w) (p : ℕ) := G → PMF (EDLProg G M R p)

/-- $\mathrm{Game}^{\mathrm{euf\text{-}cma}}$ for EDL in the ROM: `x ← ℤ_p`, `X = g^x`; run
the forger from empty tables; on the forgery `(m, (ρ, Y, u, v, s))` query `h = H₁(m, ρ)` and
`e = H₂(h, Y, u, v)` with the same tables, and win iff `cpAccepts g h X Y u v e s` and `m` was
never signed. -/
noncomputable def edlEUFGame [DecidableEq G] [DecidableEq M] [DecidableEq R] [Fintype R]
    [Nonempty R] (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : EDLForger G M R p) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod p)).bind fun x =>
    (A (g ^ x.val)).bind fun P =>
      (P.runReal g p C hC x ([], [], [])).bind fun out =>
        (h1Query g p out.2.1 (out.1.1, out.1.2.1)).bind fun hT =>
          (h2Query C hC out.2.2.1 (hT.1, out.1.2.2.1, out.1.2.2.2.1, out.1.2.2.2.2.1)).map
            fun eT =>
              cpAccepts g hT.1 (g ^ x.val) out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2.1 eT.1
                  out.1.2.2.2.2.2 && !(out.2.2.2.contains out.1.1)

/-- $\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathcal A} :=
\Pr[\mathrm{Game}^{\mathrm{euf\text{-}cma}}_{\mathcal A} = 1]$. -/
noncomputable def edlEUFAdv [DecidableEq G] [DecidableEq M] [DecidableEq R] [Fintype R]
    [Nonempty R] (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (A : EDLForger G M R p) : ℝ≥0∞ :=
  edlEUFGame g p C hC A true

/-- `H₁` table of the simulation: each point `(m, ρ)` records its answer, an exponent `t` and a
flag: `true` if the answer is `B g^t` (a hash query), `false` if it is `g^t` (programmed by a
signing query). -/
abbrev SimH1Table (G : Type u) (M : Type v) (R : Type w) (p : ℕ) :=
  List ((M × R) × G × ZMod p × Bool)

/-- One `H₁` query in the simulation on CDH input `B`: the recorded entry if present, otherwise
`t ← ℤ_p` and the fresh answer `B g^t`, recorded with flag `true`. -/
noncomputable def simH1Query [DecidableEq M] [DecidableEq R] (g B : G) (p : ℕ) [NeZero p]
    (T : SimH1Table G M R p) (y : M × R) : PMF ((G × ZMod p × Bool) × SimH1Table G M R p) :=
  match T.lookup y with
  | some ent => PMF.pure (ent, T)
  | none => (PMF.uniformOfFintype (ZMod p)).map fun t =>
      ((B * g ^ t.val, t, true), (y, B * g ^ t.val, t, true) :: T)

/-- State of a simulated execution. -/
abbrev SimState (G : Type u) (M : Type v) (R : Type w) (p : ℕ) :=
  SimH1Table G M R p × H2Table G p × List M

/-- Simulated execution on CDH input `(A, B)` (public key `X = A`), without the secret key.
`H₁` queries use `simH1Query`, `H₂` queries are lazily sampled. A signing query on `m` samples
`ρ ← R`, `t ← ℤ_p`, `e ← C`, `s ← ℤ_p`, sets `h = g^t`, `Y = A^t`, `u = g^s (A^e)⁻¹`,
`v = h^s (Y^e)⁻¹`, answers `(ρ, Y, u, v, s)`, programs `H₁(m, ρ) := g^t` (flag `false`) unless
`(m, ρ)` is already recorded, and programs `H₂(h, Y, u, v) := e` unless that point is already
recorded. -/
noncomputable def EDLProg.runSim [DecidableEq G] [DecidableEq M] [DecidableEq R] [Fintype R]
    [Nonempty R] (g A B : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty) :
    EDLProg G M R p → SimState G M R p → PMF ((M × R × G × G × G × ZMod p) × SimState G M R p)
  | .done m ρ Y u' w' s, S => PMF.pure ((m, ρ, Y, u', w', s), S)
  | .hash₁ m ρ k, S => (simH1Query g B p S.1 (m, ρ)).bind fun hT =>
      (k hT.1.1).runSim g A B p C hC (hT.2, S.2)
  | .hash₂ h Y u' w' k, S => (h2Query C hC S.2.1 (h, Y, u', w')).bind fun eT =>
      (k eT.1).runSim g A B p C hC (S.1, eT.2, S.2.2)
  | .sign m k, S => (PMF.uniformOfFintype R).bind fun ρ =>
      (PMF.uniformOfFintype (ZMod p)).bind fun t =>
        (PMF.uniformOfFinset C hC).bind fun e =>
          (PMF.uniformOfFintype (ZMod p)).bind fun s =>
            (k (ρ, A ^ t.val, g ^ s.val * (A ^ e.val)⁻¹,
                (g ^ t.val) ^ s.val * ((A ^ t.val) ^ e.val)⁻¹, s)).runSim g A B p C hC
              ((match S.1.lookup (m, ρ) with
                | some _ => S.1
                | none => ((m, ρ), g ^ t.val, t, false) :: S.1),
               (match S.2.1.lookup (g ^ t.val, A ^ t.val, g ^ s.val * (A ^ e.val)⁻¹,
                    (g ^ t.val) ^ s.val * ((A ^ t.val) ^ e.val)⁻¹) with
                | some _ => S.2.1
                | none => ((g ^ t.val, A ^ t.val, g ^ s.val * (A ^ e.val)⁻¹,
                    (g ^ t.val) ^ s.val * ((A ^ t.val) ^ e.val)⁻¹), e) :: S.2.1),
               m :: S.2.2)

/-- Outcome of the simulated game on `(A, B)`: run the forger on `X = A` in simulation from
empty tables, then query `H₁(m, ρ)` and `H₂(h, Y, u, v)` on the forgery. Returns whether the
forgery is valid (`cpAccepts g h A Y u v e s` and `m` never signed), together with the `H₁`
entry `(h, t, flag)` and `Y`. -/
noncomputable def edlSimRun [DecidableEq G] [DecidableEq M] [DecidableEq R] [Fintype R]
    [Nonempty R] (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (F : EDLForger G M R p) (A B : G) : PMF (Bool × (G × ZMod p × Bool) × G) :=
  (F A).bind fun P =>
    (P.runSim g A B p C hC ([], [], [])).bind fun out =>
      (simH1Query g B p out.2.1 (out.1.1, out.1.2.1)).bind fun hT =>
        (h2Query C hC out.2.2.1 (hT.1.1, out.1.2.2.1, out.1.2.2.2.1, out.1.2.2.2.2.1)).map
          fun eT =>
            (cpAccepts g hT.1.1 A out.1.2.2.1 out.1.2.2.2.1 out.1.2.2.2.2.1 eT.1
                out.1.2.2.2.2.2 && !(out.2.2.2.contains out.1.1), hT.1, out.1.2.2.1)

/-- The simulated game on `(A, B)`: whether the simulated forgery is valid. -/
noncomputable def edlSimGame [DecidableEq G] [DecidableEq M] [DecidableEq R] [Fintype R]
    [Nonempty R] (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (F : EDLForger G M R p) (A B : G) : PMF Bool :=
  (edlSimRun g p C hC F A B).map Prod.fst

/-- The reduction from an EDL forger to CDH. On `(A, B)` it runs `edlSimRun`; if the forgery
is valid and its `H₁` entry is `(B g^t, t, true)`, it outputs `Y (A^t)⁻¹`, and otherwise `1`. -/
noncomputable def edlRed [DecidableEq G] [DecidableEq M] [DecidableEq R] [Fintype R]
    [Nonempty R] (g : G) (p : ℕ) [NeZero p] (C : Finset (ZMod p)) (hC : C.Nonempty)
    (F : EDLForger G M R p) : CDHAdversary G := fun A B =>
  (edlSimRun g p C hC F A B).map fun o =>
    if o.1 = true ∧ o.2.1.2.2 = true then o.2.2 * (A ^ o.2.1.2.1.val)⁻¹ else 1

end CityEDL


