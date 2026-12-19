-- Prove2me | Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy
-- name    : AirrW2AperiodicEnergy
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:20:37.181884+00:00
-- url     : https://prove2.me/theorems/8279c840-a3ea-5e02-9990-df46ddfe3fea
-- title:
--   Sign Words, Newman Words, Aperiodic Autocorrelation $C_k(w)$, and Fourth Moment $M_4(w)$
-- statement:
--   Pure integer definitions of finite $\{\pm 1\}$ sign words (`IsSignWord`), $\{0,1\}$ Newman words (`IsNewmanWord`), support weight `wordWeight`, aperiodic autocorrelation $C_k(w) = \sum_{i+k < n} w_i w_{i+k}$, sidelobe energy $E(w) = 2\sum_{k=1}^{n-1} C_k(w)^2$, and unnormalized fourth moment $M_4(w) = C_0(w)^2 + E(w)$.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-4MRA5QJP1G88Z9NP`](https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4MRA5QJP1G88Z9NP, https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-4MRA5QJP1G88Z9NP)
  Aperiodic Energy on Reflection Classes and Dense Supports — Theorem 4
  Apache-2.0 — Lluis Eriksson (2026)
-/

namespace AirrW2AperiodicEnergy

/-- A sign word of length `n` has all entries in `{+1, -1}`. -/
def IsSignWord {n : Nat} (w : Fin n → Int) : Prop :=
  ∀ i : Fin n, w i = 1 ∨ w i = -1

/-- A Newman word of length `n` has all entries in `{0, 1}`. -/
def IsNewmanWord {n : Nat} (u : Fin n → Int) : Prop :=
  ∀ i : Fin n, u i = 0 ∨ u i = 1

/-- Recursive prefix sum over `0, ..., m - 1`. -/
def sumPrefix {n : Nat} (f : Fin n → Int) : (m : Nat) → m ≤ n → Int
  | 0, _ => 0
  | m + 1, hm => sumPrefix f m (Nat.le_of_succ_le hm) + f ⟨m, hm⟩

/-- Total sum of a sequence `f : Fin n → Int`. -/
def sumAll {n : Nat} (f : Fin n → Int) : Int :=
  sumPrefix f n (Nat.le_refl n)

/-- Support weight `w = ∑ u_i` of a Newman `{0,1}`-word. -/
def wordWeight {n : Nat} (u : Fin n → Int) : Int :=
  sumAll u

/-- Aperiodic autocorrelation at lag `k`: `C_k(w) = ∑_{i + k < n} w_i * w_{i+k}`. -/
def autocorr {n : Nat} (w : Fin n → Int) (k : Nat) : Int :=
  sumAll (fun i : Fin n =>
    if h : i.val + k < n then w i * w ⟨i.val + k, h⟩ else 0)

/-- Aperiodic sidelobe energy `E(w) = 2 * ∑_{k = 1}^{n - 1} C_k(w)^2`. -/
def sidelobeEnergy {n : Nat} (w : Fin n → Int) : Int :=
  2 * sumAll (fun k : Fin n =>
    if k.val = 0 then 0 else autocorr w k.val * autocorr w k.val)

/-- Unnormalized fourth moment `M_4(w) = C_0(w)^2 + 2 ∑_{k=1}^{n-1} C_k(w)^2`. -/
def fourthMoment {n : Nat} (w : Fin n → Int) : Int :=
  autocorr w 0 * autocorr w 0 + sidelobeEnergy w

/-- Helper: prefix sum of a constant `1` equals `m`. -/
theorem sumPrefix_const_one {n : Nat} (f : Fin n → Int)
    (h1 : ∀ i : Fin n, f i = 1) : ∀ (m : Nat) (hm : m ≤ n), sumPrefix f m hm = (m : Int)
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [sumPrefix, sumPrefix_const_one f h1 m (Nat.le_of_succ_le hm), h1 ⟨m, hm⟩]
    omega

end AirrW2AperiodicEnergy


