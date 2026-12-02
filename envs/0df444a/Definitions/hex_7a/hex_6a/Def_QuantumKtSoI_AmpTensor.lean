-- Prove2me | Definitions.hex_7a.hex_6a.Def_QuantumKtSoI_AmpTensor
-- name    : QuantumKtSoI_AmpTensor
-- status  : Definition
-- author  : @fl-39
-- created : 2026-12-01T18:00:33.920201+00:00
-- url     : https://prove2.me/theorems/7a6a76d5-a039-5d3a-a37d-310e5b72733b
-- title:
--   Tensor-product state representation for `ampCore`
-- statement:
--   Defines the configuration splicing map $\mathrm{ampSplice}$ and the $r$-fold tensor-product state $\mathrm{ampTensor}$ for the repetition machine `ampCore M r` in Lemma 3.10 of Myrisiotis (*Failure of Symmetry of Information for Quantum Computations*, STOC 2027 submission, pp. 25–29). Given a control state $q$, input string $x$, and $r$ independent branch vectors $V_0, \dots, V_{r-1}$ of $M$, $\mathrm{ampTensor}(M, r, q, x, V) = \sum_{C \in \prod_i \mathrm{supp}(V_i)} (\prod_i V_i(C_i))\,|\mathrm{ampSplice}(q, x, C)\rangle$.
-- source:
--   Myrisiotis, Failure of Symmetry of Information for Quantum Computations (STOC 2027 submission, held version sha256 6616571c...), pp. 25–29, Lemma 3.10

import Mathlib
import Definitions.hex_1e.hex_e3.Def_QuantumKtSoI_Desc
import Definitions.hex_1c.hex_fc.Def_QuantumKtSoI_RunSafe

open Classical

noncomputable section

namespace QuantumKtSoI

/-- Standard blank classical tape (`⊢` at cell `0`, `#` elsewhere). -/
def ampBlankTape : ℤ → Sym := fun j => if j = 0 then Sym.mark else Sym.blank

/-- Splicing `r` private copy configurations `C : Fin r → M.Config` into a configuration of
`ampCore M r` at control state `q` with external input `x` and blank external output tape. -/
def ampSplice (M : Machine) (r : ℕ+) (q : (ampCore M r).Q) (x : List Bool)
    (C : Fin r → M.Config) : (ampCore M r).Config where
  state := q
  cont := fun t =>
    match t with
    | Sum.inl () => stringTape x
    | Sum.inr (Sum.inl ()) => ampBlankTape
    | Sum.inr (Sum.inr (i, s)) => (C i).cont s
  head := fun t =>
    match t with
    | Sum.inl () => 0
    | Sum.inr (Sum.inl ()) => 0
    | Sum.inr (Sum.inr (i, s)) => (C i).head s

/-- The `r`-fold tensor product state of `ampCore M r` obtained by splicing `r` independent
copy state vectors `V : Fin r → (M.Config →₀ ℂ)` at control state `q` on input `x`. -/
def ampTensor (M : Machine) (r : ℕ+) (q : (ampCore M r).Q) (x : List Bool)
    (V : Fin r → (M.Config →₀ ℂ)) : (ampCore M r).Config →₀ ℂ :=
  ∑ C ∈ Fintype.piFinset (fun i => (V i).support),
    Finsupp.single (ampSplice M r q x C) (∏ i : Fin r, V i (C i))

end QuantumKtSoI


