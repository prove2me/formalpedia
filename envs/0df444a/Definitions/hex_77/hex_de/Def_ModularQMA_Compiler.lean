-- Prove2me | Definitions.hex_77.hex_de.Def_ModularQMA_Compiler
-- name    : ModularQMA_Compiler
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:02.637368+00:00
-- url     : https://prove2.me/theorems/77de1f81-dfee-5092-92f1-562ee8c7c0aa
-- title:
--   The communication-compression compiler of §5.4
-- statement:
--   The compiled verifier for a normal-form verifier, instantiated with a succinct commitment $\mathrm{Com}$, a state-preserving AoK scheme and chosen-input committed SFS protocols for the concatenated commitments: it samples the seed $s$ and the commitment key and sends the key; for $i=1,\dots,r-1$ it receives $c_i$, runs the AoK of an opening of $c_i$ and the chosen-input committed SFS for $f_i$ with parameter $\varepsilon^2$, its input $s$ and the commitment $(c_1,\dots,c_i)$; it receives $c_r$, runs the AoK of an opening, sends $s$, receives $z$, runs the AoK of knowledge of $(m_1,\dots,m_r)$ with $c_i=\mathrm{Com}(m_i)$ and $f_r(s,m_1,\dots,m_r)=z$, and outputs $z$ if all sub-protocols accept, $\bot$ otherwise.
--
--   **Formalization Note** The text's "parameter $O(\varepsilon^2)$" is instantiated as $\varepsilon^2$; the verifier stops at the first rejected sub-protocol, which does not change its output.
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, §5.4, pp. 33–34

import Mathlib
import Definitions.hex_e8.hex_99.Def_ModularQMA_Arguments
import Definitions.hex_3e.hex_8b.Def_ModularQMA_SFS

set_option autoImplicit false

/-!
# The communication-compression compiler of §5.4

Bartusek–Liu–Malavolta, arXiv:2606.10408v1, §5.4 (pp. 33–34). The compiler is instantiated with
a succinct commitment `Com`, a state-preserving succinct AoK scheme and, for every list of message
lengths `ℓs`, a chosen-input committed SFS protocol for the concatenated commitment
`Com(m₁) ‖ … ‖ Com(m_i)` (footnote 5). The input protocol is in the normal form of §5.4.

The compiled verifier: it samples the seed `s` of the original verifier and the commitment key,
and sends the key; for `i = 1, …, r − 1` it receives `c_i` (= `Com(m_i)`), runs the AoK of an
opening of `c_i`, and runs the chosen-input committed SFS for `f_i` with parameter `ε²` (the
`O(ε²)` of the text), its input `s` and the commitment `(c₁, …, c_i)`; it receives `c_r`, runs the
AoK of an opening, sends `s`, receives `z`, runs the AoK of knowledge of `(m₁, …, m_r)` with
`c_i = Com(m_i)` and `f_r(s, m₁, …, m_r) = z`, and outputs `z` if all sub-protocols accept,
`⊥` otherwise (it stops at the first rejection, which does not change its output).
-/

noncomputable section

namespace ModularQMA

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable)

/-- The function of the `i`-th verifier message (`1 ≤ i < r`) as an SFS function
`f_i(s, (m₁, …, m_i))`: `x = s` (`seedLen` bits), `y = m₁ ‖ … ‖ m_i`. -/
def NFVer.sfsFun (V : NFVer) (i : ℕ) : SFSFun :=
  ⟨V.seedLen, ((List.range i).map V.msgLen).sum, (V.f (i - 1)).outs.length, V.f (i - 1)⟩

/-- The relation of the final AoK (instance `(λ, key, f_r, s, (c₁, …, c_r), z)`, witness
`(m₁, …, m_r)`): `c_i = Com(m_i)` for all `i` and `f_r(s, m₁, …, m_r) = z`. -/
def relFinal (Com : Commitment) : Str → Str → Bool := fun inst wit => by
  classical exact decide (∃ (lam : ℕ) (key : Basis (Com.keyLen lam)) (C : BoolCirc) (s z : Str)
    (cs ms : List Str),
    inst = encList [encNat lam, toBits key, C.encode, s, encList cs, z] ∧ wit = encList ms ∧
    ms.length = cs.length ∧
    (∀ j : Fin ms.length, toBits (Com.com lam key (ms.get j)) = cs.getD j.val []) ∧
    C.eval (s ++ ms.flatten) = z)

/-- The rounds of the compiled verifier, `fuel` prover messages before the end, commitments
`cs` received so far. -/
def compLoop (Com : Commitment) (Sch : AoKScheme) (Sfs : List ℕ → SFSProtocol) (V : NFVer)
    (lam k : ℕ) (s : Basis V.seedLen) (key : Basis (Com.keyLen lam)) :
    ℕ → List Str → VProg (Option Str)
  | 0, _ => .ret none
  | fuel + 1, cs =>
      .send [] lam fun ci =>
      let cs' := cs ++ [ci]
      (aokProg Sch (relOpen Com) lam (encList [encNat lam, toBits key, ci])).bind fun ok =>
      if ok = false then .ret none else
      if cs'.length < V.rounds then
        let i := cs'.length
        ((Sfs ((List.range i).map V.msgLen)).V lam (k * k) (V.sfsFun i) (toBits key)
            cs'.flatten (toBits s)).toProg.bind fun o =>
          if decodeOut o = none then .ret none
          else compLoop Com Sch Sfs V lam k s key fuel cs'
      else
        .send (toBits s) (V.f (V.rounds - 1)).outs.length fun z =>
        (aokProg Sch (relFinal Com) lam
          (encList [encNat lam, toBits key, (V.f (V.rounds - 1)).encode, toBits s,
            encList cs', z])).bind fun ok2 =>
        .ret (if ok2 then decodeOut z else none)

/-- The compiled verifier `Ṽ(1^λ, χ, ε)` (`ε = 1/k`) for the normal-form verifier `V(1^λ, χ)`. -/
def compiledProg (Com : Commitment) (Sch : AoKScheme) (Sfs : List ℕ → SFSProtocol) (V : NFVer)
    (lam k : ℕ) : VProg (Option Str) :=
  .coin V.seedLen fun s =>
  .coin (Com.keyLen lam) fun key =>
  .send (toBits key) 0 fun _ =>
  compLoop Com Sch Sfs V lam k s key V.rounds []

end ModularQMA

end


