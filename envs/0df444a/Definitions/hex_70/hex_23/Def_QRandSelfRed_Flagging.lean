-- Prove2me | Definitions.hex_70.hex_23.Def_QRandSelfRed_Flagging
-- name    : QRandSelfRed_Flagging
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:18.557868+00:00
-- url     : https://prove2.me/theorems/702359c9-a09d-5d16-be85-1eeb691d673a
-- title:
--   Item-controlled reversible flagging procedures as black boxes and their flag probability (Lemma 3.7)
-- statement:
--   For Lemma 3.7 (p. 17): items $u\in[N]$ are stored in binary on $l=\lceil\log_2N\rceil$ qubits (`binCode`). A reversible flagging procedure with $w$ work qubits is given by unitaries $B_u$ on the work register; `flagOracle N l w B` is the item-controlled unitary $|u\rangle|\gamma\rangle\mapsto|u\rangle B_u|\gamma\rangle$ (identity on item strings of value $\ge N$), used as a black box in a query slot. `flagProbB B f u` $=\Pr[B(u)=1]=\|\Pi_{\rm flag}B_u|0\rangle\|^2$ with flag qubit $f$.
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 3.7, p. 17

import Definitions.hex_bb.hex_7a.Def_QRandSelfRed_Circuit

/-!
# Reversible flagging procedures as black boxes (Lemma 3.7)

arXiv:2609.39823v1, Lemma 3.7 and its proof (p. 17).

An item `u` of a finite set `𝒰 = [N]` is stored in `l = ⌈log₂ N⌉` qubits in binary
(`binCode`). A reversible quantum flagging procedure `B` with `w` work qubits, one of which
(`f`) is the flag, is given by its action `B_u` on the work register, controlled by the item
register: `B|u⟩|γ⟩ = |u⟩ B_u|γ⟩` for `u < N`; on item strings `≥ N` it acts as the
identity (`flagOracle`). `Pr[B(u) = 1] = ‖Π_flag B_u|0⟩‖²` (`flagProbB`).
-/

namespace QRandSelfRed

open Matrix

/-- The binary code of `u` on `l` bits (least significant bit first). -/
def binCode (l u : ℕ) : Fin l → Bool := fun j => u.testBit j

/-- The value of a bit string (least significant bit first). -/
def bitsVal {l : ℕ} (s : Fin l → Bool) : ℕ := ∑ j : Fin l, if s j then 2 ^ (j : ℕ) else 0

open Classical in
/-- The item-controlled unitary `|u⟩|γ⟩ ↦ |u⟩ B_u|γ⟩` on `l` item qubits and `w` work
qubits; the identity on item strings whose value is `≥ N`. -/
noncomputable def flagOracle (N l w : ℕ) (B : Fin N → Matrix (Fin w → Bool) (Fin w → Bool) ℂ) :
    Matrix (Fin l ⊕ Fin w → Bool) (Fin l ⊕ Fin w → Bool) ℂ :=
  fun s' s =>
    if (fun j => s' (Sum.inl j)) = (fun j => s (Sum.inl j)) then
      if h : bitsVal (fun j => s (Sum.inl j)) < N then
        B ⟨_, h⟩ (fun j => s' (Sum.inr j)) (fun j => s (Sum.inr j))
      else if s' = s then 1 else 0
    else 0

/-- `Pr[B(u) = 1] = ‖Π_flag B_u|0⟩‖²`, the flag being the work qubit `f`. -/
noncomputable def flagProbB {N w : ℕ} (B : Fin N → Matrix (Fin w → Bool) (Fin w → Bool) ℂ)
    (f : Fin w) (u : Fin N) : ℝ :=
  ∑ c : Fin w → Bool, if c f = true then ‖B u c (fun _ => false)‖ ^ 2 else 0

end QRandSelfRed


