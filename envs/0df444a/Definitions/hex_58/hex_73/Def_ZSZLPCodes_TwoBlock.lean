-- Prove2me | Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
-- name    : ZSZLPCodes_TwoBlock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:06.382091+00:00
-- url     : https://prove2.me/theorems/58730a22-7d98-5b1b-9e3f-97ee302460fe
-- title:
--   Classical two-block group-algebra codes $H_{\mathrm{left}}=(L[a]\ L[b])$ and $H_{\mathrm{right}}=(R[c]\ R[d])$
-- statement:
--   For a group $G$ and $a,b,c,d\in\mathbb F_2[G]$, the classical two-block group-algebra (2BGA) codes of eq. (10) have the $|G|\times2|G|$ parity-check matrices
--   $$H_{\mathrm{left}}=\big(L[a]\ \ L[b]\big),\qquad H_{\mathrm{right}}=\big(R[c]\ \ R[d]\big).$$
--   A pair $(u,v)\in\mathbb F_2[G]^2$ is a codeword of $H_{\mathrm{left}}$ iff $au+bv=0$. For abelian $G$, $L=R$ and $H_{\mathrm{left}}$ is the code (58) of Appendix C.
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 2.3, eq. (10), p. 11; Appendix C, eq. (58), p. 50

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra

namespace ZSZLPCodes

/-!
# Classical two-block group-algebra (2BGA) codes

arXiv:2607.27644v1, Section 2.3, eq. (10) (p. 11) and Appendix C, eq. (58) (p. 50).

`H_left = (L[a] L[b])` and `H_right = (R[c] R[d])`, each of size `|G| × 2|G|`; columns are indexed
by `Fin 2 × G` (block, then group element). For abelian `G`, `L[p] = R[p]` and either is the code
(58) of Appendix C.
-/

variable {G : Type*} [Group G]

/-- `H_left = (L[a] L[b])` (eq. (10)). -/
def Hleft (a b : GA G) : Matrix G (Fin 2 × G) (ZMod 2) :=
  fun g c => (![leftReg a, leftReg b] c.1) g c.2

/-- `H_right = (R[c] R[d])` (eq. (10)). -/
def Hright (c d : GA G) : Matrix G (Fin 2 × G) (ZMod 2) :=
  fun g e => (![rightReg c, rightReg d] e.1) g e.2

end ZSZLPCodes


