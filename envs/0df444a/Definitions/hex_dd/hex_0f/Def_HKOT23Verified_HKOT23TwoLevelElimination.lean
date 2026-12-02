-- Prove2me | Definitions.hex_dd.hex_0f.Def_HKOT23Verified_HKOT23TwoLevelElimination
-- name    : HKOT23Verified_HKOT23TwoLevelElimination
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:27.740156+00:00
-- url     : https://prove2.me/theorems/dd0fdec4-929e-528c-920d-ebaadebadf82
-- statement:
--   For a finite decidable basis set $\alpha$ and a subgroup $K\le U(\alpha)$, define $\operatorname{HasTwoLevelRotations}(K)$ to mean that every injection $e:\{0,1\}\hookrightarrow\alpha$ and every $U\in U(2)$ admit a $W\in K$ whose selected $2\times2$ block is $U$ and whose other entries equal the identity:
--   $$W_{e(t),e(u)}=U_{t,u},\qquad W_{x,y}=I_{x,y}\ \text{if }x\notin\operatorname{range}(e)\text{ or }y\notin\operatorname{range}(e).$$
--   For distinct $i,j\in\alpha$, also define the injection sending false to $i$ and true to $j$.
--
--   This is the precise subgroup property consumed by the finite-dimensional two-level elimination proof.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23TwoLevelElimination.lean, lines 10–20 (source module Solutions.HKOT23TwoLevelElimination). Barenco et al., Elementary gates for quantum computation, exact universality and controlled-gate constructions, https://arxiv.org/pdf/quant-ph/9503016, Section 8 and its cited two-level elimination argument; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix

namespace HKOT23.BHH

def HasTwoLevelRotations {α : Type*} [Fintype α] [DecidableEq α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) : Prop :=
  ∀ (e : Bool ↪ α) (U : Matrix.unitaryGroup Bool ℂ),
    ∃ W : Matrix.unitaryGroup α ℂ,W ∈ K ∧
      (∀ t u,W.val (e t) (e u)=U.val t u) ∧
      (∀ x y,x ∉ Set.range e ∨ y ∉ Set.range e → W.val x y=(1:Matrix α α ℂ) x y)

def twoPointEmbedding {α : Type*} (i j : α) (hij : i ≠ j) : Bool ↪ α :=
  ⟨fun b => if b then j else i,by
    intro b c h
    cases b <;> cases c <;> simp_all⟩









end HKOT23.BHH

end


