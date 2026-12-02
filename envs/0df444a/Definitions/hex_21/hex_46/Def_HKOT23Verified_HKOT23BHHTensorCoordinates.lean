-- Prove2me | Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
-- name    : HKOT23Verified_HKOT23BHHTensorCoordinates
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:45.772164+00:00
-- url     : https://prove2.me/theorems/21463cbe-2d60-5999-86f0-84d77e82c570
-- statement:
--   For a finite set $I$, $v\in\mathbb C^I$, and $n\in\mathbb N$, define the tensor-power coefficients by
--   $$v^{[n]}(x)=\prod_{j\in\operatorname{Fin}(n)}v(x_j),\qquad x:\operatorname{Fin}(n)\to I.$$
--   For $d,r,n\in\mathbb N$ and an equivalence $e:\operatorname{Fin}(d^n)\simeq(\operatorname{Fin}(n)\to\operatorname{Fin}(d))$, also define the bijection from a chain of $n$ row-column word pairs to a pair of length-$r$ global words: the $a$th global row is $e^{-1}(j\mapsto(x_j)_{\rm row}(a))$, and likewise for the column.
--
--   This is the explicit site/tensor-factor shuffle relating a tensor of vectorized local matrices to the vectorization of the full-chain matrix.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHTensorCoordinates.lean, lines 10–33 (source module Solutions.HKOT23BHHTensorCoordinates). BHH16, https://arxiv.org/pdf/1208.0692v4, coordinate shuffle (59); HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)

/-- The coefficient model of a tensor power of a vector. -/
noncomputable def tensorVector {I : Type*} [Fintype I]
    (v : EuclideanSpace ℂ I) (n : ℕ) : EuclideanSpace ℂ (Fin n → I) :=
  WithLp.toLp 2 (fun x => ∏ j, v.ofLp (x j))



/-- Reorder a tensor of vectorized matrices into the vectorization of the
matrix on the full chain. This is the coordinate shuffle in BHH16 (59). -/
def chainWordPairEquiv (d r n : ℕ) (e : Fin (d^n) ≃ (Fin n → Fin d)) :
    (Fin n → ((Fin r → Fin d) × (Fin r → Fin d))) ≃
      ((Fin r → Fin (d^n)) × (Fin r → Fin (d^n))) where
  toFun x := (fun a => e.symm (fun j => (x j).1 a),
    fun a => e.symm (fun j => (x j).2 a))
  invFun y := fun j => (fun a => e (y.1 a) j,fun a => e (y.2 a) j)
  left_inv x := by ext j a <;> simp
  right_inv y := by ext a <;> simp







end HKOT23.BHH

end


