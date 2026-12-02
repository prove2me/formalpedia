-- Prove2me | Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
-- name    : HKOT23Verified_HKOT23BasisPermutations
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:40:48.816374+00:00
-- url     : https://prove2.me/theorems/f4639c96-8308-56f2-9036-ca5438386b33
-- statement:
--   For a finite set $A$, this bundle defines the unitary representation $\rho$ of its permutation group by $\rho(\sigma)_{x,y}=1$ if $x=\sigma(y)$ and zero otherwise. For a $b$-qubit basis and a finite set $S$ of wires, it also defines the involution that complements exactly the bits in $S$. The convention fixes the physical direction of basis permutations in the exact gate-generation proof.
-- source:
--   Barenco et al., Elementary gates for quantum computation, exact universality and Lemma 7.5: https://arxiv.org/pdf/quant-ph/9503016. Source-aligned local formalization supporting HKOT23 Appendix C.

import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
open scoped Matrix

namespace HKOT23.BHH

/-- The ordinary (covariant) permutation representation on computational basis states. -/
noncomputable def basisPermutationHom {α : Type*} [Fintype α] [DecidableEq α] :
    Equiv.Perm α →* Matrix.unitaryGroup α ℂ where
  toFun σ := ⟨σ⁻¹.permMatrix ℂ,by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul]
    simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' σ τ := Subtype.ext (by
    change (σ*τ)⁻¹.permMatrix ℂ=σ⁻¹.permMatrix ℂ*τ⁻¹.permMatrix ℂ
    rw [mul_inv_rev,Matrix.permMatrix_mul])







/-- Complement exactly the coordinates in a finite set. -/
def flipSetEquiv {b : ℕ} (s : Finset (Fin b)) : Equiv.Perm (Qubits b) where
  toFun x i := if i ∈ s then !x i else x i
  invFun x i := if i ∈ s then !x i else x i
  left_inv x := by funext i; by_cases h : i ∈ s <;> simp [h]
  right_inv x := by funext i; by_cases h : i ∈ s <;> simp [h]









end HKOT23.BHH

end


