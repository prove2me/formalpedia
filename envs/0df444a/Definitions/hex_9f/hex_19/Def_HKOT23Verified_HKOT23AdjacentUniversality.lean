-- Prove2me | Definitions.hex_9f.hex_19.Def_HKOT23Verified_HKOT23AdjacentUniversality
-- name    : HKOT23Verified_HKOT23AdjacentUniversality
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:49:32.393515+00:00
-- url     : https://prove2.me/theorems/9f19c4ec-58cc-5087-9a5e-4774cb65e6ab
-- statement:
--   For finite index sets $A,B$ and a bijection $e:A\simeq B$, define the group homomorphism transporting complex unitary matrices from basis $A$ to basis $B$. The same bijection is applied to rows and columns. This transports the exact adjacent-gate generation statement between bit-string and integer bases.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23AdjacentUniversality.lean. https://arxiv.org/pdf/1208.0692v4

import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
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
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH

noncomputable def reindexUnitaryHom {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    Matrix.unitaryGroup α ℂ →* Matrix.unitaryGroup β ℂ where
  toFun U := ⟨section5_reindex_hom e U.val,
    Unitary.map_mem (section5_reindex_hom e).toStarAlgHom U.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' U V := Subtype.ext (map_mul _ U.val V.val)









end HKOT23.BHH

end


