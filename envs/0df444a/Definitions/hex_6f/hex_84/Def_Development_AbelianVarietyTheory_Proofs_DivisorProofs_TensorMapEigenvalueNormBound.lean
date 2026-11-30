-- Prove2me | Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorMapEigenvalueNormBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorMapEigenvalueNormBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:06:02.542615+00:00
-- url     : https://prove2.me/theorems/6f840af0-097c-51d0-90ff-6b876890ce08
-- title:
--   Tensor Map Eigenvalue Norm Bound
-- statement:
--   Definitions and structural lemmas for Tensor Map Eigenvalue Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorMapEigenvalueNormBound.lean

import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
import Definitions.hex_46.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairRegularImageAtP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical
namespace GlobalTheory.StabFin.IntBound
variable (p : ℕ) [Fact p.Prime] (Kw : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
noncomputable def mu : KQ p Kw r →+* PadicAlgCl p :=
  (Algebra.TensorProduct.lift Kw.val (Qr p r).val (fun _ _ => Commute.all _ _) :
    Kw ⊗[ℚ_[p]] Qr p r →ₐ[ℚ_[p]] PadicAlgCl p).toRingHom
end GlobalTheory.StabFin.IntBound
namespace GlobalTheory.StabFin
end GlobalTheory.StabFin


