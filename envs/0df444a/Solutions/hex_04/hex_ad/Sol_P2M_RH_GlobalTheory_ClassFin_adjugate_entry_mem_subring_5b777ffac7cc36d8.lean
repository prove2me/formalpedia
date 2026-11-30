-- Prove2me | solution 1 for P2M_RH_GlobalTheory_ClassFin_adjugate_entry_mem_subring_5b777ffac7cc36d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:23:05.159156+00:00
-- url     : https://prove2.me/submissions/09ad3600-0892-43fc-bd45-856d54f1a7f7

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroupStatement
import Definitions.hex_ca.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatMemRatZariskiClosurePointsStatement
import Definitions.hex_95.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsFiniteAdeleLikePairElementary
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorStabiliserClosedSLOrbitStatement
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SpecialLinearClassNumberOneAdelicStatement
import Definitions.hex_bc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteIntegralClassesClosedOrbitStatement
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_52.hex_26.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatPolyEvalEqTensorPowerSumRightActionStatement
import Definitions.hex_7b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassFinitenessCompletelyReducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
namespace GlobalTheory.ClassFin
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]
    (S : Subring R) (k : Matrix ι ι R) (hk : ∀ i j, k i j ∈ S) : ∀ i j, k.adjugate i j ∈ S := by
  intro i j
  let k' : Matrix ι ι S := Matrix.of fun i j => ⟨k i j, hk i j⟩
  have h1 : k = S.subtype.mapMatrix k' := by ext i j; rfl
  rw [h1, ← RingHom.map_adjugate]
  exact (k'.adjugate i j).2
end GlobalTheory.ClassFin
