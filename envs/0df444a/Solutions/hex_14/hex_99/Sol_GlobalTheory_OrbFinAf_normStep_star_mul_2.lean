-- Prove2me | solution 2 for GlobalTheory.OrbFinAf.normStep_star_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:52:49.144171+00:00
-- url     : https://prove2.me/submissions/4ccf45b5-6751-4fa5-a566-20e4154614b5

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_83.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianNormLift
import Definitions.hex_ae.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMulSubMemJacobsonOfFiniteResidueFielStatement
import Definitions.hex_6e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntegersHenselianFiniteResidueStatement
import Definitions.hex_0a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormStepIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.OrbFinAf
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]
theorem solution (G : HTGroup p) (R : Type) [CommRing R] [Algebra ℚ R] (y z : R ⊗[ℚ] G.C) :
    (starT G.star R (y * z)).unop = (starT G.star R z).unop * (starT G.star R y).unop := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
