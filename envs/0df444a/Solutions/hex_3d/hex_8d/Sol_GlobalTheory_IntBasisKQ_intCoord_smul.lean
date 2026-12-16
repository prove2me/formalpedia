-- Prove2me | solution 1 for GlobalTheory.IntBasisKQ.intCoord_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:24:12.139719+00:00
-- url     : https://prove2.me/submissions/91f767c4-27e2-420e-81d0-2e49db7975bd

import Mathlib
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchMu
import Definitions.hex_1b.hex_8c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsD
import Definitions.hex_59.hex_d4.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnrExtC
import Definitions.hex_5a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisIntKQ
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.BCFL
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.IntBasisKQ
variable (p : ℕ) [Fact p.Prime]
variable {A B : Type} [CommRing A] [Algebra ℚ_[p] A] [CommRing B] [Algebra ℚ_[p] B]
  {ι κ : Type} [Fintype ι] [Fintype κ] (β : Module.Basis ι ℚ_[p] A) (γ : Module.Basis κ ℚ_[p] B)
  (OA : Subring A) (OB : Subring B)
variable {p β γ}
namespace GlobalTheory.IntBasisKQ
theorem _root_.solution {z : A ⊗[ℚ_[p]] B} (hz : IntCoord p β γ z) {c : ℚ_[p]} (hc : ‖c‖ ≤ 1) :
    IntCoord p β γ (c • z) := fun k => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ hc (norm_nonneg _) (hz k)
end GlobalTheory.IntBasisKQ
