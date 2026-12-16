-- Prove2me | solution 1 for GlobalTheory.TorsCharExt.intO_units_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:06.819485+00:00
-- url     : https://prove2.me/submissions/3d281cab-0fe0-4e09-82e6-024cb8ac49a1

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharEqOfEqOnTorsionStatement
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalFiniteTorsionSplittingStatement
import Definitions.hex_fe.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharacterCocycleDescentStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsAlgClosedFractionFieldStatement
import Definitions.hex_6b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevel
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsCharExt
variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
namespace GlobalTheory.TorsCharExt
theorem _root_.solution [IsAlgClosed C] (n : ℕ) (hn : n ≠ 0) (a : (↥(intO C))ˣ) : ∃ b : (↥(intO C))ˣ, b ^ n = a := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((a : ↥(intO C)) : C) (Nat.pos_of_ne_zero hn)
  have h1 : ‖z‖ ≤ 1 := by
    have h : ‖((a : ↥(intO C)) : C)‖ ≤ 1 := (a : ↥(intO C)).2
    rw [← hz, norm_pow] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1 h
  have h2 : (⟨z, h1⟩ : ↥(intO C)) ^ n = a := Subtype.ext hz
  have h3 : IsUnit (⟨z, h1⟩ : ↥(intO C)) := (isUnit_pow_iff hn).1 (h2 ▸ a.isUnit)
  exact ⟨h3.unit, Units.ext h2⟩
end GlobalTheory.TorsCharExt
