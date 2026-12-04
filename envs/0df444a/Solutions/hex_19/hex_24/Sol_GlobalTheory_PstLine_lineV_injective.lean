-- Prove2me | solution 1 for GlobalTheory.PstLine.lineV_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:25.587569+00:00
-- url     : https://prove2.me/submissions/a069db2b-84ec-42a1-abae-140ac8cf0986

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine
variable {l : ℕ} [Fact l.Prime]
variable {L₁ L : FinExt l} (hL : L₁.1 ≤ L.1) {a : ℕ}
namespace GlobalTheory.PstLine
theorem _root_.solution {u : Fin a → ↥L.1} (hu : u ≠ 0) : Function.Injective (lineV hL u) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : x 0 = 0 := by
    have := (smul_eq_zero.mp hx).resolve_right hu
    exact (IntermediateField.inclusion hL).toRingHom.injective (this.trans (map_zero _).symm)
  funext i
  rw [Subsingleton.elim i 0, h0]
  rfl
end GlobalTheory.PstLine
