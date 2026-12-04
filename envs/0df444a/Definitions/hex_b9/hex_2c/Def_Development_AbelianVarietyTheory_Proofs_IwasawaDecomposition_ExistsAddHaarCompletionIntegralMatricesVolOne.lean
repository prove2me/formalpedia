-- Prove2me | Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:34:19.391855+00:00
-- url     : https://prove2.me/theorems/b92c6dc6-4e2f-511a-a95a-b2f8ee5d1d43
-- title:
--   Exists Add Haar Completion Integral Matrices Vol One
-- statement:
--   Definitions and structural lemmas for Exists Add Haar Completion Integral Matrices Vol One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAddHaarCompletionIntegralMatricesVolOne.lean

import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_89.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoAF
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Theorems.hex_d8.hex_89.Thm_ReciprocityTheory_GeneralLinearIntegers_GeneralLinearIntegersOpenCompact_isCompact_integers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HaarMat
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD Topology
variable {L : Type} [Field L] [NumberField L] (P : HeightOneSpectrum (𝓞 L))
theorem intMat_eq_pi (n m : ℕ) : intMat (OP P) n m = Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
      fun _ : Fin m => ((P.adicCompletionIntegers L : Set (P.adicCompletion L)))) := by
  ext y
  exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
theorem isCompact_intMat (n m : ℕ) : IsCompact (intMat (OP P) n m) := by
  rw [intMat_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => ReciprocityTheory.GeneralLinearIntegers.GeneralLinearIntegersOpenCompact.isCompact_integers P
theorem isOpen_intMat (n m : ℕ) : IsOpen (intMat (OP P) n m) := by
  rw [intMat_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ =>
    isOpen_set_pi Set.finite_univ fun _ _ => Valued.isOpen_valuationSubring _
def intMatK (n m : ℕ) : TopologicalSpace.PositiveCompacts (Matrix (Fin n) (Fin m) (P.adicCompletion L)) where
  carrier := intMat (OP P) n m
  isCompact' := isCompact_intMat P n m
  interior_nonempty' := by
    rw [(isOpen_intMat P n m).interior_eq]
    exact ⟨0, fun i j => (OP P).zero_mem⟩
end GlobalTheory.HaarMat


