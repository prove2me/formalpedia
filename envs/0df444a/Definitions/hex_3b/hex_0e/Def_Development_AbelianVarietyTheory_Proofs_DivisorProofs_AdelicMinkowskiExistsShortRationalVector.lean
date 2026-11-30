-- Prove2me | Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMinkowskiExistsShortRationalVector
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMinkowskiExistsShortRationalVector
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:30:03.551192+00:00
-- url     : https://prove2.me/theorems/3b0ef767-ef5e-55a3-b7c6-41bc300eee94
-- title:
--   Adelic Minkowski Exists Short Rational Vector
-- statement:
--   Definitions and structural lemmas for Adelic Minkowski Exists Short Rational Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMinkowskiExistsShortRationalVector.lean

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open MeasureTheory GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Automorphic.GJGlobal.Modulus
open scoped Pointwise
attribute [-instance] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.measAF
namespace GlobalTheory.AdelicMinkowski
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
noncomputable abbrev ratL : AddSubgroup (Fin n → AF F) :=
  AddSubgroup.pi Set.univ fun _ : Fin n => AdeleRing.principalSubgroup (𝓞 F) F
theorem mem_ratL_iff (x : Fin n → AF F) :
    x ∈ ratL F n ↔ ∃ ξ : Fin n → F, x = fun i => algebraMap F (AF F) (ξ i) := by
  constructor
  · intro hx
    choose ξ hξ using fun i => hx i trivial
    exact ⟨ξ, funext fun i => (hξ i).symm⟩
  · rintro ⟨ξ, rfl⟩ i _
    exact ⟨ξ i, rfl⟩
instance countable_ratL : Countable (ratL F n) := by
  haveI := GroundTheory.Global.countable_numberField F
  have h : (ratL F n : Set (Fin n → AF F)) ⊆
      Set.range (fun ξ : Fin n → F => fun i => algebraMap F (AF F) (ξ i)) := by
    intro x hx
    obtain ⟨ξ, rfl⟩ := (mem_ratL_iff F n x).1 hx
    exact ⟨ξ, rfl⟩
  exact ((Set.countable_range _).mono h).to_subtype
end GlobalTheory.AdelicMinkowski
namespace GlobalTheory.AdelicMinkowski
end GlobalTheory.AdelicMinkowski


