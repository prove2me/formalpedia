-- Prove2me | solution 1 for GlobalTheory.LocalGlobalChar.eq_one_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:24:29.590616+00:00
-- url     : https://prove2.me/submissions/7b78d7cf-279a-4e5e-a1e2-e4b693921d43

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Theorems.hex_e2.hex_0f.Thm_GlobalTheory_LocalGlobalChar_isPlaceIdem
import Theorems.hex_11.hex_c7.Thm_GlobalTheory_LocalGlobalChar_triv_eps
import Theorems.hex_98.hex_bd.Thm_GlobalTheory_LocalGlobalChar_exists_approx
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7c.hex_e1.Thm_GlobalTheory_AdeleBaseChange_exists_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalGlobalChar
open Filter Topology GlobalTheory.IdemSupport
variable {D : D7}
namespace GlobalTheory.LocalGlobalChar
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (ν : GA D V →* Circle), Continuous ν → (∀ g ∈ GinfC V, ν g = 1) → (∀ e, IsSplitIdem D e → ∀ g, SuppAt e V g → ν g = 1) → (∀ v ε, NonSplitAt D v ε → ∀ g, SuppPl ε V g → ν g = 1) → ∀ g, ν g = 1 := by
  intro D V ν hν hinf hs hn g
  have hpl : ∀ v g, SuppPl (pairA D.host.F 0 (ind {v})) V g → ν g = 1 := fun v g hg => by
    by_cases h : ∃ e, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D)
        (pairA D.host.F 0 (ind {v}))
    · obtain ⟨e, he, h⟩ := h
      exact hs e he g fun i j => by rw [h]; exact hg i j
    · exact hn v _ ⟨isPlaceIdem v, h⟩ g hg
  obtain ⟨p, hp', hlim⟩ := exists_approx V g
  have hp : ∀ S, ν (p S) = 1 := fun S => triv_eps V ν hinf hpl S _ (hp' S)
  have h1 := (hν.tendsto g).comp hlim
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun S => (hp S).symm)
end GlobalTheory.LocalGlobalChar
