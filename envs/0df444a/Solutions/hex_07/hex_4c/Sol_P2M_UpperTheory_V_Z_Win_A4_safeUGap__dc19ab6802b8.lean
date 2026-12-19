-- Prove2me | solution 1 for P2M_UpperTheory_V_Z_Win_A4_safeUGap__dc19ab6802b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T03:15:41.954113+00:00
-- url     : https://prove2.me/submissions/40171c71-6bac-4bba-b125-cce0fbc1463e

import Definitions.hex_b8.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_TeichNotLt
import Definitions.hex_8e.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_UnlPlace
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PolarizedLinkage_FlagLaws
import Definitions.hex_a1.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlOfOne
import Definitions.hex_39.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_SplitIrr
import Definitions.hex_1d.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_PotQOf
import Definitions.hex_20.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_AdmissibleLevelRestriction_UnlAllOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win UpperTheory.V.Z.Win.A4
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {n : ℕ}
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] {M : ℕ} {m : Fin n → ℤ} {r : G F Ω →* GL (Fin n) (Qbar l)}
namespace UpperTheory.V.Z.Win.A4
theorem _root_.solution (_ : Level l M m r) (h : ∀ i j, m i ≠ m j + 1) : SafeRA l M m r := Or.inr h
end UpperTheory.V.Z.Win.A4
