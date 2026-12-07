-- Prove2me | Definitions.hex_ce.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_CrystallinePeriodsOfSmooth
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_CrystallinePeriodsOfSmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:48:35.631087+00:00
-- url     : https://prove2.me/theorems/cebf711b-2f05-5e01-9a17-8584b57e888a
-- title:
--   Crystalline Periods Of Smooth
-- statement:
--   Definitions and structural lemmas for Crystalline Periods Of Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/CrystallinePeriodsOfSmooth.lean

import Definitions.hex_7e.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_SemistableModelSemistable
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmDOne
import Definitions.hex_f1.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_Bridge
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Formalism Formalism.BasicNotions DeRhamPotentiallySemistable.DRPst CrystallineSemistableComparison
open scoped Formalism.Per
namespace UpperTheory.Gal.Seam
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
def IsAdmP (P : LocPrime l) {d : ℕ} (G : Subgroup (PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l)) (r : G → Matrix (Fin d) (Fin d) ℚ_[l]) : Prop :=
  ∃ A B : Matrix (Fin d) (Fin d) P.R.BdR, (∀ i j, A i j ∈ Set.range P.ιB ∧ B i j ∈ Set.range P.ιB) ∧ A * B = 1 ∧
    ∀ σ : G, (r σ).map (algebraMap ℚ_[l] P.R.BdR) * A.map (P.actQdR σ.1) = A
def CrystallinePeriodMatrices : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [hK : FiniteDimensional ℚ_[l] K] (M : Model l K),
    M.Good → Smooth M.p → ∀ (n a : ℕ) (b : Module.Basis (Fin a) ℚ_[l] (M.V n)),
      GlobalTheory.AdmBr.IsAdmD ((T.eD : P.R.BdR →+* Per.BdR l).comp (algebraMap ℚ_[l] P.R.BdR))
        (Set.range (T.eD ∘ P.ιB ∘ T.eB.symm)) (Formalism.BasicNotions.Loc.GK ⟨K, hK⟩) (M.mat n b)
end UpperTheory.Gal.Seam


