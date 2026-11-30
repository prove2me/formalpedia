-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.resq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:20:32.653498+00:00
-- url     : https://prove2.me/submissions/5a9441d1-3f9f-4f57-b9ef-40a4ec0259f3

import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_65.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ResiduePi0EqNegPrime
import Theorems.hex_93.hex_59.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_resq_spec
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
  (hAq : ∀ (i : ZMod n) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
    ∃ (o : O) (g' : LetA O n), g' ∈ W.AΔ ∧
      g = algebraMap O (LetA O n) o * letE i + Formalism.MainNotions.LiftingTheory.qp W * g')
  (hqc : ∀ (i : ZMod n) (o : O) (g : LetA O n), g ∈ W.AΔ → (letE i : LetA O n) * g = g →
    algebraMap O (LetA O n) o * letE i = Formalism.MainNotions.LiftingTheory.qp W * g → o = 0)
include hAq hqc
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (i : ZMod n) {g : LetA O n} (hg : g ∈ W.AΔ) {o : O} {g' : LetA O n} (hg' : g' ∈ W.AΔ)
    (he : (letE i : LetA O n) * g = algebraMap O (LetA O n) o * letE i + Formalism.MainNotions.LiftingTheory.qp W * g') :
    resq W hAq i g = o := by
  obtain ⟨g₁, hg₁, he₁⟩ := resq_spec W hAq i hg
  set e : LetA O n := letE i with he_def
  set r := resq W hAq i g with hr_def
  have hE : e * e = e := letE_idem i
  have key : algebraMap O (LetA O n) (r - o) * e = Formalism.MainNotions.LiftingTheory.qp W * (g' - g₁) := by
    rw [map_sub]
    linear_combination he₁.symm.trans he
  have hmem : e * (g' - g₁) ∈ W.AΔ := letE_mul_mem W (W.AΔ.sub_mem hg' hg₁)
  have hfix : e * (e * (g' - g₁)) = e * (g' - g₁) := by rw [← mul_assoc, hE]
  have heq : algebraMap O (LetA O n) (r - o) * e = Formalism.MainNotions.LiftingTheory.qp W * (e * (g' - g₁)) := by
    linear_combination e * key - algebraMap O (LetA O n) (r - o) * hE
  exact sub_eq_zero.mp (hqc i (r - o) _ hmem hfix heq)
end Formalism.MainNotions.N.Pv.LocalLengthBound
