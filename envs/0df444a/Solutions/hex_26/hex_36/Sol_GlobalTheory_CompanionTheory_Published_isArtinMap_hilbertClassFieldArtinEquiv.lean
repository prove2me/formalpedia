-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Published.isArtinMap_hilbertClassFieldArtinEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:47.458156+00:00
-- url     : https://prove2.me/submissions/2a65963c-66ea-4a68-8f50-909d16792184

import Mathlib
import Definitions.hex_ec.hex_d2.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ComplexMultiplicationJPremises
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Definitions.hex_eb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComplexMultiplicationJacquetShalika
import Theorems.hex_cd.hex_22.Thm_GroundTheory_Global_hilbertClassFieldArtinEquiv_mk0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Published
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GlobalTheory.CompanionTheory.Published
theorem _root_.solution :
    GlobalTheory.Published.IsArtinMap (hilbertClassFieldArtinEquiv K ℂ).toMonoidHom := by
  intro 𝔭 𝔓 hP hO
  have : NumberField (hilbertClassField K ℂ) := NumberField.of_module_finite K _
  have hne : (𝔭 : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.1 𝔭.2
  have hpp : (𝔭 : Ideal (𝓞 K)).IsPrime := by
    rw [hO.over]
    exact Ideal.IsPrime.under _ _
  let v : HeightOneSpectrum (𝓞 K) := ⟨𝔭, hpp, hne⟩
  let w : HeightOneSpectrum (𝓞 (hilbertClassField K ℂ)) :=
    ⟨𝔓, hP, Ideal.ne_bot_of_liesOver_of_ne_bot hne 𝔓⟩
  have hwv : w.asIdeal.LiesOver v.asIdeal := hO
  have : Finite (𝓞 (hilbertClassField K ℂ) ⧸ w.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have e : hilbertClassFieldArtinEquiv K ℂ (ClassGroup.mk0 𝔭) = _ :=
    hilbertClassFieldArtinEquiv_mk0 K ℂ v w
  change IsArithFrobAt (𝓞 K) (hilbertClassFieldArtinEquiv K ℂ (ClassGroup.mk0 𝔭)) w.asIdeal
  rw [e]
  exact IsArithFrobAt.arithFrobAt _ _ _
end GlobalTheory.CompanionTheory.Published
