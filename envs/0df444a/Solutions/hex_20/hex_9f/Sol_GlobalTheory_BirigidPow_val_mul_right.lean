-- Prove2me | solution 1 for GlobalTheory.BirigidPow.val_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:53:29.058908+00:00
-- url     : https://prove2.me/submissions/38df0426-0ea4-4b87-888c-e8b4cb54903a

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_fd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedPullbackMulPairIsoTensorPowSq
import Theorems.hex_4a.hex_67.Thm_GlobalTheory_BirigidPow_add_of_triv
import Theorems.hex_3b.hex_99.Thm_GlobalTheory_Biadditive_biadditive_of_triv_axes
import Theorems.hex_63.hex_b4.Thm_GlobalTheory_laws_without_cohomology
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.BirigidPow
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
variable {P : LB (G2 A).left} (hP : P.IsLB)
variable (hA : IsAbelianScheme A)
  (hamp : Out.RelAmple A (P.pull (lift (𝟙 A) (𝟙 A)).left))
  (h₁ : ∃ t : (P.pull (lift (1 : A ⟶ A) (𝟙 A)).left).Gen, t.IsGen)
  (h₂ : ∃ t : (P.pull (lift (𝟙 A) (1 : A ⟶ A)).left).Gen, t.IsGen)
include hA hamp h₁ h₂
namespace GlobalTheory.BirigidPow
theorem _root_.solution {T : Over S} (x y y' : T ⟶ A) : val hP x (y * y') = val hP x y + val hP x y' :=
  add_of_triv hP _ _ _ (Biadditive.biadditive_of_triv_axes GlobalTheory.laws_without_cohomology.1 S A _ hA
    (pull_isLB hP _) hamp P hP h₁ h₂ T y y' x).2
end GlobalTheory.BirigidPow
