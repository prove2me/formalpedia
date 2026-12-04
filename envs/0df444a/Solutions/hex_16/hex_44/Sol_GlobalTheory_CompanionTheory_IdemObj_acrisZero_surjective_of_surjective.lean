-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IdemObj.acrisZero_surjective_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:31:02.365263+00:00
-- url     : https://prove2.me/submissions/4aac23a6-84be-453f-ba33-6df879533532

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_e4.hex_18.Thm_GroundTheory_PAdicHodge_IsAdicSum_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemObj
variable {l : ℕ} [Fact l.Prime]
variable {A B : PAlg l}
namespace GlobalTheory.CompanionTheory.IdemObj
theorem _root_.solution (f : A ⟶ B) (hs : Function.Surjective (Hom.f f)) :
    Function.Surjective (pdOk_hom f).acr0 := by
  have key : ∀ y ∈ B.Acr0, ∃ z : A.Acr0, awayW (Hom.f f) z.1 = y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact ⟨A.dxi0 k, (awayW_dpw (Hom.f f) k (A.isUnit_natCast k.factorial_ne_zero) A.xi).trans
        (congrArg (dpw k) (mapW_xi f))⟩
    | algebraMap x =>
      obtain ⟨w, rfl⟩ := WittVector.map_surjective (Hom.f f) hs x
      exact ⟨algebraMap A.W A.Acr0 w, awayW_algebraMap (Hom.f f) w⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  intro y
  obtain ⟨z, hz⟩ := key y.1 y.2
  exact ⟨z, Subtype.ext hz⟩
end GlobalTheory.CompanionTheory.IdemObj
