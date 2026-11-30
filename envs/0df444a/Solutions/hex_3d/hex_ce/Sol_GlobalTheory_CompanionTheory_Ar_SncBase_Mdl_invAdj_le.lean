-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.invAdj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:28:23.415258+00:00
-- url     : https://prove2.me/submissions/1869fa63-e722-4351-b316-976fc718a8d8

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Theorems.hex_61.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_Char0_algebraMap_mem
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}
variable [CharZero Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
theorem _root_.solution {p : Cpt ξ} (hp : Char0 ξ p) {A : Subalgebra ℚ Ω} {h : Ω} (hA : ∀ s ∈ A, s ∈ regAt ξ p)
    (hh : unitAt ξ p h) {s : Ω} (hs : s ∈ invAdj A h) : s ∈ regAt ξ p := by
  induction hs using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact hh.2.2
    · exact hA _ ha
  | algebraMap r => exact Char0.algebraMap_mem hp r
  | add a b _ _ ha hb => exact (regAt ξ p).add_mem ha hb
  | mul a b _ _ ha hb => exact (regAt ξ p).mul_mem ha hb
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
