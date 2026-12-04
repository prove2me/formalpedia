-- Prove2me | Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:20.27095+00:00
-- url     : https://prove2.me/theorems/b537417c-5732-5240-b58d-54200a2841b5
-- title:
--   Exists Unitary Of Frame Norm Conj
-- statement:
--   Definitions and structural lemmas for Exists Unitary Of Frame Norm Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryOfFrameNormConj.lean

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open scoped ComplexConjugate
namespace GlobalTheory
section Points
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ σ' : k →+* ℂ} {B : LB Y}
end Points
def CxPts.conjEquiv {E : Type} [Field E] {S : Scheme.{0}} (q : S ⟶ Sp E) (τ : E →+* ℂ) :
    CxPts q τ ≃ CxPts q (ComplexEmbedding.conjugate τ) :=
  (Points.conjHomeomorph S).toEquiv.subtypeEquiv fun y => by
    have e : spMap (ComplexEmbedding.conjugate τ) = spMap (starRingEnd ℂ) ≫ spMap τ := by
      rw [spMap, spMap, spMap, ← Spec.map_comp]
      rfl
    have : IsIso (spMap (starRingEnd ℂ)) :=
      inferInstanceAs (IsIso (Spec.map (starRingAut (R := ℂ)).toCommRingCatIso.hom))
    change y ≫ q = _ ↔ (spMap (starRingEnd ℂ) ≫ y) ≫ q = _
    rw [e, Category.assoc, cancel_epi]
variable {F : Type} [Field F] [NumberField F]
namespace HilbertSamuel.Geo
variable (G : Geo F)
variable {G}
end HilbertSamuel.Geo
end GlobalTheory


