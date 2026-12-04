-- Prove2me | Definitions.hex_3d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetExpansionExpDepth
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCosetExpansionExpDepth
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:38:37.616659+00:00
-- url     : https://prove2.me/theorems/3d6d8a51-c1e4-5240-8a24-ea8c4f1139d6
-- title:
--   Exists Coset Expansion Exp Depth
-- statement:
--   Definitions and structural lemmas for Exists Coset Expansion Exp Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCosetExpansionExpDepth.lean

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri FieldCond)
namespace GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil}
section Coset
variable {m n : ℕ}
theorem isHalf_nsmul_of {e : AE D} {u : Mx D m n} (c : ℕ) (h : IsHalf e u) : IsHalf e (c • u) := fun i j => by
  rw [Matrix.smul_apply, nsmul_eq_mul, mul_left_comm, h i j]
theorem isHalf_of_mem_halfCoset {e : AE D} {Λ : AddSubgroup (Mx D m n)} {K : ℕ} {x₀ x : Mx D m n} (h0 : IsHalf e x₀)
    (h : x ∈ halfCoset e Λ K x₀) : IsHalf e x := by
  obtain ⟨u, -, hu, rfl⟩ := h
  intro i j
  rw [Matrix.add_apply, mul_add, h0 i j, isHalf_nsmul_of K hu i j]
theorem add_nsmul_mem_halfCoset_iff {e : AE D} {Λ : AddSubgroup (Mx D m n)} {K : ℕ} {x₀ x u : Mx D m n} (hu : u ∈ Λ)
    (hu' : IsHalf e u) : x + K • u ∈ halfCoset e Λ K x₀ ↔ x ∈ halfCoset e Λ K x₀ := by
  constructor
  · rintro ⟨v, hv, hv', hx⟩
    refine ⟨v - u, sub_mem hv hu, fun i j => by rw [Matrix.sub_apply, mul_sub, hv' i j, hu' i j], ?_⟩
    rw [nsmul_sub, ← add_sub_assoc, ← hx, add_sub_cancel_right]
  · rintro ⟨v, hv, hv', rfl⟩
    exact ⟨v + u, add_mem hv hu, fun i j => by rw [Matrix.add_apply, mul_add, hv' i j, hu' i j],
      by rw [nsmul_add, add_assoc]⟩
theorem isSBHalf_halfCoset_indicator {e : AE D} {Λ : AddSubgroup (Mx D m n)} {K : ℕ} (hK : 0 < K) {x₀ : Mx D m n}
    (h0 : IsHalf e x₀) (h1 : K • x₀ ∈ Λ) : IsSBHalf e Λ ((halfCoset e Λ K x₀).indicator 1) := by
  refine ⟨fun x hx => isHalf_of_mem_halfCoset h0 (Set.mem_of_indicator_ne_zero hx), K, hK, fun u hu hu' x => ?_,
    fun x hx => ?_⟩
  · by_cases hx : x ∈ halfCoset e Λ K x₀
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((add_nsmul_mem_halfCoset_iff hu hu').2 hx)]; rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (add_nsmul_mem_halfCoset_iff hu hu').1 hx)]
  · obtain ⟨u, hu, -, rfl⟩ := Set.mem_of_indicator_ne_zero hx
    rw [nsmul_add]
    exact add_mem h1 (nsmul_mem (nsmul_mem hu K) K)
end Coset
open Classical in

def cosetDatum {t : T} {p : Pair T} (d : FinDatum G t p) (K : ℕ) (r : WO (G.pS p) (G.pT p)) : FinDatum G t p :=
  if h : 0 < K ∧ IsHalf d.e r ∧ K • r ∈ pairLat G p then
    { d with fn := (halfCoset d.e (pairLat G p) K r).indicator 1, sb := isSBHalf_halfCoset_indicator h.1 h.2.1 h.2.2 }
  else d
section Reps
variable {D : D7} {m n : ℕ}
end Reps
section Main
variable {U : Set T}
end Main
end GlobalTheory.RowTest
end


