-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtJoin.exists_normal_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:41.571064+00:00
-- url     : https://prove2.me/submissions/2431462c-218e-40c6-9c19-98a8d035725d

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
import Theorems.hex_5f.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_mem_ctrSet
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_inChart_parts
import Theorems.hex_7b.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_stalk_normal
import Theorems.hex_c6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_exists_normal_pModel
import Theorems.hex_f4.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_exists_normal_model
import Theorems.hex_ed.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_HtJoin_prod_joinVec
import Theorems.hex_b4.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_mem_ctrSet
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_cd.hex_4b.Thm_GlobalTheory_T_existsUnique_dominating_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
theorem _root_.solution : ∀ (Ω₁ Ω₂ Ω : Type) [Field Ω₁] [Field Ω₂] [Field Ω] [CharZero Ω] (i₁ : Ω₁ →+* Ω) (i₂ : Ω₂ →+* Ω) (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] (J₁ : K₁ → Type) (J₂ : K₂ → Type) [∀ k, Fintype (J₁ k)] [∀ k, Fintype (J₂ k)] (y₁ : (Σ k, J₁ k) → Ω₁) (y₂ : (Σ k, J₂ k) → Ω₂) (X₁ X₂ : Scheme.{0}) (ξ₁ : Spec (CommRingCat.of Ω₁) ⟶ X₁) (ξ₂ : Spec (CommRingCat.of Ω₂) ⟶ X₂), (letI := i₁.toAlgebra; Module.Finite Ω₁ Ω) → (∀ q : X₁, genPt ξ₁ ⤳ q) → (∀ q : X₂, genPt ξ₂ ⤳ q) → CoordTie ℤ ξ₁ (fun c' : (k : K₁) → J₁ k => ∏ k, y₁ ⟨k, c' k⟩) → CoordTie ℤ ξ₂ (fun c' : (k : K₂) → J₂ k => ∏ k, y₂ ⟨k, c' k⟩) → ∃ (m : ℕ) (w : Fin m → Ω) (y : (Σ k : K₁ ⊕ K₂ ⊕ Unit, Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k) → Ω) (Z : Scheme.{0}) (ξ : Spec (CommRingCat.of Ω) ⟶ Z) (h₁ : Z ⟶ X₁) (h₂ : Z ⟶ X₂), (∀ k a, y ⟨.inl k, a⟩ = i₁ (y₁ ⟨k, a⟩)) ∧ (∀ k a, y ⟨.inr (.inl k), a⟩ = i₂ (y₂ ⟨k, a⟩)) ∧ (∀ a, y ⟨.inr (.inr ()), a⟩ = w a) ∧ (∀ q : Z, genPt ξ ⤳ q) ∧ CoordTie ℤ ξ (fun c' : (k : K₁ ⊕ K₂ ⊕ Unit) → Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k => ∏ k, y ⟨k, c' k⟩) ∧ (∀ q : Z, IsDomain (Z.presheaf.stalk q) ∧ IsIntegrallyClosed (Z.presheaf.stalk q)) ∧ Dominates ξ ξ₁ h₁ i₁ ∧ Dominates ξ ξ₂ h₂ i₂ := by
  intro Ω₁ Ω₂ Ω _ _ _ _ i₁ i₂ K₁ K₂ _ _ J₁ J₂ _ _ y₁ y₂ X₁ X₂ ξ₁ ξ₂ hfin ha₁ ha₂ ht₁ ht₂
  obtain ⟨κ', _, y', M', hN, hc₁, hc₂⟩ := exists_normal_model i₁ i₂ _ _ hfin ht₁ ht₂
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ'
  let w : Fin m → Ω := fun a => y' (e.symm a)
  let a₁ : (Σ k, J₁ k) → Ω := fun q => i₁ (y₁ q)
  let a₂ : (Σ k, J₂ k) → Ω := fun q => i₂ (y₂ q)
  let y := joinVec a₁ a₂ w
  let s := fun c' : (k : K₁ ⊕ K₂ ⊕ Unit) → Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k => ∏ k, y ⟨k, c' k⟩
  let π₁ : ((k : K₁ ⊕ K₂ ⊕ Unit) → Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k) → (k : K₁) → J₁ k := fun c k => c (.inl k)
  let π₂ : ((k : K₁ ⊕ K₂ ⊕ Unit) → Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k) → (k : K₂) → J₂ k :=
    fun c k => c (.inr (.inl k))
  let π₃ : ((k : K₁ ⊕ K₂ ⊕ Unit) → Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k) → κ' := fun c => e.symm (c (.inr (.inr ())))
  let x₁ : ((k : K₁) → J₁ k) → Ω₁ := fun c' => ∏ k, y₁ ⟨k, c' k⟩
  let x₂ : ((k : K₂) → J₂ k) → Ω₂ := fun c' => ∏ k, y₂ ⟨k, c' k⟩
  let U₁ : ((k : K₁) → J₁ k) → Ω := fun j => i₁ (x₁ j)
  let U₂ : ((k : K₂) → J₂ k) → Ω := fun j => i₂ (x₂ j)
  have hs : ∀ c, s c = U₁ (π₁ c) * U₂ (π₂ c) * y' (π₃ c) := by
    intro c
    show ∏ k, joinVec a₁ a₂ w ⟨k, c k⟩ = _
    rw [prod_joinVec]
    simp only [map_prod, a₁, a₂, w, π₁, π₂, π₃, U₁, U₂, x₁, x₂]
  have ho : ∀ c₁ c₂ c₃, ∃ c, π₁ c = c₁ ∧ π₂ c = c₂ ∧ π₃ c = c₃ := fun c₁ c₂ c₃ =>
    ⟨joinIdx c₁ c₂ (e c₃), rfl, rfl, by simp [π₃, joinIdx]⟩
  haveI : ∀ k : K₁ ⊕ K₂ ⊕ Unit, Finite (Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k) := by
    rintro (k | k | k)
    · exact inferInstanceAs (Finite (J₁ k))
    · exact inferInstanceAs (Finite (J₂ k))
    · exact inferInstanceAs (Finite (Fin m))
  obtain ⟨N, hNN⟩ := exists_normal_pModel (u₁ := U₁) (u₂ := U₂) hs ho M' hN hc₁ hc₂
  have key : ∀ {c p}, InChart N.ξ s c p → InChart N.ξ U₁ (π₁ c) p ∧ InChart N.ξ U₂ (π₂ c) p ∧ InChart N.ξ y' (π₃ c) p :=
    fun h => inChart_parts hs ho h
  obtain ⟨h₁, hh₁, -⟩ := GlobalTheory.T.existsUnique_dominating_map ℤ Ω₁ _ _ (pModelOfTie ha₁ ht₁) ℤ Ω _ s N i₁ fun p' => by
    obtain ⟨c, hc⟩ := N.tie.cover p'
    exact mem_ctrSet (x := x₁) i₁ (key hc).1
  obtain ⟨h₂, hh₂, -⟩ := GlobalTheory.T.existsUnique_dominating_map ℤ Ω₂ _ _ (pModelOfTie ha₂ ht₂) ℤ Ω _ s N i₂ fun p' => by
    obtain ⟨c, hc⟩ := N.tie.cover p'
    exact mem_ctrSet (x := x₂) i₂ (key hc).2.1
  exact ⟨m, w, y, N.X, N.ξ, h₁, h₂, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, N.all, N.tie, stalk_normal N hNN, hh₁, hh₂⟩
end GlobalTheory.CompanionTheory.Ar.HtJoin
