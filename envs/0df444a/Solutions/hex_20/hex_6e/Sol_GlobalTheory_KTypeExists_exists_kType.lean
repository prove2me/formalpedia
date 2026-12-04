-- Prove2me | solution 1 for GlobalTheory.KTypeExists.exists_kType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:48:21.099355+00:00
-- url     : https://prove2.me/submissions/c7e90b9e-b9e6-4f91-a65a-0d2c5749902f

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_10.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDerivedActionFiniteDimUnitaryRep
import Definitions.hex_f9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightCompactDominanceOfMemHighestWeightSpan
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_KTypeExists_exists_highest
import Theorems.hex_e1.hex_b0.Thm_GlobalTheory_KTypeExists_exists_minimal
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_KTypeExists_exists_smooth_restrict
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_cd.hex_70.Thm_Formalism_REAL_kFacts
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.KTypeExists
open Formalism.REAL GlobalTheory.UnitaryDerived GlobalTheory.UnitaryHighestWeight
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.KTypeExists
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : GlobalTheory.HolDict.Mt n → (H →L[ℂ] H)), IsURepOn (UJset ε) σ → ∀ S : Submodule ℂ H, FiniteDimensional ℂ S →
    IsKStableOn ε σ S → S ≠ ⊥ → ∃ (μ : Fin n → ℝ) (S' : Submodule ℂ H), S' ≤ S ∧ IsKTypeOf ε σ μ S' := by
  intro n ε H _ _ σ hσ S _ hS h0
  obtain ⟨S', hle, hne, hst, hmin⟩ := exists_minimal S hS h0
  haveI : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le hle
  haveI : Nontrivial S' := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨π, hs, h1, hK, hπ⟩ := exists_smooth_restrict hσ S' hst
  have hiso : ∀ g ∈ Kset ε, ∀ v, ‖π g v‖ = ‖v‖ := fun g hg v => by
    rw [Submodule.coe_norm, hπ g hg, hσ.2.1 g ((kFacts n ε).1 g hg), Submodule.coe_norm]
  have hwt : ∀ (μ : Fin n → ℝ) (v : S'), IsWtOn (Kset ε) π μ v ↔ IsWtOn (Kset ε) σ μ (v : H) := fun μ v =>
    forall₂_congr fun θ hθ => by rw [← hπ _ hθ, ← Submodule.coe_smul, Subtype.coe_inj]
  obtain ⟨Λ, ⟨x, hx, hxw⟩, hΛ⟩ := exists_highest hs h1 hK hiso fun T hT => by
    rcases hmin (T.map S'.subtype) (Submodule.map_subtype_le _ _) (by
      rintro g hg _ ⟨v, hv, rfl⟩
      exact ⟨π g v, hT g hg v hv, hπ g hg v⟩) with h | h
    · exact Or.inl (Submodule.map_injective_of_injective S'.injective_subtype (by rw [h, Submodule.map_bot]))
    · exact Or.inr (Submodule.map_injective_of_injective S'.injective_subtype
        (by rw [h, Submodule.map_top, Submodule.range_subtype]))
  refine ⟨Λ, S', hle, inferInstance, hst, hmin, ⟨x, x.2, fun h => hx (Subtype.ext h), (hwt Λ x).1 hxw⟩,
    fun μ v hv hv0 hw => hΛ μ ⟨v, hv⟩ (fun h => hv0 (congrArg Subtype.val h)) ((hwt μ ⟨v, hv⟩).2 hw)⟩
end GlobalTheory.KTypeExists
