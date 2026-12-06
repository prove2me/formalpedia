-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZInd.hasFiniteLength_parInd_std
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:19:16.522201+00:00
-- url     : https://prove2.me/submissions/931cc71a-0ea3-487f-8f2b-525de925139f

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_1c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlocksParabolicInductionFiniteLength
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Theorems.hex_89.hex_e2.Thm_GlobalTheory_CompanionTheory_BZInd_continuous_leviTo
import Theorems.hex_f8.hex_bb.Thm_GlobalTheory_CompanionTheory_BZInd_isSmoothChar_adj
import Theorems.hex_27.hex_45.Thm_GlobalTheory_CompanionTheory_BZInd_leviTo_surjective
import Theorems.hex_92.hex_40.Thm_GlobalTheory_CompanionTheory_BZInd_toIndMap_injective
import Theorems.hex_5a.hex_27.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_twist_iff
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_SmGL_hasFiniteLength_comp_iff
import Theorems.hex_e5.hex_5c.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_parabolicInd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL
namespace GlobalTheory
namespace SmGL
section Transport
variable {F G H V : Type} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
end Transport
end SmGL
end GlobalTheory
end
end
section
noncomputable section
namespace GroundTheory.Automorphic
open Set Filter Topology
section General
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)
variable {ρ}
end General
end GroundTheory.Automorphic
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZInd
open GroundTheory.Automorphic.Parabolic (levi levi_le_blockUpper mem_levi sqrtModular invSqrtModular leviIncl
  parabolicInd parabolicIndSpace)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r : ℕ} {d : Fin r → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W)
    (hρ : IsSmooth ρ) (hl : HasFiniteLength ρ) : HasFiniteLength (parInd (stdE d) ρ) := by
  have hsm : GroundTheory.Automorphic.IsSmooth (carry ρ) := by
    intro v
    have hU : IsOpen ((leviTo k d) ⁻¹' {g | ρ g v = v} ∩
        ((adj k d).ker : Set (levi k (∑ a, d a) (pos d)))) :=
      ((hρ v).preimage continuous_leviTo).inter isSmoothChar_adj
    have h1 : (1 : levi k (∑ a, d a) (pos d)) ∈ (leviTo k d) ⁻¹' {g | ρ g v = v} ∩
        ((adj k d).ker : Set (levi k (∑ a, d a) (pos d))) := by
      refine ⟨?_, (adj k d).ker.one_mem⟩
      show ρ (leviTo k d 1) v = v
      simp
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hU.mem_nhds h1) ?_)
    rintro x ⟨hx1, hx2⟩
    rw [SetLike.mem_coe, GroundTheory.Automorphic.mem_stabilizerOf]
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hx2
    show ((adj k d x : ℂˣ) : ℂ) • ρ (leviTo k d x) v = v
    rw [hx2, Units.val_one, one_smul]
    exact hx1
  have hfl : GlobalTheory.SmGL.HasFiniteLength (carry ρ) :=
    (GlobalTheory.JacquetBlocks.hasFiniteLength_twist_iff _ _).2
      ((GlobalTheory.SmGL.hasFiniteLength_comp_iff ρ (leviTo k d) leviTo_surjective).2 hl)
  have hind : GroundTheory.Automorphic.HasFiniteLength (parabolicInd k (∑ a, d a) (pos d) (carry ρ)) :=
    GroundTheory.Automorphic.Parabolic.hasFiniteLength_parabolicInd hsm hfl
  obtain ⟨hgt, hlt⟩ :=
    (GlobalTheory.SmGL.hasFiniteLength_iff_wellFounded (parabolicInd k (∑ a, d a) (pos d) (carry ρ))).1 hind
  haveI := hgt
  haveI := hlt
  rw [GlobalTheory.SmGL.hasFiniteLength_iff_wellFounded]
  let φ : Subrepresentation (parInd (stdE d) ρ) →
      Subrepresentation (parabolicInd k (∑ a, d a) (pos d) (carry ρ)) := fun U =>
    ⟨U.toSubmodule.map (toIndMap ρ).toLinearMap, by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨parInd (stdE d) ρ g x, U.apply_mem_toSubmodule g hx,
        Representation.IntertwiningMap.isIntertwining _ _ (toIndMap ρ) g x⟩⟩
  have hmono : Monotone φ := fun U V h => by
    show U.toSubmodule.map (toIndMap ρ).toLinearMap ≤ V.toSubmodule.map (toIndMap ρ).toLinearMap
    exact Submodule.map_mono h
  have hinj : Function.Injective φ := fun U V h =>
    Subrepresentation.toSubmodule_injective
      (Submodule.map_injective_of_injective (toIndMap_injective ρ)
        (congrArg Subrepresentation.toSubmodule h))
  have hφ : StrictMono φ := hmono.strictMono_of_injective hinj
  exact ⟨hφ.wellFoundedGT, hφ.wellFoundedLT⟩
