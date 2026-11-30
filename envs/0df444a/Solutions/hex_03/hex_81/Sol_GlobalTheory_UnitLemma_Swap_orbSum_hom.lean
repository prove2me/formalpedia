-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.orbSum_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:35:38.311189+00:00
-- url     : https://prove2.me/submissions/c609a5c0-8688-4a9f-9952-1f7b44e4425c

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_d0.hex_55.Thm_GlobalTheory_UnitLemma_Swap_mem_stabLat_iff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X


section
noncomputable section
namespace GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
section Gen
variable {E : Type} [Field E] {C : Type} [CommRing C] [Algebra E C] [Module.Finite E C]
end Gen
section Orb
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
private theorem mulLat_mulLat' (a b : A) (L : Submodule O A) :
    mulLat O a (mulLat O b L) = mulLat O (a * b) L := by
  ext y
  simp only [mulLat, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, mul_assoc a b w⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨b * w, ⟨w, hw, rfl⟩, (mul_assoc a b w).symm⟩
private theorem mulLat_one_inertia_eigenvalues (L : Submodule O A) : mulLat O (1 : A) L = L := by
  ext y
  simp [mulLat]
private theorem mem_stabLat_mulLat_iff (s u : Aˣ) (L : Submodule O A) :
    u ∈ stabLat O (mulLat O (s : A) L) ↔ u ∈ stabLat O L := by
  rw [mem_stabLat_iff, mem_stabLat_iff, mulLat_mulLat', mul_comm, ← mulLat_mulLat']
  constructor
  · intro h
    have := congrArg (mulLat O ((s⁻¹ : Aˣ) : A)) h
    simpa [mulLat_mulLat', mulLat_one_inertia_eigenvalues] using this
  · intro h
    rw [← h]
end Orb
variable {K : UQ}
section Half
variable {C : Type} [CommRing C] [Algebra K.E C] [Algebra K.O C] [IsScalarTower K.O K.E C] [Module.Finite K.E C]
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
end Half
namespace Half
variable {B : InvAlg K} {e : B.A} {π : B.A →ₐ[K.E] C}
end Half
end Half
end GlobalTheory.UnitLemma.Swap
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {O : Type} [CommRing O] {A A' : Type} [CommRing A] [Algebra O A] [CommRing A'] [Algebra O A']
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (G : Subgroup Aˣ) (θ : G →* A'ˣ) (hθ : Function.Surjective θ)
    (X : Set (Submodule O A)) (X' : Set (Submodule O A')) (e : X ≃ X')
    (hrel : ∀ (t : G) (L M : X), M.1 = mulLat O ((t : Aˣ) : A) L.1 ↔ (e M).1 = mulLat O ((θ t : A'ˣ) : A') (e L).1)
    (hint : ∀ t : G, (t : Aˣ) ∈ intUnits O A ↔ θ t ∈ intUnits O A') :
    orbSum O G X (fun _ => 1) = orbSum O ⊤ X' (fun _ => 1) := by

  have hr : ∀ L M : X, (∃ t ∈ G, (M : Submodule O A) = mulLat O (t : A) (L : Submodule O A)) ↔
      (∃ t ∈ (⊤ : Subgroup A'ˣ), ((e M) : Submodule O A') = mulLat O (t : A') ((e L) : Submodule O A')) := by
    intro L M
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨θ ⟨t, ht⟩, Subgroup.mem_top _, (hrel ⟨t, ht⟩ L M).1 h⟩
    · rintro ⟨s, -, h⟩
      obtain ⟨t, rfl⟩ := hθ s
      exact ⟨t, t.2, (hrel t L M).2 h⟩
  let Φ : Orb O G X ≃ Orb O ⊤ X' := Quot.congr e hr
  let W' : X' → ℕ := fun L' => (stabLat O (L' : Submodule O A') ⊓ ⊤).relIndex (intUnits O A' ⊓ ⊤)

  have hW' : ∀ L' M' : X', (∃ s ∈ (⊤ : Subgroup A'ˣ),
      (M' : Submodule O A') = mulLat O (s : A') (L' : Submodule O A')) → W' L' = W' M' := by
    rintro L' M' ⟨s, -, h⟩
    have hst : stabLat O (M' : Submodule O A') = stabLat O (L' : Submodule O A') := by
      ext u
      rw [h]
      exact mem_stabLat_mulLat_iff s u _
    show (stabLat O (L' : Submodule O A') ⊓ ⊤).relIndex _ = (stabLat O (M' : Submodule O A') ⊓ ⊤).relIndex _
    rw [hst]

  have key : ∀ L : X, (stabLat O (L : Submodule O A) ⊓ G).relIndex (intUnits O A ⊓ G) = W' (e L) := by
    intro L
    have h1 : (stabLat O (L : Submodule O A) ⊓ G).subgroupOf G =
        (stabLat O ((e L) : Submodule O A')).comap θ := by
      ext t
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_comap, mem_stabLat_iff, mem_stabLat_iff]
      exact ⟨fun h => (hrel t L L).1 h.1, fun h => ⟨(hrel t L L).2 h, t.2⟩⟩
    have h2 : (intUnits O A ⊓ G).subgroupOf G = (intUnits O A').comap θ := by
      ext t
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_comap]
      exact ⟨fun h => (hint t).1 h.1, fun h => ⟨(hint t).2 h, t.2⟩⟩
    show _ = (stabLat O ((e L) : Submodule O A') ⊓ ⊤).relIndex (intUnits O A' ⊓ ⊤)
    rw [← Subgroup.relIndex_subgroupOf (inf_le_right : intUnits O A ⊓ G ≤ G), h1, h2,
      Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hθ, inf_top_eq, inf_top_eq]
  unfold orbSum
  rw [← finsum_comp_equiv Φ]
  refine finsum_congr fun o => ?_
  have e1 : Φ o = Quot.mk _ (e (Quot.out o)) := by
    rw [← Quot.congr_mk e hr]
    exact congrArg Φ (Quot.out_eq o).symm
  have h1 : W' (Quot.out (Φ o)) = W' (e (Quot.out o)) :=
    (congrArg (Quot.lift W' hW') (Quot.out_eq (Φ o))).trans (congrArg (Quot.lift W' hW') e1)
  simp only [one_mul]
  exact congrArg (fun n : ℕ => (n : ℚ)) ((key (Quot.out o)).trans h1.symm)
end GlobalTheory.UnitLemma.Swap
