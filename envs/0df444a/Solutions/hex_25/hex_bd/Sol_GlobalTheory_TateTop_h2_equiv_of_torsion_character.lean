-- Prove2me | solution 1 for GlobalTheory.TateTop.h2_equiv_of_torsion_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:58.73519+00:00
-- url     : https://prove2.me/submissions/452e71ae-39b0-44c0-9490-f597670af7c8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_a3.hex_75.Thm_GlobalTheory_TateTop_finite_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
variable {χ : G →* ℤ_[l]ˣ} {M : Type} [AddCommGroup M] [Module ℤ_[l] M] {r : ℕ}
namespace GlobalTheory.TateTop
theorem _root_.solution [CompactSpace G] {c : G × G → ℤ_[l]} (h : ∀ r, Gen χ r c)
    (htor : ∀ a : M, ∃ r : ℕ, (l : ℤ_[l]) ^ r • a = 0) {O : Type} [CommRing O] [Module O M]
    [SMulCommClass ℤ_[l] O M] (π : Representation O G M) (hπ : ∀ g x, π g x = (χ g : ℤ_[l]) • x) :
    Nonempty (ReciprocityTheory.Def.H2 π ⊤ ≃ₗ[O] M) := by
  have hZ : ∀ z : G × G → M, z ∈ ReciprocityTheory.Def.Z2 π ⊤ ↔ IsCoc χ z := fun z => by
    refine ⟨fun hz => ⟨hz.1.1, fun g k m => ?_⟩, fun hz => ⟨⟨hz.1, fun _ => trivial⟩, ?_⟩⟩
    · rw [← hπ]
      exact congrFun hz.2 (g, k, m)
    · funext x
      have := hz.2 x.1 x.2.1 x.2.2
      rw [← hπ] at this
      exact this
  have hd : ∀ b : G → M, ReciprocityTheory.Def.d1 π b = cob χ b := fun b => by
    funext p
    rw [cob, ← hπ]
    rfl
  have h1 : ∀ x : M, IsCoc χ fun p => c p • x := fun x => by
    obtain ⟨r, hf, hM⟩ := finite_span htor (Set.finite_singleton x)
    exact ((h r _ hM).1 ⟨x, Submodule.subset_span rfl⟩).map (Submodule.subtype _)
  let Φ : M →ₗ[O] ReciprocityTheory.Def.Z2 π ⊤ :=
    { toFun := fun x => ⟨fun p => c p • x, (hZ _).2 (h1 x)⟩
      map_add' := fun x y => Subtype.ext (funext fun p => smul_add _ _ _)
      map_smul' := fun a x => Subtype.ext (funext fun p => smul_comm _ _ _) }
  refine ⟨(LinearEquiv.ofBijective ((Submodule.mkQ _).comp Φ) ⟨?_, fun y => ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, hb, hbx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    rw [hd] at hbx
    obtain ⟨r, hf, hM⟩ := finite_span htor (hb.1.range_finite.insert x)
    have h3 := (h r _ hM).2.2 ⟨x, Submodule.subset_span (Set.mem_insert _ _)⟩
      (fun g => ⟨b g, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨g, rfl⟩)⟩)
      (IsLocallyConstant.desc _ Subtype.val hb.1 Subtype.val_injective)
      fun p => Subtype.ext (congrFun hbx p).symm
    exact congrArg Subtype.val h3
  · obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hz' := (hZ z).1 hz
    obtain ⟨r, hf, hM⟩ := finite_span htor hz'.1.range_finite
    obtain ⟨x, b, hb, hx⟩ := (h r _ hM).2.1 (fun p => ⟨z p, Submodule.subset_span ⟨p, rfl⟩⟩)
      ⟨IsLocallyConstant.desc _ Subtype.val hz'.1 Subtype.val_injective,
        fun g k m => Subtype.ext (hz'.2 g k m)⟩
    refine ⟨x, Eq.symm ((Submodule.Quotient.eq _).2 ?_)⟩
    refine Submodule.mem_map.2 ⟨fun g => (b g : M), ⟨hb.comp _, fun _ => trivial⟩, ?_⟩
    rw [hd]
    funext p
    exact (sub_eq_of_eq_add' (congrArg Subtype.val (hx p))).symm
end GlobalTheory.TateTop
