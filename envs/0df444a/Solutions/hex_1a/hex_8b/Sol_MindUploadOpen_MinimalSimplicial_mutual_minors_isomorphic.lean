-- Prove2me | solution 1 for MindUploadOpen.MinimalSimplicial.mutual_minors_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:48.913365+00:00
-- url     : https://prove2.me/submissions/dfc1cbde-b538-4c6d-864c-29feab8bfee4

import Definitions.hex_1c.hex_de.Def_MOP_MinimalSimplicial

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.MinimalSimplicial

lemma mmi_morph_comp {n m k : ℕ} {C : Code n} {D : Code m} {E : Code k}
    (f : C → D) (g : D → E) (hf : IsMorphism C D f) (hg : IsMorphism D E g) :
    IsMorphism C E (g ∘ f) :=
  fun T hT => hf _ (hg T hT)

theorem solution
    (n m : ℕ) (C : Code n) (D : Code m)
    (hCzero : ∅ ∈ C) (hDzero : ∅ ∈ D)
    (hCD : IsMinor C D) (hDC : IsMinor D C) :
    CodeIsomorphic C D := by
  obtain ⟨f, hf, hfs⟩ := hCD
  obtain ⟨g, hg, hgs⟩ := hDC
  have hhs : Function.Surjective (f ∘ g) := hfs.comp hgs
  have hhi : Function.Injective (f ∘ g) := Finite.injective_iff_surjective.mpr hhs
  have hgi : Function.Injective g := Function.Injective.of_comp hhi
  have hhm : IsMorphism C C (f ∘ g) := mmi_morph_comp g f hg hf
  let eh := Equiv.ofBijective (f ∘ g) ⟨hhi, hhs⟩
  have hinv : IsMorphism C C (fun c => eh.symm c) := by
    intro T hT
    let Φ : {T : Set C // ProperTrunk C T} → {T : Set C // ProperTrunk C T} :=
      fun T => ⟨(f ∘ g) ⁻¹' T.1, hhm T.1 T.2⟩
    have hΦ : Function.Injective Φ := by
      intro A B hAB
      apply Subtype.ext
      have := congrArg Subtype.val hAB
      exact Set.preimage_injective.mpr hhs this
    obtain ⟨T', hT'⟩ := (Finite.surjective_of_injective hΦ) ⟨T, hT⟩
    have hT'' : (f ∘ g) ⁻¹' T'.1 = T := congrArg Subtype.val hT'
    have hpre : (fun c => eh.symm c) ⁻¹' T = T'.1 := by
      ext c
      rw [Set.mem_preimage, ← hT'', Set.mem_preimage]
      have : (f ∘ g) (eh.symm c) = c := eh.apply_symm_apply c
      rw [this]
    rw [hpre]
    exact T'.2
  let e := Equiv.ofBijective g ⟨hgi, hgs⟩
  refine ⟨e, ?_, ?_⟩
  · exact hg
  · have heq : (fun d => e.symm d) = (fun c => eh.symm c) ∘ f := by
      funext d
      obtain ⟨c, rfl⟩ := hgs d
      have h1 : e.symm (g c) = c := e.symm_apply_apply c
      have h2 : eh.symm (f (g c)) = c := eh.symm_apply_apply c
      simp only [Function.comp]
      rw [h1, h2]
    rw [heq]
    exact mmi_morph_comp f (fun c => eh.symm c) hf hinv
