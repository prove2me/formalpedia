-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.exists_covering_genSheaf_ext_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:29.404481+00:00
-- url     : https://prove2.me/submissions/cd7d166d-5bc9-49fa-a66b-8182c4deb770

import Mathlib
import Definitions.hex_e1.hex_93.Def_WeilConjectures_PoincareDuality_RelDualityLocal
import Theorems.hex_31.hex_a3.Thm_WeilConjectures_Etale_B7_exists_covering_ext_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.exists_covering_genSheaf_ext_eq_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

section GenCokernel

variable {X : Scheme.{0}} (N : ℕ)

lemma genSC_shortExact (hN : N ≠ 0) (V : X.Etale) : (genSC N V).ShortExact := by
  have hex : (genSC N V).Exact :=
    ShortComplex.exact_of_g_is_cokernel (genSC N V) (freeToGenIsColimit N V)
  have : Mono (genSC N V).f := LambdaInj.mono_nsmul_freeSheaf (smallEtaleSiteTopology X) V hN
  have : Epi (genSC N V).g := epi_freeToGen N V
  exact ⟨hex⟩

/-- Higher Ext classes from a generator sheaf die locally -/
theorem _root_.solution (hN : N ≠ 0) (G : SmallEtaleAbelianSheaf X)
    (hdiv : Epi (N • 𝟙 G)) (q : ℕ) {T : X.Etale} (x : Ext (genSheaf T N) G (q + 1)) :
    ∃ R ∈ smallEtaleSiteTopology X T, ∀ {T' : X.Etale} (a : T' ⟶ T), R a →
      (Ext.mk₀ (genHomOf N a)).comp x (zero_add _) = 0 := by
  have hls : Sheaf.IsLocallySurjective (N • 𝟙 G) :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{1} (N • 𝟙 G)).2 hdiv
  haveI : Presheaf.IsLocallySurjective (smallEtaleSiteTopology X) (N • 𝟙 G).hom := hls

  obtain ⟨R₁, hR₁, hx'⟩ := B7.exists_covering_ext_eq_zero (smallEtaleSiteTopology X) q G
    ((Ext.mk₀ (freeToGen N T)).comp x (zero_add _))
  have step : ∀ (T₁ : X.Etale) (a : T₁ ⟶ T), R₁ a →
      ∃ R₂ ∈ smallEtaleSiteTopology X T₁, ∀ {T₂ : X.Etale} (b : T₂ ⟶ T₁), R₂ b →
        (Ext.mk₀ (genHomOf N b)).comp ((Ext.mk₀ (genHomOf N a)).comp x (zero_add _))
          (zero_add _) = 0 := by
    intro T₁ a ha
    have h0 : (Ext.mk₀ (freeToGen N T₁)).comp ((Ext.mk₀ (genHomOf N a)).comp x (zero_add _))
        (zero_add _) = 0 := by
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← freeToGen_naturality,
        ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
      exact hx' a ha

    obtain ⟨z, hz⟩ : ∃ z : Ext (freeSheaf (smallEtaleSiteTopology X) T₁) G q,
        (genSC_shortExact N hN T₁).extClass.comp z (add_comm 1 q) =
          (Ext.mk₀ (genHomOf N a)).comp x (zero_add _) :=
      Ext.contravariant_sequence_exact₃ (genSC_shortExact N hN T₁) G _ h0 (add_comm 1 q)
    have hz2 : ∃ R₂ ∈ smallEtaleSiteTopology X T₁, ∀ {T₂ : X.Etale} (b : T₂ ⟶ T₁), R₂ b →
        (genSC_shortExact N hN T₂).extClass.comp
          ((Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology X)).map b)).comp z (zero_add q))
          (add_comm 1 q) = 0 := by
      clear hz h0
      cases q with
      | zero =>

        obtain ⟨c, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
        refine ⟨Presheaf.imageSieve (N • 𝟙 G).hom
          (homFreeSheafEquiv (smallEtaleSiteTopology X) T₁ G c),
          Presheaf.imageSieve_mem (J := smallEtaleSiteTopology X) (N • 𝟙 G).hom _, ?_⟩
        intro T₂ b hb
        obtain ⟨t', ht'⟩ := hb
        have e : (freeSheafFunctor (smallEtaleSiteTopology X)).map b ≫ c =
            (N • 𝟙 (freeSheaf (smallEtaleSiteTopology X) T₂)) ≫
              (homFreeSheafEquiv (smallEtaleSiteTopology X) T₂ G).symm t' := by
          apply (homFreeSheafEquiv (smallEtaleSiteTopology X) T₂ G).injective
          rw [homFreeSheafEquiv_naturality, ← ht', Preadditive.nsmul_comp, Category.id_comp,
            ← Category.comp_id ((homFreeSheafEquiv (smallEtaleSiteTopology X) T₂ G).symm t'),
            ← Preadditive.comp_nsmul, homFreeSheafEquiv_comp, Equiv.apply_symm_apply]
        have e' : (Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology X)).map b)).comp
            (Ext.mk₀ c) (zero_add 0) =
            (Ext.mk₀ (N • 𝟙 (freeSheaf (smallEtaleSiteTopology X) T₂))).comp
              (Ext.mk₀ ((homFreeSheafEquiv (smallEtaleSiteTopology X) T₂ G).symm t'))
              (zero_add 0) :=
          (Ext.mk₀_comp_mk₀ _ _).trans ((congrArg Ext.mk₀ e).trans (Ext.mk₀_comp_mk₀ _ _).symm)
        exact (congrArg (fun w ↦ (genSC_shortExact N hN T₂).extClass.comp w (add_comm 1 0)) e').trans
          ((genSC_shortExact N hN T₂).extClass_comp_assoc _)
      | succ q' =>
        obtain ⟨R₂, hR₂, hz'⟩ := B7.exists_covering_ext_eq_zero (smallEtaleSiteTopology X) q' G z
        exact ⟨R₂, hR₂, fun b hb ↦ (congrArg
          (fun w ↦ (genSC_shortExact N hN _).extClass.comp w (add_comm 1 (q' + 1))) (hz' b hb)).trans
          (Ext.comp_zero _ _ _ _ _)⟩
    obtain ⟨R₂, hR₂, hR₂z⟩ := hz2
    refine ⟨R₂, hR₂, fun {T₂} b hb ↦ ?_⟩
    have nat : (genSC_shortExact N hN T₂).extClass.comp
        (Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology X)).map b)) (add_zero 1) =
        (Ext.mk₀ (genHomOf N b)).comp (genSC_shortExact N hN T₁).extClass (zero_add 1) :=
      ShortComplex.ShortExact.extClass_naturality _ _ (genSCMap N b)
    calc (Ext.mk₀ (genHomOf N b)).comp ((Ext.mk₀ (genHomOf N a)).comp x (zero_add _)) (zero_add _)
        = (Ext.mk₀ (genHomOf N b)).comp ((genSC_shortExact N hN T₁).extClass.comp z (add_comm 1 q))
            (zero_add _) :=
          congrArg (fun w ↦ (Ext.mk₀ (genHomOf N b)).comp w (zero_add (q + 1))) hz.symm
      _ = ((Ext.mk₀ (genHomOf N b)).comp (genSC_shortExact N hN T₁).extClass (zero_add 1)).comp z
            (add_comm 1 q) :=
          (Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 q) (by omega)).symm
      _ = ((genSC_shortExact N hN T₂).extClass.comp
            (Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology X)).map b)) (add_zero 1)).comp z
            (add_comm 1 q) :=
          congrArg (fun w ↦ w.comp z (add_comm 1 q)) nat.symm
      _ = (genSC_shortExact N hN T₂).extClass.comp
            ((Ext.mk₀ ((freeSheafFunctor (smallEtaleSiteTopology X)).map b)).comp z (zero_add q))
            (add_comm 1 q) :=
          Ext.comp_assoc _ _ _ (add_zero 1) (zero_add q) (by omega)
      _ = 0 := hR₂z b hb
  choose R₂ hR₂ hR₂k using step
  refine ⟨Sieve.bind R₁.arrows (@fun T₁ a ha ↦ R₂ T₁ a ha),
    (smallEtaleSiteTopology X).bind_covering (R := @fun T₁ a ha ↦ R₂ T₁ a ha) hR₁
      (@fun T₁ a ha ↦ hR₂ T₁ a ha), ?_⟩
  rintro T' _ ⟨T₁, b, a, ha, hb, rfl⟩
  rw [← genHomOf_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
  exact hR₂k T₁ a ha b hb

end GenCokernel

end WeilConjectures.PoincareDuality
end

end
