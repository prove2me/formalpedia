-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.etaleLocalLiftHyp_of_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:17:07.651672+00:00
-- url     : https://prove2.me/submissions/19f12959-a9ef-4a5b-bc5e-7c18d24c4bcb

import Mathlib
import Theorems.hex_96.hex_67.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isFrobPow
import Theorems.hex_57.hex_bf.Thm_WeilConjectures_TraceFormula_Finiteness_frob_apply
import Theorems.hex_8c.hex_e9.Thm_WeilConjectures_TraceFormula_Finiteness_isIso_relFrob
import Theorems.hex_96.hex_01.Thm_WeilConjectures_TraceFormula_Finiteness_universallyInjective_frob

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.etaleLocalLiftHyp_of_sandwich`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

variable {p}

/-- Étale-local lifting from one Frobenius factorization -/
theorem _root_.solution {N : ℕ} {T' T : Scheme.{0}} (b : T' ⟶ T)
    (fT : T ⟶ Spec (.of (ZMod p))) (k : T ⟶ T') (FT' : T' ⟶ T')
    (hFT' : IsFrobPow p N (b ≫ fT) FT') (hk' : b ≫ k = FT') : EtaleLocalLiftHyp b := by
  intro U' e' he' u'
  obtain ⟨FU, hFU⟩ := exists_isFrobPow p N (e' ≫ b ≫ fT)
  have hR := isIso_relFrob e' hFU hFT'
  set R := (pullback.lift FU e' (frob_naturality e' rfl hFU hFT') : U' ⟶ pullback e' FT')
  have hRfst : R ≫ pullback.fst e' FT' = FU := pullback.lift_fst _ _ _
  have hRsnd : R ≫ pullback.snd e' FT' = e' := pullback.lift_snd _ _ _
  let f := pullback.snd e' k
  have : Etale f := MorphismProperty.pullback_snd _ _ he'
  have hα : (pullback.fst f b ≫ pullback.fst e' k) ≫ e' = pullback.snd f b ≫ FT' := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, hk']
  let α : pullback f b ⟶ pullback e' FT' := pullback.lift _ _ hα
  refine ⟨_, f, inferInstance, α ≫ inv R, ?_, ?_⟩
  · have hi : inv R ≫ e' = pullback.snd e' FT' := by rw [IsIso.inv_comp_eq, hRsnd]
    rw [Category.assoc, hi]
    exact pullback.lift_snd _ _ _
  · have : UniversallyInjective FT' := universallyInjective_frob hFT'
    have : UniversallyInjective (pullback.fst e' FT') :=
      MorphismProperty.pullback_fst (P := @UniversallyInjective) _ _ inferInstance
    have h1 : e' u' = k (b (e' u')) := by
      rw [← Scheme.Hom.comp_apply, hk', frob_apply hFT']
    obtain ⟨u, hu1, hu2⟩ := Scheme.Pullback.exists_preimage_pullback u' (b (e' u')) h1
    obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := b) u (e' u')
      (by rw [hu2])
    refine ⟨w, ?_⟩
    have hαw : α w = R u' := by
      apply (pullback.fst e' FT').injective
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hRfst, frob_apply hFU]
      rw [pullback.lift_fst, Scheme.Hom.comp_apply, hw1, hu1]
    rw [Scheme.Hom.comp_apply, hαw, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    rfl

variable (p)

variable {p}

end WeilConjectures.TraceFormula.Finiteness
end

end
