-- Prove2me | Definitions.hex_b8.hex_4b.Def_WeilConjectures_P1Proper_EtalenessHeavy
-- name    : WeilConjectures_P1Proper_EtalenessHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:34:19.866009+00:00
-- url     : https://prove2.me/theorems/b84bc07c-186f-5042-8a48-1330dd27e30a
-- title:
--   Algebraization of a system of finite étale covers over thickenings is étale
-- statement:
--   Let $R$ be noetherian and $I$-adically complete, $f:X\to\operatorname{Spec}R$ proper, and a compatible system of finite étale covers of the thickenings $X_n=X\times_R R/I^{n+1}$. The finite cover of $X$ algebraizing it is étale (`exists_finiteEtale_of_thickening_system`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_P1Proper_Etaleness`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Stacks Project, Tag 0A48; Grothendieck existence theorem (EGA III₁, §5); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_b3.Def_WeilConjectures_P1Proper_AdicTruncations
import Definitions.hex_96.hex_12.Def_WeilConjectures_P1Proper_FlatnessModuloPowers
import Theorems.hex_3a.hex_71.Thm_WeilConjectures_P1Proper_etale_of_forall_etale_pullback_truncSpec
import Definitions.hex_94.hex_c3.Def_WeilConjectures_P1Proper_Etaleness

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Algebraization of a system of finite étale covers over thickenings is étale -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

section Sections

variable {X Y S T : Scheme.{u}} {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
  (H : IsPullback g iY iX f)
  {US : S.Opens} {UT : T.Opens} {UX : X.Opens} (hUST : UT ≤ f ⁻¹ᵁ US) (hUSX : UX ≤ iX ⁻¹ᵁ US)
  {UY : Y.Opens} (hUY : UY = g ⁻¹ᵁ UX ⊓ iY ⁻¹ᵁ UT)

end Sections

section Local

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

end Local

section Global

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R}
  {X U : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f] (G : U ⟶ X) [IsFinite G]

end Global

section Final

variable {R : Type u} [CommRing R] {I : Ideal R}

theorem exists_finiteEtale_of_thickening_system [IsNoetherianRing R] [IsAdicComplete I R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsProper f]
    (Y : ℕ → Scheme.{u}) (g : ∀ n : ℕ, Y n ⟶ pullback f (truncSpec R I n))
    [∀ n : ℕ, IsFinite (g n)] [∀ n : ℕ, Etale (g n)] (yn : ∀ n : ℕ, Y n ⟶ Y (n + 1))
    (hY : ∀ n : ℕ, IsPullback (yn n) (g n) (g (n + 1)) (truncXn f n)) :
    ∃ (Yf : Scheme.{u}) (G : Yf ⟶ X) (_ : IsFinite G) (_ : Etale G)
      (e : ∀ n : ℕ, pullback G (pullback.fst f (truncSpec R I n)) ≅ Y n),
      (∀ n : ℕ, (e n).hom ≫ g n = pullback.snd G (pullback.fst f (truncSpec R I n))) ∧
      (∀ n : ℕ,
        pullback.map G (pullback.fst f (truncSpec R I n)) G
            (pullback.fst f (truncSpec R I (n + 1))) (𝟙 Yf) (truncXn f n) (𝟙 X)
            (by rw [Category.comp_id, Category.id_comp])
            (by rw [Category.comp_id, truncXn_fst]) ≫ (e (n + 1)).hom =
          (e n).hom ≫ yn n) := by
  obtain ⟨Yf, G, hGf, e, he₁, he₂⟩ := exists_isFinite_of_compatible_system f Y g yn hY
  have hG : ∀ n : ℕ, Etale (pullback.snd G (pullback.fst f (truncSpec R I n))) := by
    intro n
    rw [← he₁ n]
    infer_instance
  exact ⟨Yf, G, hGf,
    etale_of_forall_etale_pullback_truncSpec f G (IsAdicComplete.le_jacobson_bot I) hG,
    e, he₁, he₂⟩

end Final

end WeilConjectures.P1Proper


