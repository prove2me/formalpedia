-- Prove2me | Definitions.hex_0c.hex_7e.Def_WeilConjectures_Etale_RootsTower
-- name    : WeilConjectures_Etale_RootsTower
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:47:07.711849+00:00
-- url     : https://prove2.me/theorems/0c7ea4dc-2c4f-5f16-8ecf-45235a300cba
-- title:
--   Compatibility of Kummer maps with reduction of roots of unity
-- statement:
--   Let $X$ be a scheme over a field $K$, $b,c>0$, $\zeta$ a primitive $bc$-th root of unity and $\zeta'=\zeta^c$. `redZN b c` is the reduction $\mathbb Z/bc\to\mathbb Z/b$; it intertwines the maps from constant sheaves to $\mathbb G_m$ and to $\mu_b$, $\mu_{bc}$ defined by $\zeta$ and $\zeta'$ (multiplication by $c$ on $\mathbb G_m$; the map $\mu_{bc}\to\mu_b$) (`phi_redZN`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 28 (Kummer theory), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ba.hex_62.Def_WeilConjectures_Etale_DivisorSequence
import Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
import Definitions.hex_d9.hex_a3.Def_WeilConjectures_Etale_KummerTower
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatibility of Kummer maps with reduction of roots of unity -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of K))
  (b c : ℕ) [NeZero b] [NeZero c] {ζ ζ' : K} (hζ : IsPrimitiveRoot ζ (b * c))
  (hζ' : IsPrimitiveRoot ζ' b) (hc : ζ ^ c = ζ')

/-- Reduction `ℤ/bc → ℤ/b` as a morphism of abelian groups. -/
def redZN : ZN.{u} (b * c) ⟶ ZN.{u} b :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((ZMod.castHom (dvd_mul_right b c) (ZMod b)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))

include hc in
lemma zetaHom_cast (k : ZMod (b * c)) :
    zetaHom b hζ' (ZMod.castHom (dvd_mul_right b c) (ZMod b) k) = c • zetaHom (b * c) hζ k := by
  rw [← ZMod.natCast_zmod_val k, map_natCast, zetaHom_natCast, zetaHom_natCast, ← ofMul_pow]
  congr 1
  apply Units.ext
  simp only [zetaUnit, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [← hc, ← pow_mul, ← pow_mul, mul_comm]

include hc in
lemma psi_redZN : (Functor.const X.Etaleᵒᵖ).map (redZN b c) ≫ psi s b hζ' =
    psi s (b * c) hζ ≫ (c • 𝟙 (Gm X)).hom := by
  ext U k
  apply Gm.unit_injective
  change Gm.unit X (psiApp s b hζ' U.unop (redZN b c k)) =
    Gm.unit X ((c • 𝟙 (Gm X)).hom.app U (psiApp s (b * c) hζ U.unop k))
  rw [Gm.nsmul_app, Gm.unit_nsmul, Gm.unit_psiApp, Gm.unit_psiApp, ← map_pow]
  congr 1
  change Additive.toMul (zetaHom b hζ' (ZMod.castHom (dvd_mul_right b c) (ZMod b) k.down)) = _
  rw [zetaHom_cast b c hζ hζ' hc, toMul_nsmul]

include hc in
lemma phiGm_redZN : (constantSheaf (Scheme.smallEtaleTopology X) Ab.{u + 1}).map (redZN b c) ≫
    phiGm s b hζ' = phiGm s (b * c) hζ ≫ (c • 𝟙 (Gm X)) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (Gm X).property
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  change toSheafify _ _ ≫ sheafifyMap _ ((Functor.const X.Etaleᵒᵖ).map (redZN b c)) ≫ _ = _
  rw [← toSheafify_naturality_assoc, toSheafify_phiGm, psi_redZN s b c hζ hζ' hc]
  erw [reassoc_of% toSheafify_phiGm s (b * c) hζ]

include hc in

theorem phi_redZN : (constantSheaf (Scheme.smallEtaleTopology X) Ab.{u + 1}).map (redZN b c) ≫
    phi s b hζ' = phi s (b * c) hζ ≫ muMap b c := by
  rw [← cancel_mono (kernel.ι (b • 𝟙 (Gm X))), Category.assoc, phi_comp_ι, Category.assoc,
    muMap_ι, ← Category.assoc, phi_comp_ι]
  exact phiGm_redZN s b c hζ hζ' hc

end WeilConjectures.Etale


