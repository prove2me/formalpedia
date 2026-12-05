-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.kummer_pullback_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:21.626001+00:00
-- url     : https://prove2.me/submissions/f8e53508-d5ec-48dd-a04e-4244c024432b

import Mathlib
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.kummer_pullback_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

variable {K K' : Type} [Field K] [Field K'] (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  (ρ : K →+* K') (hgc : g ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ))

variable (N : ℕ) [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hζ' : IsPrimitiveRoot (ρ ζ) N)

include hgc in

theorem H_map_phi_pullbackH (i : ℕ) (x : (constZN Y N).H i) :
    Sheaf.H.map (phi c' N hζ') i (pullbackH g (ZN N) i x) =
      pullbackCoeff g (betaMu g N) i (Sheaf.H.map (phi c N hζ) i x) := by
  rw [pullbackH_eq_coeff]
  exact (pullbackCoeff_naturality g (phi c N hζ) (phi c' N hζ') (betaConst g (ZN N)) (betaMu g N)
    (phi_betaMu g c c' ρ hgc N hζ hζ') i x).symm

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private theorem kummer_pullback_on_phi {k : Type} [Field k] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (c : Y ⟶ Spec (.of k)) (n : ℕ) [NeZero n]
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (q : ℕ) (z : (constZN Y n).H q) :
    pullbackCoeff f (betaMu f n) q (Sheaf.H.map (phi c n hζ) q z) =
      Sheaf.H.map (phi (f ≫ c) n hζ) q (pullbackH f (ZN n) q z) := by
  have he : f ≫ c = (f ≫ c) ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    rw [show CommRingCat.ofHom (RingHom.id k) = 𝟙 (CommRingCat.of k) from rfl,
      Spec.map_id, Category.comp_id]
  exact (H_map_phi_pullbackH f c (f ≫ c) (RingHom.id k) he n hζ hζ q z).symm

/-- Pullback on $\mu_n$-cohomology is compatible with composition -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {W X Y : Scheme.{0}} (f : X ⟶ Y) (g : W ⟶ X) (c : Y ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (q : ℕ) (z : (mu Y n).H q) :
    pullbackCoeff (g ≫ f) (betaMu (g ≫ f) n) q z =
      pullbackCoeff g (betaMu g n) q (pullbackCoeff f (betaMu f n) q z) := by
  have : NeZero (n : k) := ⟨hn⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  let p := phi c n hζ
  have hp : IsIso p := inferInstance
  have surj : Function.Surjective (Sheaf.H.map p q) :=
    (ConcreteCategory.bijective_of_isIso ((Sheaf.functorH (smallEtaleSiteTopology Y) q).map p)).2
  obtain ⟨z',rfl⟩ := surj z
  change pullbackCoeff (g ≫ f) (betaMu (g ≫ f) n) q (Sheaf.H.map (phi c n hζ) q z') = _
  rw [kummer_pullback_on_phi (g ≫ f) c n hζ, kummer_pullback_on_phi f c n hζ,
    kummer_pullback_on_phi g (f ≫ c) n hζ, pullbackH_comp, Category.assoc]

end WeilConjectures.CurveTrace.Nonreduced
end

end
