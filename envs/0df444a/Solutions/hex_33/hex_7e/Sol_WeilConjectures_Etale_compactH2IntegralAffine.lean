-- Prove2me | solution 1 for WeilConjectures.Etale.compactH2IntegralAffine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:50.936716+00:00
-- url     : https://prove2.me/submissions/ff9f1425-757c-46d1-baf0-fd5a3a1d32da

import Mathlib
import Definitions.hex_39.hex_3c.Def_WeilConjectures_PoincareDuality_FundCurve
import Definitions.hex_00.hex_0c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy5
import Definitions.hex_44.hex_5e.Def_WeilConjectures_PoincareDuality_TraceFKConnectedCurveDegreeHeavy
import Theorems.hex_71.hex_d9.Thm_WeilConjectures_Etale_exists_compactification_of_integral_affine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.compactH2IntegralAffine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- $H^2_c$ of an integral affine curve étale over a smooth curve -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g]
    (i : Zc ⟶ Xb) [IsClosedImmersion i] [SmoothOfRelativeDimension 1 (jCompl i ≫ g)]
    {V : Scheme.{0}} [IsIntegral V] [IsAffine V] (j : V ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j] (ν : ℕ) :
    Nonempty (SmallEtaleCohomology Xb ((shriek (jCompl i)).obj
      ((shriek j).obj (const V (Lam.{0} ℓ ν)))) 2 ≃+ ZMod (ℓ ^ (ν + 1))) := by
  obtain ⟨C, d, hC, hd, hs, D, iD, hiD, hDf, e, he, f, hf, hcomp⟩ :=
    exists_compactification_of_integral_affine g i j
  have hfa : j ≫ jCompl i = (e ≫ jCompl iD) ≫ f := by
    rw [Category.assoc, hcomp]
  have : AlgebraicGeometry.Etale ((e ≫ jCompl iD) ≫ f) := by rw [← hfa]; infer_instance
  let Ψ : shriek j ⋙ shriek (jCompl i) ≅ shriek e ⋙ shriek (jCompl iD) ⋙ smallEtalePushforward f :=
    (shriekCompIso j (jCompl i)).symm ≪≫ FinPush.shriekIsoOfEq' hfa ≪≫
      TraceFlat.shriekCompFiniteIso (e ≫ jCompl iD) f ≪≫
      Functor.isoWhiskerRight (shriekCompIso e (jCompl iD)) _
  let F := const V (Lam.{0} ℓ ν)
  let G := (shriek (jCompl iD)).obj ((shriek e).obj F)
  let η : (shriek e).obj F ≅ constZN (openCompl iD).toScheme (ℓ ^ (ν + 1)) :=
    (shriekGenIso ℓ e ν).symm ≪≫ shriekGenConstIso ℓ e ν
  let n := ℓ ^ (ν + 1)
  have hn : (n : K) ≠ 0 := natCast_pow_ne_zero ℓ hℓ _
  have : NeZero (n : K) := ⟨hn⟩
  have : NeZero n := NeZero.of_neZero_natCast K
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  exact ⟨(hIso (Ψ.app F) 2).trans ((HFiniteEquiv f G 2).trans
    ((hIso ((shriek (jCompl iD)).mapIso η) 2).trans
      (connectedCurve_degree d iD n hn hζ)))⟩

end WeilConjectures.Etale
end

end
