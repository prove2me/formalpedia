-- Prove2me | solution 1 for WeilConjectures.CurveTrace.closedPushforwardFibre_zero_outside
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:59:22.008122+00:00
-- url     : https://prove2.me/submissions/65d63792-62ff-4f59-9bea-8f53481be7e2

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.closedPushforwardFibre_zero_outside`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ X)

variable [IsSepClosed Ω] (F : SmallEtaleAbelianSheaf Z)

/-- The stalk of a closed pushforward vanishes at geometric points outside the closed subscheme -/
theorem _root_.solution (hs : s default ∉ Set.range i) :
    IsZero ((sf (Scheme.pointSmallEtale s)).obj ((smallEtalePushforward i).obj F)) := by
  let U := openCompl i
  have hr : Set.range s ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change s x ∉ Set.range i
    simpa only [Subsingleton.elim x default] using hs
  let t := IsOpenImmersion.lift U.ι s hr
  have ht : t ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  have hz := (sf (Scheme.pointSmallEtale t)).map_isZero
    (isZero_restr_pushforward (jCompl i) i F)
  have e := (sheafFiberPullbackIso U.ι t).app ((smallEtalePushforward i).obj F)
  rw [ht] at e
  exact IsZero.of_iso hz (e ≪≫ (sf (Scheme.pointSmallEtale t)).mapIso
    (((restrIsoPullback U.ι).app ((smallEtalePushforward i).obj F)).symm))

end WeilConjectures.CurveTrace
end

end
