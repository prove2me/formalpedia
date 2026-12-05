-- Prove2me | Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced
-- name    : WeilConjectures_Etale_CurveCdReduced
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:06:01.740889+00:00
-- url     : https://prove2.me/theorems/ca8fb5d2-b2b9-5d31-b50c-eb8d7d58329b
-- title:
--   The normalization of the smooth locus of a proper scheme over an algebraically closed field
-- statement:
--   Let $K$ be an algebraically closed field and $c:Z\to\operatorname{Spec}K$ a proper morphism (schemes in universe $0$).
--   - The open immersion of the smooth locus $Z^{sm}\hookrightarrow Z$ of $c$ is quasi-compact (instance `quasiCompact_smoothLocus_ι`): $Z$ is noetherian.
--   - `nu c` is the normalization of $Z$ in its smooth locus, i.e. the morphism $\nu:\widetilde Z\to Z$ from the relative normalization of the open immersion $Z^{sm}\hookrightarrow Z$.
--   - In a locally noetherian scheme whose local rings are domains, every connected open subscheme is integral (`isIntegral_of_isConnected`).
-- source:
--   Relative normalization: Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 54.15 (tag 03GR): the normalization of a Nagata scheme in a reduced scheme of finite type over it is finite, p. 140. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_b1.Def_WeilConjectures_Etale_IsoTransport
import Definitions.hex_6e.hex_3a.Def_WeilConjectures_Etale_RfShriekProj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The normalization of the smooth locus of a proper scheme over an algebraically closed field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

section Decomposition

theorem isIntegral_of_isConnected {X : Scheme.{0}} [IsLocallyNoetherian X]
    (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) (W : X.Opens) (hW : _root_.IsConnected (W : Set X)) :
    IsIntegral W.toScheme := by
  haveI : ConnectedSpace W.toScheme := by
    change ConnectedSpace (W : Set X)
    exact isConnected_iff_connectedSpace.mp hW
  refine isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk _
    fun x ↦ ?_
  haveI := h (W.ι x)
  exact MulEquiv.isDomain _ (asIso (W.ι.stalkMap x)).commRingCatIsoToRingEquiv.symm.toMulEquiv

end Decomposition

section Skeleton

variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

/-- For proper `c` over a field, the inclusion of the smooth locus is quasi-compact. Registered as an instance. -/
instance quasiCompact_smoothLocus_ι : QuasiCompact c.smoothLocus.ι := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace c
  haveI : IsNoetherian Z := {}
  haveI : TopologicalSpace.NoetherianSpace c.smoothLocus.toScheme := by
    change TopologicalSpace.NoetherianSpace (c.smoothLocus : Set Z)
    infer_instance
  infer_instance

/-- The normalization of `Z` in the smooth locus of `c`, as a morphism to `Z`. -/
abbrev nu : (c.smoothLocus.ι).normalization ⟶ Z := (c.smoothLocus.ι).fromNormalization

end Skeleton

end WeilConjectures.Etale.CurveCd


