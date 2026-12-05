-- Prove2me | Definitions.hex_9e.hex_f1.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeom
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcGeom
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:49:21.076102+00:00
-- url     : https://prove2.me/theorems/9ef16ce3-eaad-5486-b007-b0e65d247980
-- title:
--   The graph correspondence between the hyperplane complement and the product chart
-- statement:
--   For a field $\Omega$ and $n$: `TT` $=\mathbb P^{n+1}_\Omega\times_\Omega(\mathbb P^n_\Omega\times\mathbb P^1_\Omega)$, `γG` the graph of `αS` on the chart `DL`, `X'G` its scheme-theoretic image, and `pG`, `qG` its projections to $\mathbb P^{n+1}_\Omega$ and $\mathbb P^n_\Omega\times\mathbb P^1_\Omega$. Instances: `TT` is quasi-separated, `γG` quasi-compact, the projections of `TT` separated, and the relevant image maps closed immersions; `hγ₁`, `hγ₂` record the two compositions of `γG`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ad.hex_4a.Def_WeilConjectures_TraceFormula_CorollaryPNHcChart
import Definitions.hex_28.hex_51.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyper
import Definitions.hex_1d.hex_3c.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduce
import Definitions.hex_0e.hex_52.Def_WeilConjectures_TraceFormula_FinitenessRadPushMain
import Definitions.hex_81.hex_36.Def_WeilConjectures_TraceFormula_OpenPreimageCorestriction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The graph correspondence between the hyperplane complement and the product chart -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.ModEll.PNCd WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (Ω : Type) [Field Ω] (n : ℕ)

/-- The product `ℙ^{n+1} × (ℙ^n × ℙ¹)` over `Ω`. -/
abbrev TT : Scheme.{0} := pullback (ProjSpace.π Ω (n + 1)) (πS Ω n)

/-- `TT` is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedSpaceCarrierCarrierCommRingCatTT : QuasiSeparatedSpace (TT Ω n) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.fst (ProjSpace.π Ω (n + 1)) (πS Ω n) ≫
    ProjSpace.π Ω (n + 1))

/-- The graph of the chart map `αS`, a map from `DL` to `TT`. -/
def γG : (DL Ω n).toScheme ⟶ TT Ω n :=
  pullback.lift (DL Ω n).ι (αS Ω n) (by
    rw [πS, ← Category.assoc, αS_p₁, α₁, toPN_π])

@[reassoc (attr := simp)] lemma γG_fst : γG Ω n ≫ pullback.fst _ _ = (DL Ω n).ι :=
  pullback.lift_fst _ _ _
@[reassoc (attr := simp)] lemma γG_snd : γG Ω n ≫ pullback.snd _ _ = αS Ω n :=
  pullback.lift_snd _ _ _

/-- `γG` is quasi-compact. Registered as an instance. -/
instance instQuasiCompactgammaG : QuasiCompact (γG Ω n) := by
  have : IsAffine (DL Ω n).toScheme :=
    Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one Ω (n + 1) _) one_pos
  infer_instance

/-- The scheme-theoretic image of `γG`. -/
abbrev X'G : Scheme.{0} := (γG Ω n).image
/-- Projection of `X'G` to `ℙ^{n+1}`. -/
abbrev pG : X'G Ω n ⟶ PS Ω (n + 1) := (γG Ω n).imageι ≫ pullback.fst _ _
/-- Projection of `X'G` to `ℙ^n × ℙ¹`. -/
abbrev qG : X'G Ω n ⟶ SP Ω n := (γG Ω n).imageι ≫ pullback.snd _ _

lemma hγ₁ : γG Ω n ≫ pullback.fst _ _ = 𝟙 _ ≫ (DL Ω n).ι := by simp
lemma hγ₂ : γG Ω n ≫ pullback.snd _ _ = (chartIso Ω n).hom ≫ (VL Ω n).ι := by
  rw [γG_snd, chartIso_hom_ι]

/-- The first projection of `TT` is separated. Registered as an instance. -/
instance instIsSeparatedFstSchemepiHAddNatOfNatpiS : IsSeparated (pullback.fst (ProjSpace.π Ω (n + 1)) (πS Ω n)) := by
  infer_instance
/-- The second projection of `TT` is separated. Registered as an instance. -/
instance instIsSeparatedSndSchemepiHAddNatOfNatpiS : IsSeparated (pullback.snd (ProjSpace.π Ω (n + 1)) (πS Ω n)) := by
  infer_instance

/-- The graph map over the first factor is a closed immersion. Registered as an instance. -/
instance isClosedImmersion_γO₁ :
    IsClosedImmersion (γO (γG Ω n) (pullback.fst _ _) (DL Ω n) (𝟙 _) (hγ₁ Ω n)) := by
  let g := pullback.fst (ProjSpace.π Ω (n + 1)) (πS Ω n) ∣_ DL Ω n
  have h : γO (γG Ω n) (pullback.fst _ _) (DL Ω n) (𝟙 _) (hγ₁ Ω n) ≫ g = 𝟙 _ := by
    rw [← cancel_mono (DL Ω n).ι, Category.assoc, morphismRestrict_ι, γO_ι_assoc, γG_fst,
      Category.id_comp]
  have : IsClosedImmersion (γO (γG Ω n) (pullback.fst _ _) (DL Ω n) (𝟙 _) (hγ₁ Ω n) ≫ g) := by
    rw [h]; infer_instance
  exact IsClosedImmersion.of_comp _ g

/-- The graph map over the second factor is a closed immersion. Registered as an instance. -/
instance isClosedImmersion_γO₂ :
    IsClosedImmersion (γO (γG Ω n) (pullback.snd _ _) (VL Ω n) (chartIso Ω n).hom (hγ₂ Ω n)) := by
  let g := (pullback.snd (ProjSpace.π Ω (n + 1)) (πS Ω n) ∣_ VL Ω n) ≫ (chartIso Ω n).inv
  have h : γO (γG Ω n) (pullback.snd _ _) (VL Ω n) (chartIso Ω n).hom (hγ₂ Ω n) ≫ g = 𝟙 _ := by
    have h' : γO (γG Ω n) (pullback.snd _ _) (VL Ω n) (chartIso Ω n).hom (hγ₂ Ω n) ≫
        (pullback.snd (ProjSpace.π Ω (n + 1)) (πS Ω n) ∣_ VL Ω n) = (chartIso Ω n).hom := by
      rw [← cancel_mono (VL Ω n).ι, Category.assoc, morphismRestrict_ι, γO_ι_assoc, hγ₂]
    rw [← Category.assoc, h', Iso.hom_inv_id]
  have : IsClosedImmersion (γO (γG Ω n) (pullback.snd _ _) (VL Ω n) (chartIso Ω n).hom
      (hγ₂ Ω n) ≫ g) := by
    rw [h]; infer_instance
  exact IsClosedImmersion.of_comp _ g

variable (ℓ : ℕ)

end WeilConjectures.TraceFormula.ModEll.PNHc


