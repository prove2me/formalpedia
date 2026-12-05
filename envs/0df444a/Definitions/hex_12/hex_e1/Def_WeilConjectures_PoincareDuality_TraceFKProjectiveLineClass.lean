-- Prove2me | Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T10:04:33.082403+00:00
-- url     : https://prove2.me/theorems/12e1ff8b-0bf2-5a68-8b73-9d37f349dc1c
-- title:
--   The Picard and Kummer classes of the projective line
-- statement:
--   On $\mathbb P^1_A$ covered by two affine lines: `lineTransitionUnit` the coordinate on the overlap; `projectiveLinePicClass` the class of $\mathcal O(1)$ in $H^1(\mathbb G_m)$; `projectiveLineKummerClass m` its Kummer boundary in $H^2(\mu_m)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f4.hex_28.Def_WeilConjectures_Coherent_P1Charts
import Definitions.hex_dd.hex_12.Def_WeilConjectures_Etale_MayerVietorisEtaleComplement
import Definitions.hex_96.hex_31.Def_WeilConjectures_HigherDirectImage_CurveH2Gen
import Definitions.hex_bf.hex_58.Def_WeilConjectures_HigherDirectImage_CurveMVClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Picard and Kummer classes of the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Coherent
open WeilConjectures.P1Coherent.P1Open
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.Etale.GabberAffine

namespace WeilConjectures.PoincareDuality.TraceFK

variable (A : Type) [CommRing A]

set_option backward.isDefEq.respectTransparency.types false in
/-- The overlap of the two standard charts of `ℙ¹_A`. -/
private def lineOverlapIso : mvInter (opU A) (opV A) ≅ (opW A).toScheme := by
  let h := (etaleInter_isPullback (opensEt (opU A)) (opensEt (opV A))).map
    (Scheme.Etale.forget (P1 A) ⋙ Over.forget (P1 A))
  exact h.isoIsPullback _ _ (isPullback_opens_inf (opU A) (opV A)) ≪≫
    (P1 A).isoOfEq (opW_eq_inf A).symm

/-- The transition unit on the overlap of the standard charts. -/
def lineTransitionUnit : Γ(mvInter (opU A) (opV A), ⊤)ˣ :=
  Units.map ((ψW A ≫ (opW A).topIso.inv ≫ (lineOverlapIso A).hom.appTop).hom.toMonoidHom)
    ⟨uL A, tL A, uL_mul_tL A, tL_mul_uL A⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem lineOverlapIso_snd :
    (lineOverlapIso A).hom ≫ (P1 A).homOfLE (opW_le_opV A) =
      mvInterToV (opU A) (opV A) := by
  let h := (etaleInter_isPullback (opensEt (opU A)) (opensEt (opV A))).map
    (Scheme.Etale.forget (P1 A) ⋙ Over.forget (P1 A))
  let k := isPullback_opens_inf (opU A) (opV A)
  let e := h.isoIsPullback _ _ k
  have hW : ((P1 A).isoOfEq (opW_eq_inf A).symm).hom ≫
      (P1 A).homOfLE (opW_le_opV A) =
        (P1 A).homOfLE (inf_le_right : opU A ⊓ opV A ≤ opV A) := by
    apply (cancel_mono (opV A).ι).1
    rw [Category.assoc, Scheme.homOfLE_ι, Scheme.isoOfEq_hom_ι, Scheme.homOfLE_ι]
  change (e.hom ≫ ((P1 A).isoOfEq (opW_eq_inf A).symm).hom) ≫ _ = _
  rw [Category.assoc, hW]
  exact h.isoIsPullback_hom_snd _ _ k

set_option backward.isDefEq.respectTransparency.types false in
private theorem topIso_inv_homOfLE {X : Scheme.{0}} {V W : X.Opens} (h : W ≤ V) :
    V.topIso.inv ≫ (X.homOfLE h).appTop = X.presheaf.map (homOfLE h).op ≫ W.topIso.inv := by
  exact (X.restrictFunctorΓ.inv.naturality (homOfLE h).op).symm

/-- The class of `𝒪(1)` in `H¹(ℙ¹_A, 𝔾_m)`. -/
def projectiveLinePicClass :
    Ext (freeSheaf (smallEtaleSiteTopology (P1 A)) (topEtale (P1 A))) (Gm (P1 A)) 1 :=
  mvGmExt (opU A) (opV A) (opU_sup_opV A) (lineTransitionUnit A)

/-- The Kummer boundary of the class of `𝒪(1)` in `H²(ℙ¹_A, μ_m)`. -/
def projectiveLineKummerClass (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) :
    Ext (freeSheaf (smallEtaleSiteTopology (P1 A)) (topEtale (P1 A)))
      (constZN (P1 A) m) 2 :=
  zClass (P1.π A) m hζ hu hm (projectiveLinePicClass A)

end WeilConjectures.PoincareDuality.TraceFK


