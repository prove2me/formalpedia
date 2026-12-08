-- Prove2me | Definitions.hex_99.hex_ab.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralCase_General
-- name    : ShafarevichVarieties_ProjectiveVarieties_GeneralCase_General
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:36.045737+00:00
-- url     : https://prove2.me/theorems/99ab704e-5a0e-5f5b-8b8d-bf763537842c
-- title:
--   General Shafarevich statement for varieties
-- statement:
--   The statement that there is a computable function such that general varieties with good reduction outside a finite set of places become, over an extension of bounded degree, explicit over a transcendence basis with a nonzero polynomial relation.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:218

import Mathlib
import Definitions.hex_a5.hex_73.Def_ShafarevichVarieties_ProjectiveVarieties_BirationalCase_Birational
import Definitions.hex_48.hex_dc.Def_ShafarevichVarieties_ProjectiveVarieties_FieldCase_GoodOutside
import Definitions.hex_0e.hex_30.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_IsRigid
import Definitions.hex_4d.hex_6e.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Isomorphic
import Definitions.hex_cb.hex_ac.Def_ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_cond_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces.EffectiveCase ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase ProjectiveVarieties.GeneralTypeCase
namespace ProjectiveVarieties.GeneralCase

def General : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = (2 * finrank ℚ K) ^ G (N + d) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), IsGeneral n d I → GoodOutside n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ IsFunctionField (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * cond S) ∧
  (∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * cond S) ∧
    ∀ I, IsGeneral n d I → GoodOutside n S I → ∃ J ∈ T, Birational K I J) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * cond S) ∧
    ∀ I, IsRigid n d I → GoodOutside n S I → ∃ J ∈ T, Isomorphic I J


