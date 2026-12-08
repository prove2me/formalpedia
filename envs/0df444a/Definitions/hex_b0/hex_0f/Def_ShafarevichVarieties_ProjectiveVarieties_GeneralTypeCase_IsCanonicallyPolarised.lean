-- Prove2me | Definitions.hex_b0.hex_0f.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_IsCanonicallyPolarised
-- name    : ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_IsCanonicallyPolarised
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:25.438981+00:00
-- url     : https://prove2.me/theorems/b00f24d9-d663-52d8-a48e-e8eaf4c63bfd
-- title:
--   Canonically polarised variety
-- statement:
--   A predicate on an ideal that it is smooth, saturated and generated in degree $d$, and its function fields have generating tuples giving the same model.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:197

import Mathlib
import Definitions.hex_d2.hex_03.Def_ShafarevichVarieties_ProjectiveVarieties_BirationalCase_IsFunctionField
import Definitions.hex_28.hex_68.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_Generate
import Definitions.hex_da.hex_14.Def_ShafarevichVarieties_ProjectiveVarieties_GeneralTypeCase_SameModel
import Definitions.hex_52.hex_f6.Def_ShafarevichVarieties_ProjectiveVarieties_SmoothCase_IsSmooth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module ProjectiveVarieties.BirationalCase
namespace ProjectiveVarieties.GeneralTypeCase
variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]
variable {K}

def IsCanonicallyPolarised (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  SmoothCase.IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x →
      ∃ (r : ℕ) (ψ : Fin r → R), Generate K n x ψ ∧ SameModel K x ψ


