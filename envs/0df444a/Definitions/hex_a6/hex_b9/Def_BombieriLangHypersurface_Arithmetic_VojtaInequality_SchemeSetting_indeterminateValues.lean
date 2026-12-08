-- Prove2me | Definitions.hex_a6.hex_b9.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_indeterminateValues
-- name    : BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_indeterminateValues
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:27.08026+00:00
-- url     : https://prove2.me/theorems/a6b97398-a28d-5c77-96ba-89992cf80495
-- title:
--   Indeterminate values on a projective variety
-- statement:
--   Given a projective variety $V$ over $k$, a value $\theta$ and a chart index $b$, assigns to each coordinate the ratio $x_i/x_b$ in the function field, and sends the extra index to the constant $\theta$.
-- source:
--   alpo.ge/statements_only, BombieriLangHypersurface.lean:96

import Mathlib
import Definitions.hex_9c.hex_40.Def_BombieriLangHypersurface_Arithmetic_VojtaInequality_SchemeSetting_ProjVariety_functionField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHypersurface
noncomputable section
namespace Arithmetic.VojtaInequality.SchemeSetting
open NumberField Module MvPolynomial

def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩


