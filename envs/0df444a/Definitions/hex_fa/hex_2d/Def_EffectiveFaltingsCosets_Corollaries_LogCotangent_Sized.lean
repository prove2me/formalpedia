-- Prove2me | Definitions.hex_fa.hex_2d.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_Sized
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_Sized
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:25.6199+00:00
-- url     : https://prove2.me/theorems/fa2d50e4-9732-5689-9912-88a30045de31
-- title:
--   Polynomial of bounded size
-- statement:
--   A predicate saying a polynomial over $k$ is the specialisation at $\theta$ of an integer polynomial of size at most $g$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:181

import Mathlib
import Definitions.hex_25.hex_b7.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Bounded
import Definitions.hex_9f.hex_e9.Def_EffectiveFaltingsCosets_Corollaries_GeneratedCotangent_specialise

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Sized (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧ GeneratedCotangent.specialise θ q = p


