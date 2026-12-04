-- Prove2me | Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:12:09.601426+00:00
-- url     : https://prove2.me/theorems/be41db3c-58cd-5975-97ea-383b37acc49d
-- title:
--   Rep Newform
-- statement:
--   Definitions and structural lemmas for Rep Newform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PublishedTheorems/RepNewform.lean

import Mathlib
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Polynomial UpperTheory.V.Af
namespace UpperTheory.V.Published
def RepNewform : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (j : ℤ) (π : TR.CuspSub ℚ 2), (∀ v, π.HasInfChar v {1 / 2 + (j : ℂ), 3 / 2 - (k : ℂ) + (j : ℂ)}) →
    ∃ f : Newform k, ∀ w : HeightOneSpectrum (𝓞 ℚ), ¬ normV w ∣ f.M → ∃ B, π.HasSat w B ∧
      ((algSat 2 (normV w) B).map fun b => X - C ((normV w : ℂ) ^ j * b)).prod = f.heckePoly (normV w)
end UpperTheory.V.Published


