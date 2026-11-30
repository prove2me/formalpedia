-- Prove2me | Definitions.hex_a2.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalCongruenceBound
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LocalCongruenceBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:40:50.725672+00:00
-- url     : https://prove2.me/theorems/a28328d3-c54e-543a-be3e-03cbdaaaae06
-- title:
--   Local Congruence Bound
-- statement:
--   Definitions and structural lemmas for Local Congruence Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCongruenceBound.lean

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Module
variable {D : D7}
def LocalCongruenceBound (CT eta : ℕ) (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
    (π : D.nd.X i) (c : ℚ) : Prop :=
  ∃ N r' : ℕ, 2 ≤ N ∧ N ≤ D.R.nV + 1 ∧ 1 ≤ r' ∧ 4 * r' ≤ N ^ 2 ∧
    (c : ℝ) ≤ ((D.R.f * (2 * ((2 * D.R.r + D.R.t * 2) *
        (CT * (N * r' + (eta + D.R.t + 1) * (N + r'))))) : ℕ) : ℝ) +
      (Br.sPi D.loc D.nbr i ρ π : ℝ) +
      (∑ e ∈ Finset.Ioo 0 D.R.t, (D.what₂.shaLen (D.nd.l i) e : ℝ)) +
      (padicValNat (D.nd.l i) (hE D.host) : ℝ) + 4 * D.R.nV * (D.nd.vdel i : ℝ) +
      D.R.t * (∑ q ∈ D.nd.Q i, (vZeta i q : ℝ))
end Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
end


