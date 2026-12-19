-- Prove2me | Definitions.hex_d7.hex_fd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SLevel
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SLevel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T13:26:56.567006+00:00
-- url     : https://prove2.me/theorems/d7fd5cae-563e-5eb4-840c-f81ea3a8b758
-- title:
--   SLevel
-- statement:
--   Definitions and structural lemmas for SLevel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/SLevel.lean

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
namespace UpperTheory.HilbertEisensteinWeightOne.LevelEisenstein
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]
def cond (c : HeightOneSpectrum (𝓞 F) → ℕ) (x : Fin 2 → Ad F) : Prop :=
  ∀ v, Valued.v (pLoc F v (pFin F (x 0))) ≤ WithZero.exp (-(c v : ℤ)) ∧
    Valued.v (pLoc F v (pFin F (x 1)) - 1) ≤ WithZero.exp (-(c v : ℤ))
end UpperTheory.HilbertEisensteinWeightOne.LevelEisenstein
namespace UpperTheory.HilbertEisensteinWeightOne
end UpperTheory.HilbertEisensteinWeightOne


