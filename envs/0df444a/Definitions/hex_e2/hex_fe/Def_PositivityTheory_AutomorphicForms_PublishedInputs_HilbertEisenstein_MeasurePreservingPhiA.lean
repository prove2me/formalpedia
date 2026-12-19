-- Prove2me | Definitions.hex_e2.hex_fe.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_MeasurePreservingPhiA
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_MeasurePreservingPhiA
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T14:06:48.062345+00:00
-- url     : https://prove2.me/theorems/e2fe5228-8807-5781-b5df-35a53561d6a3
-- title:
--   Measure Preserving Phi A
-- statement:
--   Definitions and structural lemmas for Measure Preserving Phi A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/MeasurePreservingPhiA.lean

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
open scoped Matrix ENNReal
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published Filter
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
namespace L6
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def phiA (a : Fˣ) (p : {r : ℝ // 0 < r} × normOneSubgroup F) : IdeleGroup F :=
  diagonal F a * moduleSection (w0 F) p.1 * (p.2 : IdeleGroup F)
end L6
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein


