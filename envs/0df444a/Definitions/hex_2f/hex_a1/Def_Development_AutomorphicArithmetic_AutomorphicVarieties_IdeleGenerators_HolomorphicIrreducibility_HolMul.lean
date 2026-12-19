-- Prove2me | Definitions.hex_2f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolMul
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolMul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T16:09:10.353682+00:00
-- url     : https://prove2.me/theorems/2fa14194-7c15-51d2-b29e-21c313ca3db3
-- title:
--   Hol Mul
-- statement:
--   Definitions and structural lemmas for Hol Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/HolomorphicIrreducibility/HolMul.lean

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_dc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolLin
import Definitions.hex_fb.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_Mulsm
import Definitions.hex_33.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_Zfinof
import Definitions.hex_e7.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_Trzero
import Definitions.hex_1a.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_Mulaut
import Definitions.hex_6e.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_Fixunit
import Definitions.hex_7a.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_FinSupp
import Definitions.hex_ab.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_Boxfin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base
namespace UpperTheory.V.Sd
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]
open Classical in
def P2M_HolMul_cf (a : Ideal (𝓞 F) → ℂ) (y : Af F) (ξ : F) : ℂ :=
  if ∀ v, 0 < reAt v ξ then coefAt a (algebraMap F (Af F) ξ * y) else 0
def cv (a b : Ideal (𝓞 F) → ℂ) (y : Af F) (ξ : F) : ℂ := ∑' η, P2M_HolMul_cf a y η * P2M_HolMul_cf b y (ξ - η)
end UpperTheory.V.Sd


