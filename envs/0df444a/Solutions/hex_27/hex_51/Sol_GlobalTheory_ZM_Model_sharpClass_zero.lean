-- Prove2me | solution 1 for GlobalTheory.ZM.Model.sharpClass_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:57:47.816799+00:00
-- url     : https://prove2.me/submissions/86ae1665-cc84-4dfa-ac2b-1ed07a0010a2

import Mathlib
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_71.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotGoodClassZeroSucc
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsIsE8IsSharpBasis
import Theorems.hex_e8.hex_40.Thm_GlobalTheory_ZM_Model_isSharp_zero
import Theorems.hex_87.hex_b2.Thm_GlobalTheory_ZM_Model_zeroSieg_principal
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi Out.Inh
open scoped CategoryTheory.Obj
variable {o : Type} [CommRing o] {S : Scheme.{0}} {k : ℕ} {J : Type}
namespace GlobalTheory.ZM.Model
theorem _root_.solution (W : Matrix (Fin 8) (Fin 8) ℤ) (a : J → Matrix (Fin 8) (Fin 8) ℤ) (bas) (b : TBase o k) (em : o →+* ℂ) :
    SharpClass (h := 0) W a bas em (zeroObj J b (spMap em)) :=
  ⟨_, zeroSieg_principal _ _, isSharp_zero W a bas b _⟩
end GlobalTheory.ZM.Model
