-- Prove2me | solution 1 for UpperTheory.V.Sd.Wc.LDat.cmp_resplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T14:43:00.746731+00:00
-- url     : https://prove2.me/submissions/ef886058-2ab9-4486-8246-9e69eaf458bc

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_7c.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CmpResplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1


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
open GlobalTheory.CuspRep UpperTheory.V.Af
open scoped Matrix NNReal
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.Wc
variable (F : Type) [Field F] [NumberField F]
variable {F}
open UpperTheory.V.Sd.Wc.LDat
variable {l : ℕ} [Fact l.Prime] {ι : Qbar l ≃+* ℂ} (D : LDat F ι)
namespace UpperTheory.V.Sd.Wc.LDat
theorem _root_.solution (Q : DefQuat F) : D.Cmp (D.resplit Q) := fun _ _ => rfl
end UpperTheory.V.Sd.Wc.LDat
