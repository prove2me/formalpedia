-- Prove2me | Definitions.hex_33.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetRepresentativesCongrAtTwistPrime
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetRepresentativesCongrAtTwistPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:35:40.79409+00:00
-- url     : https://prove2.me/theorems/338bb78a-a6e2-5b44-b00f-9642a5bbfb12
-- title:
--   Coupling Coset Representatives Congr At Twist Prime
-- statement:
--   Definitions and structural lemmas for Coupling Coset Representatives Congr At Twist Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CouplingCosetRepresentativesCongrAtTwistPrime.lean

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_2d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorPrescribedCosetsBadPrimesFramesStatement
import Definitions.hex_a6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartBaseCosetBoundedTypePrimesAndTwistStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LocQCoset
open GlobalTheory.TopInv
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ}
end GlobalTheory.LocQCoset
namespace GlobalTheory.LocQCoset
open GlobalTheory.TopInv
end GlobalTheory.LocQCoset
end


