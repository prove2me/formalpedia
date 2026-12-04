-- Prove2me | solution 2 for PI.IwaMeasEx.Wau.intC_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:24:01.354143+00:00
-- url     : https://prove2.me/submissions/09318b4d-cc85-4b1f-ab0a-4f9f999a255b

import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
import Theorems.hex_14.hex_66.Thm_PI_IwaMeasEx_Wau_ohat_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Formalism.MainNotions.S
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "Af" => FiniteAdeleRing (𝓞 F) F
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace PI.IwaMeasEx.Wau
theorem _root_.solution {b : Module.Basis ι F E} : IntC b (0 : E ⊗[F] Af) := fun k => by
  rw [map_zero]; exact ohat_zero
end PI.IwaMeasEx.Wau
