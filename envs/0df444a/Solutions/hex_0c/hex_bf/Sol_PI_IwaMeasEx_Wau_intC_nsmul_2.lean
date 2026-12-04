-- Prove2me | solution 2 for PI.IwaMeasEx.Wau.intC_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:00:10.530652+00:00
-- url     : https://prove2.me/submissions/142b6c6b-e8ad-4662-a98a-86a3ffb4fdf1

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Theorems.hex_b5.hex_da.Thm_PI_IwaMeasEx_Wau_ohat_nsmul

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
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
local notation "Af" => FiniteAdeleRing (𝓞 F) F
variable {b}
namespace PI.IwaMeasEx.Wau
theorem _root_.solution {x : E ⊗[F] Af} (hx : IntC b x) (m : ℕ) : IntC b (m • x) := fun k => by
  rw [map_nsmul]; exact ohat_nsmul (hx k) m
end PI.IwaMeasEx.Wau
