-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.intC_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:48:37.758798+00:00
-- url     : https://prove2.me/submissions/67281229-5d13-41a8-b171-c8408e9a34b4

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Theorems.hex_54.hex_51.Thm_PI_IwaMeasEx_Wau_coord_incl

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
theorem _root_.solution {e : E} (he : ∀ k, IntF (b.repr e k)) :
    IntC b (Algebra.TensorProduct.includeLeftRingHom (R := F) (B := Af) e) := fun k => by
  rw [coord_incl]; exact he k
end PI.IwaMeasEx.Wau
