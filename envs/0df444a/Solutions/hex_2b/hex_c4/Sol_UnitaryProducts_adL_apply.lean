-- Prove2me | solution 1 for UnitaryProducts.adL_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:13:51.116205+00:00
-- url     : https://prove2.me/submissions/7a9100a9-64dc-41fc-a4eb-06c7527294d8

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (H E : 𝕄) : adL H E = H * E - E * H := rfl
end UnitaryProducts
