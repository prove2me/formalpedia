-- Prove2me | solution 1 for PeterfalviProblem.layerFieldHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:31:09.913445+00:00
-- url     : https://prove2.me/submissions/6ef76217-0941-485f-9b8a-d646b7e6f131

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (i : ℕ)
    (t : Multiplicative (GaloisField p q)) :
    layerFieldHom data i t =
      ((conjGen data) ^ i)⁻¹ * fieldHom data t * (conjGen data) ^ i := by
  change ((conjGen data) ^ i)⁻¹ * fieldHom data t * (((conjGen data) ^ i)⁻¹)⁻¹ = _
  rw [inv_inv]
end PeterfalviProblem
