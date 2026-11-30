-- Prove2me | solution 1 for Scott1980.Neighborhood.AlgHom.id_hom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:44:53.371539+00:00
-- url     : https://prove2.me/submissions/1baceca6-7539-4784-adf6-446875658d4f

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v w
variable {Obj : Type u} [Category Obj]
variable {T : Endofunctor Obj}
open Scott1980.Neighborhood.AlgHom
namespace Scott1980.Neighborhood.AlgHom
theorem _root_.solution (A : TAlgebra T) : (AlgHom.id A).hom = Category.id A.carrier := rfl
end Scott1980.Neighborhood.AlgHom
