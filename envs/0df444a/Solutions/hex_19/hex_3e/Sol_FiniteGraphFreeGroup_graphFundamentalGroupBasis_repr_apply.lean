-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphFundamentalGroupBasis_repr_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:02:28.676743+00:00
-- url     : https://prove2.me/submissions/aa5f9453-e7d7-4ff9-9e64-88fe82b121ba

import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V)
    (e : graphGeneratorSet root) :
    (graphFundamentalGroupBasis root).repr ((graphFundamentalGroupBasis root) e) =
      FreeGroup.of e :=
  FreeGroupBasis.repr_apply_coe _ _
end FiniteGraphFreeGroup
