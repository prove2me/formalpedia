-- Prove2me | Definitions.hex_f7.hex_f6.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
-- name    : Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_QPowInj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T20:27:30.826487+00:00
-- url     : https://prove2.me/theorems/f7f66114-4c5a-5a38-ad89-13e3a55f43c0
-- title:
--   QPow Inj
-- statement:
--   Definitions and structural lemmas for QPow Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/QPowInj.lean

import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
section
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {S : HidaSetting O A} {ι : Type}
  {pr : Equiv.Perm ι} {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
  {W : NData S ι pr D} {As : Type} [CommRing As] {jS : As →+* (ι → A)} {r : ℕ}
def SpPhi (W : NData S ι pr D) (jS : As →+* (ι → A)) (b : Fin r → ι → D) (z : ι → D) : Prop :=
  ∃ c : Fin r → As, z = lc jS (fun l => Phi W (b l)) c
end
end Formalism.RepresentationBoundsCohomology.JW


