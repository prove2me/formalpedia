-- Prove2me | Definitions.hex_3a.hex_a1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:35:17.252311+00:00
-- url     : https://prove2.me/theorems/3aa1539e-0db9-5bb5-a490-ac0c06782d94
-- title:
--   Test Side Pos
-- statement:
--   Definitions and structural lemmas for Test Side Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSidePos.lean

import Definitions.hex_bf.hex_c3.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
section
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
end
section
variable {Qq Kf : Type} [Field Qq] [Field Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) {k : ℕ}
end
end Formalism.L2.G.Model


