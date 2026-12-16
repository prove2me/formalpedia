-- Prove2me | Definitions.hex_33.hex_26.Def_Sublemma_Defs_mo_103107
-- name    : Sublemma_Defs_mo_103107
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:20:08.986103+00:00
-- url     : https://prove2.me/theorems/332654eb-4933-5902-a560-b2a071ac58c4
-- title:
--   Definitions for A right integral under the adjoint action of a group algebra
-- statement:
--   Supporting definitions for A right integral under the adjoint action of a group algebra.
-- source:
--   https://mathoverflow.net/questions/103107

import Mathlib.Algebra.MonoidAlgebra.Support

set_option autoImplicit false

namespace Sublemma.Defs.mo_103107
namespace Problem

noncomputable def ad {k G : Type} [Field k] [Group G] [Fintype G] (h x : MonoidAlgebra k G) :
    MonoidAlgebra k G :=
  ∑ g, h.coeff g • (MonoidAlgebra.single g 1 * x * MonoidAlgebra.single g⁻¹ 1)

noncomputable def eps {k G : Type} [Field k] [Group G] [Fintype G] (h : MonoidAlgebra k G) : k :=
  ∑ g, h.coeff g

noncomputable def Tlin {k G : Type} [Field k] [Group G] [Fintype G] (T : G → k)
    (y : MonoidAlgebra k G) : k :=
  ∑ g, y.coeff g * T g

def IsRightIntegral {k G : Type} [Field k] [Group G] (T : G → k) : Prop :=
  ∀ f : G → k, ∀ g : G, T g * f g = f 1 * T g

end Problem

open Problem
end Sublemma.Defs.mo_103107


