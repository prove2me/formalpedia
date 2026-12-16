-- Prove2me | Definitions.hex_af.hex_8e.Def_Sublemma_Defs_mo_191593
-- name    : Sublemma_Defs_mo_191593
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:40.836631+00:00
-- url     : https://prove2.me/theorems/af8e8511-c5d0-5481-b24a-da921d443730
-- title:
--   Definitions for Orthogonal Latin squares of order ten
-- statement:
--   Supporting definitions for Orthogonal Latin squares of order ten.
-- source:
--   https://mathoverflow.net/questions/191593

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

namespace Sublemma.Defs.mo_191593
namespace Problem

def IsLatin {n : ℕ} (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective fun i => L i j)

def Orthogonal {n : ℕ} (L M : Fin n → Fin n → Fin n) : Prop :=
  Function.Injective fun p : Fin n × Fin n => (L p.1 p.2, M p.1 p.2)

end Problem

open Problem
end Sublemma.Defs.mo_191593


