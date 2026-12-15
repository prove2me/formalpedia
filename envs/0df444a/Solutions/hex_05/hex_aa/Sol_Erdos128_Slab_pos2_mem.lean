-- Prove2me | solution 1 for Erdos128.Slab.pos2_mem
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:48:29.292795+00:00
-- url     : https://prove2.me/submissions/a067fed9-6d23-453c-be00-fd642f2806e5

import Mathlib
import Definitions.hex_58.hex_3d.Def_E128_StrongSlab

section
namespace Erdos128.Slab

open Finset

noncomputable section

instance (S : Finset (Fin 5)) : Decidable (Indep S) := by unfold Indep; infer_instance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
theorem solution : ∀ S : Finset (Fin 5), Indep S → ∀ i s, pos2 S i s ∈ cand S := by decide
