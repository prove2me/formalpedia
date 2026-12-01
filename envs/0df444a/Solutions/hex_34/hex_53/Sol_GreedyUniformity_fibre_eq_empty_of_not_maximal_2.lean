-- Prove2me | solution 2 for GreedyUniformity.fibre_eq_empty_of_not_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:50:36.493242+00:00
-- url     : https://prove2.me/submissions/7ffbd7c7-a808-4c62-9481-7e71e0c2d75e

module
public import Definitions.hex_68.hex_b0.Def_GreedyUniformity_Model
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Theorems.hex_2c.hex_2f.Thm_GreedyUniformity_greedyOutput_maximal
public import Theorems.hex_da.hex_91.Thm_GreedyUniformity_fibre_mem_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) {I : Finset V}
    (hI : ¬ IsMaximalIndependent G I) : fibre G I = ∅ := by
  classical
  ext l
  constructor
  · intro hl
    have horder : IsVertexOrder l := (fibre_mem_iff G I l).1 hl |>.1
    have hout : greedyOutput G l = I := (fibre_mem_iff G I l).1 hl |>.2
    exact False.elim (hI (hout ▸ greedyOutput_maximal G horder))
  · intro hl
    exact (by simpa using hl : False).elim
end GreedyUniformity
