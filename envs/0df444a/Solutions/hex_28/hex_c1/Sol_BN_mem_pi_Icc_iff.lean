-- Prove2me | solution 1 for BN.mem_pi_Icc_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:07:54.756264+00:00
-- url     : https://prove2.me/submissions/8b911774-2c8b-4619-b19d-d471cc3a8869

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic

set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {u : V → ℝ} :
    u ∈ univ.pi (fun _ : V => Icc (-1 : ℝ) 1) ↔ ∀ i, u i ∈ Icc (-1 : ℝ) 1 :=
  ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩
end BN
