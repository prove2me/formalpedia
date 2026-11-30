-- Prove2me | solution 1 for RMT.MatrixBilinearNet.domainNet_nonempty_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:31:03.198954+00:00
-- url     : https://prove2.me/submissions/771f9ed1-79ca-4491-9094-aa9a1905d954

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_67.hex_e4.Thm_RMT_euclideanUnitSphere_nonempty_of_pos
import Theorems.hex_3a.hex_a3.Thm_RMT_MatrixBilinearNet_exists_domain_near

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
namespace MatrixBilinearNet
theorem _root_.solution {m n : ℕ} {ε : ℝ}
    (N : MatrixBilinearNet m n ε) (hn : 0 < n) :
    N.domainNet.Nonempty := by
  obtain ⟨x, hx⟩ := euclideanUnitSphere_nonempty_of_pos (n := n) hn
  obtain ⟨x₀, hx₀, _⟩ := N.exists_domain_near hx
  exact ⟨x₀, hx₀⟩
end MatrixBilinearNet
end RMT
