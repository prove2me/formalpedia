-- Prove2me | solution 1 for SurjunctivityAnswer.cellular_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:29:12.636501+00:00
-- url     : https://prove2.me/submissions/8207cba8-cdf0-4f30-b160-dd7d417e7ec4

import Definitions.hex_b9.hex_41.Def_GottschalkSurjunctivity_Defs
import Definitions.hex_e3.hex_e9.Def_OddKaplansky
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Constructions

namespace SurjunctivityAnswer

theorem _root_.solution (K G : Type) [Field K] [Group G] [TopologicalSpace K]
    [DiscreteTopology K] (d : MonoidAlgebra K G) :
    Continuous (OAI.OddKaplansky.cellular d) := by
  classical
  apply continuous_pi
  intro g
  let S := d.coeff.support
  let μ : (S → K) → K := fun y => ∑ s ∈ S.attach, d.coeff s * y s
  have hμ : Continuous μ := continuous_of_discreteTopology
  have hcoords : Continuous (fun x : G → K => fun s : S => x (g * (s : G))) :=
    continuous_pi fun s => continuous_apply (g * (s : G))
  have h := hμ.comp hcoords
  convert h using 1
  funext x
  unfold OAI.OddKaplansky.cellular Finsupp.sum
  exact (Finset.sum_attach _ _).symm


end SurjunctivityAnswer
