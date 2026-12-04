-- Prove2me | solution 1 for GlobalTheory.FitHecke.W_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:32:31.151211+00:00
-- url     : https://prove2.me/submissions/8b26826d-288d-4bfd-995c-3a127ee75242

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_33.hex_f1.Thm_Formalism_L2_NCov_commute_adjoin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
open Formalism.L2.NCov Module Module.End
variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [IsLocalRing O] {S : Set (End K V)}
namespace GlobalTheory.FitHecke
theorem _root_.solution (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) (χ : Algebra.adjoin O S → K) (t : Algebra.adjoin O S)
    {x : V} (hx : x ∈ W (Algebra.adjoin O S) χ) : (t : End K V) x ∈ W (Algebra.adjoin O S) χ := by
  unfold W at hx ⊢
  rw [Submodule.mem_iInf] at hx ⊢
  intro s
  exact mapsTo_maxGenEigenspace_of_comm (commute_adjoin hS s.2 t.2) (χ s) (hx s)
end GlobalTheory.FitHecke
