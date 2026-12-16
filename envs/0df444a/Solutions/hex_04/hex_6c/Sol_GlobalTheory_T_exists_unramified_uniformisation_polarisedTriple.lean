-- Prove2me | solution 1 for GlobalTheory.T.exists_unramified_uniformisation_polarisedTriple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:45:18.723486+00:00
-- url     : https://prove2.me/submissions/3144f604-ea32-4b2f-971c-609db5d63415

import Mathlib
import Definitions.hex_ab.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedUniformisationPolarisedTriple
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedUniformisationPolarisedTripleStatement
import Theorems.hex_14.hex_c5.Thm_GlobalTheory_TorRef_exists_unif_unram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V]
    [IsLocalRing V], CDvr V → ∀ ϖ : V, Irreducible ϖ → ∀ (t : SAB H (Sp V)), PolAt t (jK V) →
    ∃ (V' : Type) (_ : CommRing V') (_ : IsDomain V') (_ : IsLocalRing V') (f : V →+* V'),
      CDvr V' ∧ Function.Injective f ∧ IsLocalHom f ∧ Irreducible (f ϖ) ∧
      ∃ (t' : SAB H (Sp V')) (_ : SABMap t' t (spMap f)), Nonempty (PELUnif (maximalIdeal V') t') := by
  first | exact @GlobalTheory.TorRef.exists_unif_unram | exact GlobalTheory.TorRef.exists_unif_unram | (intros; apply GlobalTheory.TorRef.exists_unif_unram <;> assumption)
end _root_.GlobalTheory.T
