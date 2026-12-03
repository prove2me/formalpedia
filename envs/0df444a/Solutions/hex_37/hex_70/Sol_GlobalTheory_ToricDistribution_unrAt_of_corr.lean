-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.unrAt_of_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:00:53.549177+00:00
-- url     : https://prove2.me/submissions/47f2ad8f-19e2-486d-a9ca-6789c55c8a12

import Mathlib
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.ToricDistribution
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} {i : X.Tw} {Q : Finset (HeightOneSpectrum (𝓞 D.host.E))}
  {art : Ideles D.host.E →* Gab D.host.E N.Om} {r : X.RCG i Q →* ℂˣ} {ξ : HChar D.host.E}
namespace GlobalTheory.ToricDistribution
theorem _root_.solution (ha : IsGlobalArtin art) (h : Corr art (r.comp (X.art i Q)) ξ) {P : HeightOneSpectrum (𝓞 D.host.E)}
    (hP : P ∉ Q) : ξ.UnrAt P :=
  h.unr ha (N.plOm.2 P) fun σ hσ => by rw [MonoidHom.comp_apply, X.art_unr i Q P hP _ (N.plOm.2 P) σ hσ, map_one]
end GlobalTheory.ToricDistribution
