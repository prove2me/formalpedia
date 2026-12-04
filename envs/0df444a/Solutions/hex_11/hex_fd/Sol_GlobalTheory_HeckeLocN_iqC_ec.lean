-- Prove2me | solution 1 for GlobalTheory.HeckeLocN.iqC_ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:25:21.16913+00:00
-- url     : https://prove2.me/submissions/cfa2a7ce-7f33-4e08-bb1c-c889fb8a59d9

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_dc.hex_e2.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdTie
import Definitions.hex_c9.hex_c5.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdStd
import Definitions.hex_ad.hex_34.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdProj
import Definitions.hex_72.hex_0c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeLift0
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC
noncomputable section
open GlobalTheory GlobalTheory.HeckeLocN
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}
namespace GlobalTheory.HeckeLocN
theorem _root_.solution (X : CoefIn D.what₂) (j : ℕ) (w : D.what₂.places.Pl) (x : D.what₂.LL) :
    iqC X j w (ecC X j w x) = X.E.emb w x :=
  congrArg Subtype.val ((FractionRing.algEquiv ↥(Loc.OL (X.Kx j w)) ↥(X.Kx j w).1).apply_symm_apply
    (Formalism.BasicNotions.Examples₂.TwB.phiL (X.Kx j w) (X.E.emb w) (X.hKx j w) x))
end GlobalTheory.HeckeLocN
