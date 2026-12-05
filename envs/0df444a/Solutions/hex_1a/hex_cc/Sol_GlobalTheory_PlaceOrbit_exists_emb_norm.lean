-- Prove2me | solution 1 for GlobalTheory.PlaceOrbit.exists_emb_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:52:08.295039+00:00
-- url     : https://prove2.me/submissions/709a6e24-4eb9-4c61-b6cc-1f64c58c81b6

import Mathlib
import Definitions.hex_2a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamV
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ee.hex_7b.Thm_Formalism_L2_G_Oc_K
import Theorems.hex_f8.hex_48.Thm_Formalism_L2_G_Pend_norm_k0ToC_le_iff
import Theorems.hex_4e.hex_98.Thm_Formalism_L2_G_iC_int_Cp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.G GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem.LocalPack Formalism.MainNotions Formalism.MainNotions.G
attribute [local instance] Formalism.BasicNotions.factResChar
namespace GlobalTheory.PlaceOrbit
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) (n : ℕ) :
    ∃ iK : KfRec D w n →+* ℂ_[(D.what₂.places.resChar w)],
      ∀ x, ‖iK x‖ ≤ 1 ↔ x ∈ Set.range (algebraMap (ORec D w n) (KfRec D w n)) :=
  ⟨(iC (Formalism.L2.G.Pend.k0ToC _)).comp (gL _), fun x =>
    (iC_int_Cp _ (fun y => (Formalism.L2.G.Pend.norm_k0ToC_le_iff _ _).2 ⟨y, rfl⟩) _).symm.trans (Oc_K _ x)⟩
end GlobalTheory.PlaceOrbit
