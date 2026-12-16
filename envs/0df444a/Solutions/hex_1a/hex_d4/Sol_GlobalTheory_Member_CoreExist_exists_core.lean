-- Prove2me | solution 1 for GlobalTheory.Member.CoreExist.exists_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:12:14.860069+00:00
-- url     : https://prove2.me/submissions/b8cc6729-51ce-45a7-a66c-6c1318d6bb11

import Mathlib
import Definitions.hex_0d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsParPinsCanon
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HeckeCharacterFamilyConductorStatement
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCorePb
import Theorems.hex_8a.hex_13.Thm_GlobalTheory_Member_CoreExist_exists_prime_over
import Theorems.hex_7f.hex_8a.Thm_GlobalTheory_Member_CoreExist_exists_core_pb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.Member GlobalTheory.Member.CoreExist
namespace GlobalTheory.Member.CoreExist
theorem _root_.solution : ∀ (D : D7), OFull D → OZeta D → VolTieG D → (∃ T : CoreJ D, LawsJ T ∧ LawsCore T.toCore ∧ T.Q.Canon) ∧ ∀ pb : Fin 2 → HeightOneSpectrum (𝓞 D.host.K), (∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.K) ∈ (pb k).asIdeal) → ∃ T : CoreJ D, LawsJ T ∧ LawsCore T.toCore ∧ T.Q.Canon ∧ T.pb = pb := by
  intro D hO hZ hV
  refine ⟨?_, exists_core_pb D hO hZ hV⟩
  choose pb hg using fun k => exists_prime_over D.host.K (D.host.g_prime k)
  obtain ⟨T, h₁, h₂, h₃, -⟩ := exists_core_pb D hO hZ hV pb hg
  exact ⟨T, h₁, h₂, h₃⟩
end GlobalTheory.Member.CoreExist
