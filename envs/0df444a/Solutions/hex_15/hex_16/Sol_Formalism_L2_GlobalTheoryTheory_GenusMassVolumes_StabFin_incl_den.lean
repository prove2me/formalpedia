-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.incl_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:33:16.733147+00:00
-- url     : https://prove2.me/submissions/17799de0-e47e-4deb-aabd-1af8fd02a712

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_mem_SI
import Theorems.hex_bd.hex_88.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_isIntegral_of_intOE
import Theorems.hex_2f.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_exists_den_of_incl
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
theorem _root_.solution : ∃ D : 𝓞 F, D ≠ 0 ∧
    ∀ e : E, (1 : Af F) ⊗ₜ[F] e ∈ SI F E → IsIntegral ℤ ((D : F) • e) := by
  obtain ⟨D, hD, h⟩ := Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory.exists_den_of_incl F E
  refine ⟨D, hD, fun e he => isIntegral_of_intOE (h e ?_)⟩
  rw [mem_SI, Algebra.TensorProduct.comm_tmul] at he
  exact he
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
