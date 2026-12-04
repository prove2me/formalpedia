-- Prove2me | solution 1 for GlobalTheory.TwU.KerMove.perO_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:15:41.184584+00:00
-- url     : https://prove2.me/submissions/ecca2f89-5108-47d1-a68b-e76bd889aabc

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_9c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsLast
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.KerMove
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {a b : ℕ}
namespace GlobalTheory.TwU.KerMove
theorem _root_.solution (AA0 : Submodule (𝓞 D.host.E) D.host.E) (N₁ N : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E a))
    (N₁' N' : Submodule (𝓞 D.host.E) (Formalism.L2.Col.Sp D.host.E b)) (f : Formalism.L2.Col.HomE D.host.E a b →ₗ[D.host.E] Formalism.L2.Col.HomE D.host.E a b)
    (hf : ∀ x ∈ homO N₁ N₁', f x ∈ homO N N') (x : Formalism.L2.Col.HomE D.host.E a b) (hx : x ∈ perO AA0 N₁ N₁') :
    f x ∈ perO AA0 N N' := by
  have h : (perO AA0 N₁ N₁').map (f.restrictScalars (𝓞 D.host.E)) ≤ perO AA0 N N' := by
    unfold perO
    rw [Submodule.map_span_le]
    rintro z ⟨r, hr, y, hy, rfl⟩
    refine Submodule.subset_span ⟨r, hr, f y, hf y hy, ?_⟩
    rw [LinearMap.coe_restrictScalars, map_smul]
  exact h (Submodule.mem_map_of_mem hx)
end GlobalTheory.TwU.KerMove
