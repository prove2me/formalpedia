-- Prove2me | solution 2 for GlobalTheory.TwU.KerMove.xiL_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:29:24.900318+00:00
-- url     : https://prove2.me/submissions/f576eb90-2870-44bf-9cd0-064ae3a3bf50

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
import Theorems.hex_3f.hex_72.Thm_GlobalTheory_TwU_KerMove_xiL_map
import Theorems.hex_60.hex_2c.Thm_GlobalTheory_TwU_KerMove_isReps_image
import Theorems.hex_cf.hex_52.Thm_Formalism_L2_Ker_twist_representatives
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d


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
variable {V : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq V] (H : Sesq V) (α : V → ℂ) (T : V ≃+ V)
namespace GlobalTheory.TwU.KerMove
theorem _root_.solution {A B Λ A₁ B₁ Λ₁ : AddSubgroup V} (hyp : SplitHyp H α A B Λ) (hH : ∀ x y, H (T x) (T y) = H x y)
    (hα : ∀ x, α (T x) = α x) (hΛ : ∀ x, T x ∈ Λ ↔ x ∈ Λ₁) (hA : ∀ x, T x ∈ A ↔ x ∈ A₁) (hB : ∀ x, T x ∈ B ↔ x ∈ B₁)
    {SX SA SB SX₁ SA₁ SB₁ : Finset V} (hSX : IsReps Λ A SX) (hSA : IsReps B (Λ ⊓ A) SA) (hSB : IsReps Λ B SB)
    (hSX₁ : IsReps Λ₁ A₁ SX₁) (hSA₁ : IsReps B₁ (Λ₁ ⊓ A₁) SA₁) (hSB₁ : IsReps Λ₁ B₁ SB₁) (vol : ℝ)
    {θ : V → ℂ} (hθ : θ ∈ fixedBy H α Λ) {Φ : V → ℂ} (hΦ : InvOn A B Φ) (z : V) :
    xiL H α vol SX₁ SA₁ SB₁ (fun v => Φ (T v)) (fun v => θ (T v)) z = xiL H α vol SX SA SB Φ θ (T z) := by
  have hΛA : ∀ x, T x ∈ Λ ⊓ A ↔ x ∈ Λ₁ ⊓ A₁ := fun x => by
    rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, hΛ, hA]
  rw [← xiL_map H α T hH hα]
  exact twist_representatives V H α A B Λ hyp SX SA SB _ _ _ hSX hSA hSB (isReps_image T hSX₁ hΛ hA)
    (isReps_image T hSA₁ hB hΛA) (isReps_image T hSB₁ hΛ hB) vol θ hθ Φ hΦ (T z)
end GlobalTheory.TwU.KerMove
