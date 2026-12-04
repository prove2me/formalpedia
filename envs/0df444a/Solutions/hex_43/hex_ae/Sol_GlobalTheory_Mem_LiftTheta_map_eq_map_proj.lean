-- Prove2me | solution 1 for GlobalTheory.Mem.LiftTheta.map_eq_map_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:16.120119+00:00
-- url     : https://prove2.me/submissions/9fdee867-8b3c-4328-9c67-74299dbbb326

import Mathlib
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_61.hex_e5.Thm_GlobalTheory_Mem_LiftForms_hform_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open Formalism.IndefR.Cx
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftTheta
variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {N H : Type} [AddCommGroup N] [Module ℂ N] [AddCommGroup H] [Module ℂ H]
namespace GlobalTheory.Mem.LiftTheta
theorem _root_.solution [StarRing K] {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (th : M →ₗ[ℂ] N) {n d : ℕ} (J : (Fin n → K) →ₛₗ[σ] M) {Hm : Matrix (Fin n) (Fin n) K} {E : Matrix (Fin n) (Fin d) K}
    {Pr : Matrix (Fin d) (Fin n) K} (hp : IsOrthProj Hm E Pr) (hin : ∀ x y, inner ℂ (J x) (J y) = σ (hform Hm x y))
    (hle : Submodule.span ℂ (Set.range fun k => J (E *ᵥ Pi.single k 1)) ≤ (LinearMap.ker th)ᗮ)
    (hsur : ∀ y, th y ∈ Submodule.span ℂ (Set.range fun k => th (J (E *ᵥ Pi.single k 1)))) (x : Fin n → K) :
    th (J x) = th (J (E *ᵥ (Pr *ᵥ x))) := by
  have hge : (LinearMap.ker th)ᗮ ≤ Submodule.span ℂ (Set.range fun k => J (E *ᵥ Pi.single k 1)) := by
    intro y hy
    have h1 := hsur y
    rw [show (fun k => th (J (E *ᵥ Pi.single k 1))) = th ∘ fun k => J (E *ᵥ Pi.single k 1) from rfl, Set.range_comp,
      ← Submodule.map_span] at h1
    obtain ⟨z, hz, hzy⟩ := h1
    have h2 : y - z ∈ LinearMap.ker th := by rw [LinearMap.mem_ker, map_sub, hzy, sub_self]
    have h3 : y - z ∈ (LinearMap.ker th)ᗮ := sub_mem hy (hle hz)
    have h4 : y - z = 0 := inner_self_eq_zero.1 (h3 _ h2)
    rw [sub_eq_zero.1 h4]
    exact hz
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ← Submodule.orthogonal_orthogonal (LinearMap.ker th)]
  intro u hu
  have h5 : Submodule.span ℂ (Set.range fun k => J (E *ᵥ Pi.single k 1)) ≤
      (Submodule.span ℂ {J x - J (E *ᵥ (Pr *ᵥ x))})ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hin, hin,
      LiftForms.hform_orth hp, sub_self]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h5 (hge hu))
end GlobalTheory.Mem.LiftTheta
