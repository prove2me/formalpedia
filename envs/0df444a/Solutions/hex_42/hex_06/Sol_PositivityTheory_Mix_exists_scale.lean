-- Prove2me | solution 1 for PositivityTheory.Mix.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:33.707227+00:00
-- url     : https://prove2.me/submissions/cc75ecd1-6896-426c-a545-6c24a9257c69

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fd.hex_c3.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneGen
import Definitions.hex_bc.hex_5d.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneAd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2b.hex_54.Thm_PositivityTheory_Mix_PlaneOK_exists_lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.Mix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n k : ℕ}
variable {Y : Spc F E n} {H : Plane E n k} {ε : AE F E}
namespace PositivityTheory.Mix
theorem _root_.solution (h : PlaneOK (cA σ).toRingHom (incM F Y.J) ε (incV F H.x) (incV F H.y) (incM F H.ι)) (t : ℕ) (ht : t ≠ 0) :
    ∃ m : UA σ Y.J, mat m *ᵥ incV F H.x = (t : AE F E) • incV F H.x ∧
      (t : AE F E) • (mat m *ᵥ incV F H.y) = incV F H.y ∧ ∀ z : Fin k → AE F E, mat m *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z := by
  have hu : IsUnit (t : AE F E) := by
    have := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 ht : (t : E) ≠ 0)).map (inclR (F := F) (E := E) (AF F))
    rwa [map_natCast] at this
  obtain ⟨u, hu⟩ := hu
  obtain ⟨m, h0, h1, h2, h3⟩ := h.exists_lev u
  refine ⟨⟨m, h0⟩, hu ▸ h1, ?_, h3⟩
  change (t : AE F E) • (m.1 *ᵥ _) = _
  rw [h2, smul_smul, ← map_natCast (cA σ).toRingHom t, ← map_mul, ← hu, u.mul_inv, map_one, one_smul]
end PositivityTheory.Mix
