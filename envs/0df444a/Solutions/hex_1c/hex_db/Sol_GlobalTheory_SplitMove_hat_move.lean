-- Prove2me | solution 1 for GlobalTheory.SplitMove.hat_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T05:02:06.028285+00:00
-- url     : https://prove2.me/submissions/cfb14e40-9ea3-4672-b251-020fb6ea114e

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_93.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntSubIsLattice
import Theorems.hex_f3.hex_ac.Thm_GlobalTheory_SplitMove_exists_eq_latOf
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitMove
variable {D : D7}
namespace GlobalTheory.SplitMove
theorem _root_.solution (V : HSp D) (g : GA D V) (N : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (hN : Moves V rfl g N) :
    (∀ z ∈ GlobalTheory.AdLat.hat D.host.F (intSub D V.rank : Set (Fin V.rank → D.host.E)),
      (finHom V g).1 *ᵥ z ∈ GlobalTheory.AdLat.hat D.host.F (N : Set (Fin V.rank → D.host.E))) ∧
    (∀ z ∈ GlobalTheory.AdLat.hat D.host.F (N : Set (Fin V.rank → D.host.E)),
      (finHom V g⁻¹).1 *ᵥ z ∈ GlobalTheory.AdLat.hat D.host.F (intSub D V.rank : Set (Fin V.rank → D.host.E))) := by
  obtain ⟨-, -, hh⟩ := exists_eq_latOf V g N hN
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [← SetLike.mem_coe, hh]; exact ⟨z, hz, rfl⟩
  · rw [← SetLike.mem_coe, hh] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [Matrix.mulVec_mulVec, map_inv, Units.inv_mul, Matrix.one_mulVec]
    exact hy
end GlobalTheory.SplitMove
