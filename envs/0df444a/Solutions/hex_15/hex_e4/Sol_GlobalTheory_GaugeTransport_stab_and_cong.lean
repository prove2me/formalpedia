-- Prove2me | solution 1 for GlobalTheory.GaugeTransport.stab_and_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:32:48.855564+00:00
-- url     : https://prove2.me/submissions/389702c8-63a5-4024-80b8-bec47406ba66

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
variable {R R' : Type} [CommRing R] [CommRing R'] {n m : ℕ}
namespace GlobalTheory.GaugeTransport
theorem _root_.solution {S : Subring R} {S' : Subring R'} (L : Submodule S (Fin n → R))
    (L' : Submodule S' (Fin m → R')) (Φ : (Fin m → R') →+ (Fin n → R)) (hΦ : Function.Bijective Φ)
    (hL : ∀ w, w ∈ L' ↔ Φ w ∈ L) (g : Matrix (Fin m) (Fin m) R') (G : Matrix (Fin n) (Fin n) R)
    (hg : ∀ w, G *ᵥ Φ w = Φ (g *ᵥ w)) :
    ((∀ w, w ∈ L' ↔ g *ᵥ w ∈ L') ↔ ∀ y, y ∈ L ↔ G *ᵥ y ∈ L) ∧
      ∀ N : ℕ, (∀ w ∈ L', ∃ w' ∈ L', (g - 1) *ᵥ w = (N : R') • w') ↔
        ∀ y ∈ L, ∃ z ∈ L, (G - 1) *ᵥ y = (N : R) • z := by
  refine ⟨?_, fun N => ?_⟩
  · rw [hΦ.2.forall]
    refine forall_congr' fun w => ?_
    rw [hg, ← hL, ← hL]
  · rw [hΦ.2.forall]
    refine forall_congr' fun w => ?_
    rw [← hL, hΦ.2.exists]
    refine imp_congr_right fun _ => exists_congr fun w' => ?_
    rw [← hL, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, hg, ← map_sub,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, hΦ.1.eq_iff]
end GlobalTheory.GaugeTransport
