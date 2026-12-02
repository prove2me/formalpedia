-- Prove2me | solution 1 for GlobalTheory.GaugeSquare.emb_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:45:15.740835+00:00
-- url     : https://prove2.me/submissions/f6f626ba-6269-4aa4-92fc-8449cf31409d

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath
import Theorems.hex_46.hex_7a.Thm_GlobalTheory_GaugeSquare_emb_apply
import Theorems.hex_11.hex_2a.Thm_GlobalTheory_GaugeSquare_symm_rel
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeSquare
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R]
variable {M : ℕ} {J : Matrix (Fin (M + 1 + 1)) (Fin (M + 1 + 1)) E} {x : Fin 1 → Fin (M + 1 + 1) → E}
  {B : Matrix (Fin (M + 1 + 1)) (Fin (M + 1)) E} {J₁ : Matrix (Fin (M + 1)) (Fin (M + 1)) E}
  {y : Fin 1 → Fin (M + 1) → E} {C : Matrix (Fin (M + 1)) (Fin M) E}
  {J₀ : Matrix (Fin M) (Fin M) E}
variable {R} {e : Hstab R σ J x ≃* HA R σ J₁} {e' : Hstab R σ J₁ y ≃* HA R σ J₀}
namespace GlobalTheory.GaugeSquare
theorem _root_.solution (he : ∀ g : Hstab R σ J x, FrameRelR R σ J J₁ B (g : HA R σ J) (e g))
    (he' : ∀ g : Hstab R σ J₁ y, FrameRelR R σ J₁ J₀ C (g : HA R σ J₁) (e' g)) (h : HA R σ J₀) :
    mt R (emb R e e' h) * (B * C).map (inclR (F := F) R) = (B * C).map (inclR (F := F) R) * mt R h := by
  have h2 := he' (e'.symm h)
  rw [e'.apply_symm_apply] at h2
  rw [emb_apply, Matrix.map_mul, ← Matrix.mul_assoc, symm_rel he, Matrix.mul_assoc, Matrix.mul_assoc]
  exact congrArg _ h2
end GlobalTheory.GaugeSquare
