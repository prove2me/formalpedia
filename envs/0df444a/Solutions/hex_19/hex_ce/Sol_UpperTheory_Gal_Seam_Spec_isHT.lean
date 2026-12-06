-- Prove2me | solution 1 for UpperTheory.Gal.Seam.Spec.isHT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:50:35.472491+00:00
-- url     : https://prove2.me/submissions/4f05e7df-c490-4db5-8d2c-150dded0621f

import Definitions.hex_52.hex_c5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateSpectral_HTSpecGood
import Definitions.hex_f6.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SigCEq
import Definitions.hex_f3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_SpecOf
import Theorems.hex_c0.hex_65.Thm_UpperTheory_Gal_Seam_Spec_mul_inv_twist
import Theorems.hex_77.hex_8f.Thm_UpperTheory_Gal_Seam_Spec_phi_spec
import Theorems.hex_2d.hex_24.Thm_UpperTheory_Gal_Seam_Spec_equi_entry
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam UpperTheory.Gal.Seam.Spec
open CrystallineSemistableComparison CrystallineSemistableComparison.HTSpecB
open GlobalTheory.HTLink
variable {l : ℕ} [Fact l.Prime] {K : Formalism.BasicNotions.Loc.FinExt l}
namespace UpperTheory.Gal.Seam.Spec
theorem _root_.solution (P : CrystallineSemistableComparison.HT.HTPre l K.1) (e : IsoFam K) {M : CrystallineSemistableComparison.Model l K.1} (hM : M.Sm) {n : ℕ}
    (hr : Module.finrank ℚ_[l] (M.V n) = ∑ a ∈ Finset.range (n + 1), Module.finrank K.1 (CrystallineSemistableComparison.HT.Hdg M.q a n))
    (hI : P.Inj M n) (F : Frame (K := K) M.q n) : F.IsHT (Phi P e hM F) := by
  obtain ⟨h1, h2⟩ := phi_spec P e hM hr hI F
  refine ⟨⟨Hm P e hM F, h1, h2⟩, fun σ => ?_⟩
  have hx0 : algebraMap ℚ_[l] ℂ_[l] (Formalism.L2.LocGap.Gal.χQ l σ : ℚ_[l]) ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)
  refine mul_inv_twist (Hm P e hM F) (Phi P e hM F) (F.rho σ) _
    (Matrix.diagonal fun c : F.Col => algebraMap ℚ_[l] ℂ_[l] (Formalism.L2.LocGap.Gal.χQ l σ : ℚ_[l]) ^ (c.1 : ℕ))
    ((Hm P e hM F).map (Formalism.Per.σC (σ : Formalism.BasicNotions.Loc.GQ l))) _ h1 ?_ ?_ ?_
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext c
    show algebraMap ℚ_[l] ℂ_[l] (Formalism.L2.LocGap.Gal.χQ l σ : ℚ_[l]) ^ (-((c.1 : ℕ) : ℤ)) *
      algebraMap ℚ_[l] ℂ_[l] (Formalism.L2.LocGap.Gal.χQ l σ : ℚ_[l]) ^ (c.1 : ℕ) = 1
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hx0)]
  · funext c i
    rw [Matrix.diagonal_mul, Matrix.map_apply]
    exact equi_entry P e hM F σ c i
  · rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
end UpperTheory.Gal.Seam.Spec
