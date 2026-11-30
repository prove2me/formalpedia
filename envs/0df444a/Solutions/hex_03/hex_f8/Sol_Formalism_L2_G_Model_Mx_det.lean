-- Prove2me | solution 1 for Formalism.L2.G.Model.Mx_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:07:42.038217+00:00
-- url     : https://prove2.me/submissions/d1fb424d-9b22-4585-9601-c4c1dcbd20d9

import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Definitions.hex_86.hex_c1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MatQTwDet
import Definitions.hex_e6.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_EdgeLatOfG
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LaTwTranspose
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_41.Thm_Formalism_L2_G_Model_matQ_tw_det
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]
variable [Fact p.Prime]
namespace Formalism.L2.G.Model
theorem _root_.solution (hw : algebraMap O Kf w ≠ 0) (φ : WF p n' ≃+* W) (r : ℕ) {m : ℕ} (pos : S → Fin n')
    (hmat : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit hmat.det)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')) (hg : IsGLW g) (x : S) :
    IsUnit (Mx ι σ w φ r pos hmat g x).det := by
  have hf : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq, (la_tw ι σ (pos x).val M).det =
      (ι.comp ((σ ^ (pos x).val : Qq ≃+* Qq) : Qq →+* Qq)) M.det := fun M => by
    unfold la_tw
    exact (RingHom.map_det _ M).symm
  have hQ := matQ_tw_det (ι := ι) (σ := σ) φ g hg (pos x).val
  unfold Mx
  rw [Matrix.det_mul, isUnit_iff_ne_zero, mul_ne_zero_iff]
  refine ⟨?_, (lb_D_det _ _ _ hw).ne_zero⟩
  rw [hf, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv, map_mul]
  refine mul_ne_zero ?_ ?_
  · rw [← hf]
    exact (la_tw_det ι σ _ hmat hh).ne_zero
  · rw [Ring.inverse_eq_inv, map_inv₀]
    apply inv_ne_zero
    rw [← hf]
    exact hQ.ne_zero
end Formalism.L2.G.Model
