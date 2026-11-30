-- Prove2me | solution 1 for Formalism.L2.G.Model.tw_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:58.940109+00:00
-- url     : https://prove2.me/submissions/f6466b16-4e3b-47a0-9094-ecd3c91347b0

import Definitions.hex_bf.hex_c3.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
import Definitions.hex_3a.hex_a1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSidePos
import Theorems.hex_e4.hex_4c.Thm_Formalism_L2_G_Model_tw_mul
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {Qq Kf : Type} [Field Qq] [Field Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) {k : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) :
    la_tw ι σ s (g⁻¹).transpose = ((la_tw ι σ s g)⁻¹).transpose := by
  have key : la_tw ι σ s g⁻¹ = (la_tw ι σ s g)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← tw_mul, Matrix.nonsing_inv_mul _ hg]
    unfold la_tw
    exact map_one _
  rw [← key]
  ext a b
  rfl
end Formalism.L2.G.Model
