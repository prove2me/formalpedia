-- Prove2me | solution 2 for Formalism.L2.G.Model.mem_tens_dw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:51:30.610566+00:00
-- url     : https://prove2.me/submissions/343e0c2c-8753-4e4c-9701-3a8e910e28f2

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Theorems.hex_7e.hex_88.Thm_Formalism_L2_G_Model_tens_iff
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_ec.hex_9e.Thm_Formalism_L2_G_Model_lin_one__ec9ef7
import Theorems.hex_c4.hex_c5.Thm_Formalism_L2_G_Model_nuOf_letterWt
import Theorems.hex_c2.hex_e6.Thm_Formalism_L2_G_Model_theta_Hd
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.L2.G.Model
theorem _root_.solution (Kf : Type) [Field Kf] (m : ℕ) (hm : 1 ≤ m) (vec : S → Bool) (d : S → ℕ)
    (x : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) :
    x ∈ tensorLat Kf Kf (fun s => dualWeyl Kf (m + 1) (m + 1) (nuOf (letterWt m (d s) (vec s)))) ↔
      ∃ F ∈ Pol Kf (m + 1) d, x = Th0 Kf m vec F := by
  have h := tens_iff Kf Kf m vec d (fun _ => 1)
    (fun s => dualWeyl Kf (m + 1) (m + 1) (nuOf (letterWt m (d s) (vec s))))
    (fun s x => by
      rw [nuOf_letterWt m hm, ← theta_Hd Kf m hm]
      constructor
      · rintro ⟨P, hP, rfl⟩
        refine ⟨P, hP, ?_⟩
        rw [lin_one, Algebra.algebraMap_self, MvPolynomial.map_id]
        rfl
      · rintro ⟨P, hP, rfl⟩
        refine ⟨P, hP, ?_⟩
        rw [lin_one, Algebra.algebraMap_self, MvPolynomial.map_id]
        rfl) x
  rw [h]
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F, hF, ?_⟩
    rw [Lin_one, Algebra.algebraMap_self, MvPolynomial.map_id]
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F, hF, ?_⟩
    rw [Lin_one, Algebra.algebraMap_self, MvPolynomial.map_id]
end Formalism.L2.G.Model
