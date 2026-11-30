-- Prove2me | solution 1 for UpperTheory.V.W.psib_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:47:56.552122+00:00
-- url     : https://prove2.me/submissions/14ed87c5-0bcb-4b1a-a163-042f7b32e402

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_17.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamZl
import Definitions.hex_b0.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFactor
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_ec.hex_05.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfOpenSet
import Definitions.hex_0f.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamFree
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
namespace UpperTheory.V.W
theorem _root_.solution (l : ℕ) [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
    [CharP (ResidueField O) l] (n : ℕ) (r : Resid F O n) (v : F.Vl) (i : Fin n) (g : F.mu v) : r.psib v i g = 1 := by
  obtain ⟨k, hk⟩ := (CommGroup.primaryComponent.isPGroup (G := TopologicalAbelianization (F.Gv v)) (p := l)) ⟨_, g.2⟩
  have h1 : (QuotientGroup.mk' (commutator (F.Gv v)).topologicalClosure (g : F.Gv v)) ^ l ^ k = 1 :=
    congrArg Subtype.val hk
  rw [← map_pow] at h1
  have h2 : (g : F.Gv v) ^ l ^ k ∈ (commutator (F.Gv v)).topologicalClosure := (QuotientGroup.eq_one_iff _).1 h1
  have h3 : (commutator (F.Gv v)).topologicalClosure ≤ (r.psib v i).ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _)
      (Subgroup.isClosed_of_isOpen _ (r.psib_open v i))
  have h4 : r.psib v i g ^ l ^ k = 1 := by rw [← map_pow]; exact h3 h2
  have h5 : ((r.psib v i g : (ResidueField O)ˣ) : ResidueField O) ^ l ^ k = 1 := by
    rw [← Units.val_pow_eq_pow_val, h4, Units.val_one]
  have h6 : (((r.psib v i g : (ResidueField O)ˣ) : ResidueField O) - 1) ^ l ^ k = 0 := by
    rw [sub_pow_char_pow, h5]; simp
  exact Units.ext (sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero k (Fact.out : l.Prime).ne_zero) |>.1 h6))
end UpperTheory.V.W
