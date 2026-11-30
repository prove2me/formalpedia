-- Prove2me | Definitions.hex_0c.hex_bd.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_UCardChoose
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_UCardChoose
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T17:25:10.631247+00:00
-- url     : https://prove2.me/theorems/0cbd2407-1482-5bca-af61-2a35247d720c
-- title:
--   UCard Choose
-- statement:
--   Definitions and structural lemmas for UCard Choose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/UCardChoose.lean

import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open Matrix
namespace Formalism.L2.NX
section UCard
variable {r : ℕ}
theorem IsUniTri.det_eq_one {R : Type} [CommRing R] {M : Matrix (Fin r) (Fin r) R} (hM : IsUniTri r M) :
    M.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hM.1]
  simp [hM.2]
abbrev SUp (r : ℕ) : Type := {q : Fin r × Fin r // q.1 < q.2}
def uniTriEquiv (R : Type) [CommRing R] :
    {M : Matrix (Fin r) (Fin r) R // IsUniTri r M} ≃ (SUp r → R) where
  toFun M q := M.1 q.1.1 q.1.2
  invFun f := ⟨Matrix.of fun a b => if h : a < b then f ⟨(a, b), h⟩ else if a = b then 1 else 0,
    fun a b hba => by
      have h1 : ¬ a < b := not_lt.2 (le_of_lt hba)
      have h2 : a ≠ b := ne_of_gt hba
      simp [Matrix.of_apply, h1, h2],
    fun a => by simp⟩
  left_inv M := by
    apply Subtype.ext
    ext a b
    simp only [Matrix.of_apply]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h]
    · simp [M.2.2 a]
    · have h1 : ¬ a < b := not_lt.2 (le_of_lt h)
      have h2 : a ≠ b := ne_of_gt h
      have h3 : M.1 a b = 0 := M.2.1 h
      simp [h1, h2, h3]
  right_inv f := by
    funext q
    simp [q.2]
theorem card_SUp (r : ℕ) : Nat.card (SUp r) = r * (r - 1) / 2 := by
  have e : SUp r ≃ Σ b : Fin r, {a : Fin r // a < b} :=
    { toFun := fun q => ⟨q.1.2, q.1.1, q.2⟩
      invFun := fun s => ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : ∀ b : Fin r, Fintype.card {a : Fin r // a < b} = (b : ℕ) := by
    intro b
    rw [Fintype.card_subtype, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id]
variable {ι : Type} [Fintype ι]
noncomputable def uupEquiv (p : ι → ℕ) (r : ℕ) :
    Uup p r ≃ ∀ x, {M : Matrix (Fin r) (Fin r) (ZMod (p x)) // IsUniTri r M} where
  toFun g x := ⟨((g.1 x : GL (Fin r) (ZMod (p x))) : Matrix (Fin r) (Fin r) (ZMod (p x))), g.2 x⟩
  invFun M := ⟨fun x => Matrix.nonsingInvUnit (M x).1 (by rw [(M x).2.det_eq_one]; exact isUnit_one),
    fun x => (M x).2⟩
  left_inv g := by
    apply Subtype.ext
    funext x
    apply Units.ext
    rfl
  right_inv M := by
    funext x
    rfl
theorem card_Uup (p : ι → ℕ) (r : ℕ) : Nat.card (Uup p r) = ∏ x, p x ^ (r * (r - 1) / 2) := by
  rw [Nat.card_congr (uupEquiv p r), Nat.card_pi]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Nat.card_congr (uniTriEquiv (ZMod (p x))), Nat.card_fun, card_SUp, Nat.card_zmod]
example : Nat.card (Uup (fun _ : Fin 1 => 3) 3) = 27 := by
  rw [card_Uup]; rfl
example : Nat.card (Uup (fun x : Fin 2 => if x = 0 then 2 else 5) 2) = 10 := by
  rw [card_Uup]; decide
end UCard
end Formalism.L2.NX
namespace Formalism.L2
open Formalism.BasicNotions NX
end Formalism.L2


