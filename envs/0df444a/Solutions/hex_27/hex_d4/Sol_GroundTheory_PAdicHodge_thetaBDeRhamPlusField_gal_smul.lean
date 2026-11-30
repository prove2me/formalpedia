-- Prove2me | solution 1 for GroundTheory.PAdicHodge.thetaBDeRhamPlusField_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:00:39.923329+00:00
-- url     : https://prove2.me/submissions/b38e6763-2cad-4628-bcdf-09d91e0ed5ca

import Mathlib
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Theorems.hex_1e.hex_90.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_evalB_toBDeRhamPlus
import Theorems.hex_dd.hex_8b.Thm_GroundTheory_PAdicHodge_gal_smul_bdR_def
import Theorems.hex_b8.hex_66.Thm_GroundTheory_PAdicHodge_gal_smul_toBDeRhamPlus
import Theorems.hex_12.hex_e2.Thm_GroundTheory_PAdicHodge_thetaBDeRhamPlus_eq_zero_of_evalB_one_eq_zero
import Theorems.hex_bd.hex_15.Thm_GroundTheory_PAdicHodge_thetaBDeRhamPlusField_toBDeRhamPlus_galAway

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔸" => Localization.Away (p : WittVector p (PreTilt (normInteger ℂ_[p]) p))
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "J" => RingHom.ker (fontaineThetaInvertP (normInteger ℂ_[p]) p)
local notation "θ" => WittVector.fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (x : 𝔹) :
    IsPerfectoidField.thetaBDeRhamPlusField p (σ • x) =
      σ • IsPerfectoidField.thetaBDeRhamPlusField p x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (IsPerfectoidField.evalB ℂ_[p] p 1 x)
  have hx : IsPerfectoidField.evalB ℂ_[p] p 1 (x - toBDeRhamPlus 𝒪 p a) = 0 := by
    rw [map_sub, IsPerfectoidField.evalB_toBDeRhamPlus, ha, sub_self]
  have hσx : IsPerfectoidField.evalB ℂ_[p] p 1 (σ • (x - toBDeRhamPlus 𝒪 p a)) = 0 := by
    rw [gal_smul_bdR_def, evalB_galBdRHom, hx, map_zero]
  have e1 := thetaBDeRhamPlus_eq_zero_of_evalB_one_eq_zero hx
  have e2 := thetaBDeRhamPlus_eq_zero_of_evalB_one_eq_zero hσx
  have f1 : IsPerfectoidField.thetaBDeRhamPlusField p x =
      IsPerfectoidField.thetaBDeRhamPlusField p (toBDeRhamPlus 𝒪 p a) := by
    rw [← sub_eq_zero, ← map_sub, IsPerfectoidField.thetaBDeRhamPlusField, RingHom.comp_apply, e1,
      map_zero]
  have f2 : IsPerfectoidField.thetaBDeRhamPlusField p (σ • x) =
      IsPerfectoidField.thetaBDeRhamPlusField p (σ • toBDeRhamPlus 𝒪 p a) := by
    rw [← sub_eq_zero, ← map_sub, ← smul_sub, IsPerfectoidField.thetaBDeRhamPlusField,
      RingHom.comp_apply, e2, map_zero]
  rw [f2, f1, gal_smul_toBDeRhamPlus, thetaBDeRhamPlusField_toBDeRhamPlus_galAway]
end GroundTheory.PAdicHodge
