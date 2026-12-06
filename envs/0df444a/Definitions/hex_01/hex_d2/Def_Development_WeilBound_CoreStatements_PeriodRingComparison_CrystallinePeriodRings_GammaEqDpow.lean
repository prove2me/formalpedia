-- Prove2me | Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
-- name    : Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:41.323651+00:00
-- url     : https://prove2.me/theorems/01d24ed7-28ae-5e02-81b3-385e4928f7f2
-- title:
--   Gamma Eq Dpow
-- statement:
--   Definitions and structural lemmas for Gamma Eq Dpow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/CrystallinePeriodRings/GammaEqDpow.lean

import Mathlib
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_88.hex_d0.Thm_Reformulated_AutPerF_AcrisZero_factorial_mul_gamma
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_a0.hex_50.Thm_Reformulated_AutPerF_adicMap_adicMap
import Theorems.hex_16.hex_d4.Thm_Reformulated_AutPerF_adicMap_eq_id
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id


set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
namespace Cmp6
variable (l : ℕ) [Fact l.Prime]
abbrev OC : Type := ↥(PadicComplexInt l)
abbrev NC : Type := ↥(normInteger ℂ_[l])
abbrev e : OC l ≃+* NC l := Formalism.Per6.intEquiv l
theorem gamma_eq_dpow (n : ℕ) (x : Reformulated.AutPerF.Ainf l (NC l)) :
    Reformulated.AutPerF.AinfInv.gamma n (algebraMap (Reformulated.AutPerF.Ainf l (NC l)) (Reformulated.AutPerF.AinfInv l (NC l)) x) =
      ACris.dpow n x := by
  symm
  rw [ACris.dpow_eq_iff]
  exact Reformulated.AutPerF.AinfInv.factorial_mul_gamma n _
theorem acrisZero_eq : Reformulated.AutPerF.acrisZero l (NC l) = ACris.ACrisZero ℂ_[l] l := by
  unfold Reformulated.AutPerF.acrisZero ACris.ACrisZero
  congr 1
  ext y
  constructor
  · rintro ⟨n, x, hx, rfl⟩
    exact ⟨n, x, RingHom.mem_ker.2 hx, (gamma_eq_dpow l n x).symm⟩
  · rintro ⟨n, x, hx, rfl⟩
    exact ⟨n, x, RingHom.mem_ker.1 hx, (gamma_eq_dpow l n x).symm⟩
def zeroEquiv : Reformulated.AutPerF.AcrisZero l (NC l) ≃+* ACris.ACrisZero ℂ_[l] l :=
  (Subalgebra.equivOfEq _ _ (acrisZero_eq l)).toRingEquiv
def acrisNHom : Reformulated.AutPerF.Acris l (NC l) →+* ACris.ACris ℂ_[l] l :=
  Reformulated.AutPerF.adicMap _ _ (zeroEquiv l).toRingHom (Reformulated.AutPerF.span_natCast_le_comap l _)
def acrisNInv : ACris.ACris ℂ_[l] l →+* Reformulated.AutPerF.Acris l (NC l) :=
  Reformulated.AutPerF.adicMap _ _ (zeroEquiv l).symm.toRingHom (Reformulated.AutPerF.span_natCast_le_comap l _)
def acrisN : Reformulated.AutPerF.Acris l (NC l) ≃+* ACris.ACris ℂ_[l] l :=
  RingEquiv.ofRingHom (acrisNHom l) (acrisNInv l)
    (RingHom.ext fun x => by
      change acrisNHom l (acrisNInv l x) = x
      exact (Reformulated.AutPerF.adicMap_adicMap _ _ _ _ _ (RingHom.id _) _ _
        (Reformulated.AutPerF.span_natCast_le_comap l _) (fun a => (zeroEquiv l).apply_symm_apply a) x).trans
        (Reformulated.AutPerF.adicMap_eq_id _ _ _ (fun _ => rfl) x))
    (RingHom.ext fun x => by
      change acrisNInv l (acrisNHom l x) = x
      exact (Reformulated.AutPerF.adicMap_adicMap _ _ _ _ _ (RingHom.id _) _ _
        (Reformulated.AutPerF.span_natCast_le_comap l _) (fun a => (zeroEquiv l).symm_apply_apply a) x).trans
        (Reformulated.AutPerF.adicMap_eq_id _ _ _ (fun _ => rfl) x))
def acrisO : Reformulated.AutPerF.Acris l (OC l) ≃+* Reformulated.AutPerF.Acris l (NC l) :=
  RingEquiv.ofRingHom (Reformulated.AutPerF.Acris.map l (e l).toRingHom)
    (Reformulated.AutPerF.Acris.map l (e l).symm.toRingHom)
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.id_apply, Reformulated.AutPerF.Acris.map_map,
        show (e l).toRingHom.comp (e l).symm.toRingHom = RingHom.id _ from
          RingHom.ext fun y => (e l).apply_symm_apply y, Reformulated.AutPerF.Acris.map_id])
    (RingHom.ext fun x => by
      rw [RingHom.comp_apply, RingHom.id_apply, Reformulated.AutPerF.Acris.map_map,
        show (e l).symm.toRingHom.comp (e l).toRingHom = RingHom.id _ from
          RingHom.ext fun y => (e l).symm_apply_apply y, Reformulated.AutPerF.Acris.map_id])
def cA : Reformulated.AutPerF.Acris l (OC l) ≃+* ACris.ACris ℂ_[l] l := (acrisO l).trans (acrisN l)
end Cmp6


