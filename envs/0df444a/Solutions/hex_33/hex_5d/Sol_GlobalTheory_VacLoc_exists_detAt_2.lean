-- Prove2me | solution 2 for GlobalTheory.VacLoc.exists_detAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:31.05372+00:00
-- url     : https://prove2.me/submissions/631950e1-c9f2-42f6-8f9c-d06055499033

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserActionStatement
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfFinite
import Definitions.hex_7b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmul
import Theorems.hex_c1.hex_1d.Thm_GlobalTheory_VacLoc_mul_det_eq
import Theorems.hex_2e.hex_c8.Thm_GlobalTheory_VacLoc_exists_unit
import Theorems.hex_c5.hex_21.Thm_GlobalTheory_VacLoc_mul_of_orth
import Theorems.hex_65.hex_00.Thm_GlobalTheory_VacLoc_mul_of_idem
import Theorems.hex_19.hex_e1.Thm_GlobalTheory_VacLoc_mul_zero_of
import Theorems.hex_37.hex_6c.Thm_GlobalTheory_VacLoc_mem_aux
import Theorems.hex_e8.hex_66.Thm_GlobalTheory_VacLoc_resS_eq_of_idem
import Theorems.hex_28.hex_9e.Thm_GlobalTheory_VacLoc_det_int
import Theorems.hex_c1.hex_a6.Thm_GlobalTheory_VacLoc_det_mul_det_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_24.hex_f6.Thm_GlobalTheory_IdemRes_toEAf_mem_of_finPart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacLoc
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.VacLoc
theorem _root_.solution {χ : (AE D)ˣ →* Circle} {P : Finset (Pl D.host.E)} {es : Pl D.host.E → AE D}
    (hes : ∀ PP ∈ P, Formalism.L2.NTheta.IsIdemAt (es PP) PP) {e : AE D} {c : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
    (hχ : TameOn χ e P c) {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {g : GA D V} (hg : finE V g ∈ St β)
    {ε : AF D.host.F} (hs : SuppPl ε V g) {a : AE D} (ha : a * a = a) (hinf : infPart D a = 0) (hc : cA D e * a = 0)
    (hP : ∀ PP ∈ P, es PP = a ∨ (es PP * algebraMap (AF D.host.F) (AE D) ε = 0 ∧ es PP * a = 0)) :
    ∃ x : (AE D)ˣ, IsDetAt a V g x ∧
      ((χ x : Circle) : ℂ) = ∏ PP ∈ P, ((c PP (Matrix.GeneralLinearGroup.det (redFn β PP (finE V g))) : ℂˣ) : ℂ) := by
  obtain ⟨h1, hr⟩ := det_int hg
  obtain ⟨h2, -⟩ := det_int (g := g⁻¹) (β := β) (by rw [map_inv]; exact inv_mem hg)
  have hai : toEAf D a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
    GlobalTheory.IdemRes.toEAf_mem_of_finPart (GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← RingHom.map_mul, ha]))
  have hint : ∀ d : AE D, toEAf D d ∈ Formalism.L2.Herm.intAf D.host.F D.host.E →
      toEAf D (a * d + (1 - a)) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := fun d hd => by
    rw [RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one]
    exact mem_aux hai hd
  obtain ⟨x, hx, hx'⟩ := exists_unit ha (det_mul_det_inv V g)
  have i1 : toEAf D (x : AE D) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by rw [hx]; exact hint _ h1
  have i2 : toEAf D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by rw [hx']; exact hint _ h2
  refine ⟨x, hx, hχ x ?_ i1 i2 (mul_of_orth hx hc)
    (fun PP => Matrix.GeneralLinearGroup.det (redFn β PP (finE V g))) fun PP hPP => ?_⟩
  · rw [hx, RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, hinf, zero_mul, zero_add, sub_zero]
  · have k : es PP * (Formalism.L2.Theta.mt V g).det = es PP * (x : AE D) := by
      rcases hP PP hPP with h | ⟨k1, k2⟩
      · rw [h]; exact (mul_of_idem hx ha).symm
      · exact (mul_det_eq _ _ fun i j => mul_zero_of (hs i j) k1).trans (mul_of_orth hx k2).symm
    have k1 := resS_eq_of_idem (hes PP hPP) h1 i1 k
    rw [← k1]
    exact hr PP
end GlobalTheory.VacLoc
