-- Prove2me | Definitions.hex_4e.hex_c1.Def_Development_WeilBound_ThetaLifts_DoubleEigenvalues_DblEigenW
-- name    : Development_WeilBound_ThetaLifts_DoubleEigenvalues_DblEigenW
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:36:54.64947+00:00
-- url     : https://prove2.me/theorems/4ec1c313-64d9-59ed-abe1-d27ce3f549c1
-- title:
--   Dbl Eigen W
-- statement:
--   Definitions and structural lemmas for Dbl Eigen W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/DoubleEigenvalues/DblEigenW.lean

import Definitions.hex_88.hex_e4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Theorems.hex_aa.hex_05.Thm_GlobalTheory_InertSph_one_mem_KAt
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKU.Vac
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {v : Pl F}
variable (σ) in

def KSub (X : Spc F E n) (v : Pl F) : Subgroup (UA σ X.J) where
  carrier := KAt σ X v
  one_mem' := GlobalTheory.InertSph.one_mem_KAt σ X v
  mul_mem' := fun {a b} ha hb => ⟨(USub' σ X v).mul_mem ha.1 hb.1, fun y hy => ⟨by
    rw [show mat (a * b) = mat a * mat b from rfl, ← Matrix.mulVec_mulVec]; exact (ha.2 _ (hb.2 y hy).1).1, by
    rw [mul_inv_rev, show mat (b⁻¹ * a⁻¹) = mat b⁻¹ * mat a⁻¹ from rfl, ← Matrix.mulVec_mulVec]
    exact (hb.2 _ (ha.2 y hy).2).2⟩⟩
  inv_mem' := fun {a} ha => ⟨(USub' σ X v).inv_mem ha.1, fun y hy => ⟨(ha.2 y hy).2, by rw [inv_inv]; exact (ha.2 y hy).1⟩⟩
section Alg
variable {R A α β : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) [Fintype α] [Fintype β]
end Alg
end PositivityTheory.ThKU.Vac
end


