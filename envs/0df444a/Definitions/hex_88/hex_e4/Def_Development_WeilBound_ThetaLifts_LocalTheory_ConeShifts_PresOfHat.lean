-- Prove2me | Definitions.hex_88.hex_e4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:34:44.827786+00:00
-- url     : https://prove2.me/theorems/88e49432-2602-5a40-bd3b-41b731a63659
-- title:
--   Pres Of Hat
-- statement:
--   Definitions and structural lemmas for Pres Of Hat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PresOfHat.lean

import Definitions.hex_5d.hex_cd.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_StarMemSchA
import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_14.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOne
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_VacAny_at_mul_right
import Theorems.hex_6a.hex_ec.Thm_GlobalTheory_VacAny_at_sub
import Theorems.hex_5a.hex_c3.Thm_GlobalTheory_VacAny_at_zero
import Theorems.hex_6f.hex_d1.Thm_PositivityTheory_ThKH_Iwas_at_mul_right
import Theorems.hex_79.hex_90.Thm_PositivityTheory_ThKH_Iwas_at_sub
import Theorems.hex_1c.hex_29.Thm_PositivityTheory_ThKH_Iwas_at_zero
import Theorems.hex_62.hex_e7.Thm_PositivityTheory_ThKH_Locrep_mul_mem_UAt
import Theorems.hex_af.hex_dc.Thm_PositivityTheory_ThKH_Locrep_one_mem_UAt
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
namespace PositivityTheory.ThKG.Loc.Cone.Vf
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {v : Pl F}
variable (σ) in

def USub' (X : Spc F E n) (v : Pl F) : Subgroup (UA σ X.J) where
  carrier := UAt σ X (evFin F v)
  one_mem' := one_mem_UAt X v
  mul_mem' := mul_mem_UAt
  inv_mem' := fun {g} hg => by
    have e0 : mat g⁻¹ * mat g = 1 := g.1.inv_mul
    have e : mat g⁻¹ - 1 = 0 - mat g⁻¹ * (mat g - 1) := by rw [mul_sub, e0, mul_one, zero_sub, neg_sub]
    change At _ (mat g⁻¹ - 1)
    rw [e]
    exact at_sub at_zero (at_mul_right _ hg)
end PositivityTheory.ThKG.Loc.Cone.Vf
namespace PositivityTheory.ThKG.Loc.Cone
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep Vf
end PositivityTheory.ThKG.Loc.Cone
end


