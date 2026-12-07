-- Prove2me | solution 1 for GlobalTheory.ArchKX.archActX_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:12.13107+00:00
-- url     : https://prove2.me/submissions/ca35ad69-f77a-4cb0-973d-624aedfe3e7c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanWeilOperatorIntertwinesSchroedinger
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationIntegralAction
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralActsEqVolume
import Theorems.hex_48.hex_e8.Thm_GlobalTheory_ArchKX_actAB_one
import Theorems.hex_58.hex_a3.Thm_GlobalTheory_ArchUniq_Coord_coordI_lift
import Theorems.hex_fc.hex_af.Thm_GlobalTheory_ArchUniq_Coord_coordI_one
import Theorems.hex_99.hex_4d.Thm_GlobalTheory_ArchUniq_Coord_lift_coordI
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchHeis GlobalTheory.ThK
open scoped Matrix Classical SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchKX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ArchKX
theorem _root_.solution (M : Model σ X W) (g : UA σ X.J) (v) : archActX M g (archActX M g⁻¹ v) = v := by
  have e : archActX M g⁻¹ v = coordI M (mat g⁻¹ * M.co.e.symm (liftV v.1, liftV v.2)) := by
    rw [archActX, actAB_one]
  rw [archActX, e, lift_coordI, actAB_one, Matrix.mul_smul, coordI_one, ← Matrix.mul_assoc,
    GlobalTheory.StabHaar.mat_mul_inv, Matrix.one_mul, coordI_lift]
end GlobalTheory.ArchKX
