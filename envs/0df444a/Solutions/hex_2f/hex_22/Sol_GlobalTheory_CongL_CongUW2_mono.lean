-- Prove2me | solution 1 for GlobalTheory.CongL.CongUW2.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:55:47.332572+00:00
-- url     : https://prove2.me/submissions/3d1e2ad2-390a-4cff-b384-aa010e6fd2ab

import Mathlib
import Definitions.hex_55.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LatticeDataThicknessBound
import Definitions.hex_0b.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CuspFormLimitTwoPlaces
import Theorems.hex_5a.hex_a3.Thm_GlobalTheory_CongL_SeedWU2_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_58.hex_fd.Thm_GlobalTheory_Cong_LinApprox_mono
import Theorems.hex_64.hex_65.Thm_GlobalTheory_Cong_PolyApprox_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong
open GlobalTheory GlobalTheory.CongL
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}
namespace GlobalTheory.CongL
namespace CongUW2
theorem _root_.solution {Ty : UnitaryAutomorphicTypeClass} {Gen : ℕ → ℕ → Multiset ℂˣ → Prop} {Wt Wt' : SeedWtU}
    (h : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l : ℕ) [Fact l.Prime] (a : ℕ) (ι : Qbar l ≃+* ℂ)
      (w₀ v' : HeightOneSpectrum (𝓞 E)) (U U' : Submodule ℂ (UA E a → ℂ)), Wt' E l a ι w₀ v' U U' → Wt E l a ι w₀ v' U U')
    (hC : CongUW2 Ty Gen Wt') : CongUW2 Ty Gen Wt := by
  intro E _ _ _ l _ ι a ha T hT U hU w₀ v' hw₀ hs hv' hap
  obtain ⟨Kw, h1, h2, h3, h4⟩ := hC E l ι a ha T hT U hU w₀ v' hw₀ hs hv' hap
  refine ⟨Kw, h1, h2, h3, fun Z hZ J O θ hθ => ?_⟩
  obtain ⟨hP, hL⟩ := h4 Z hZ J O θ hθ
  refine ⟨GlobalTheory.Cong.PolyApprox.mono hP ?_, hL⟩
  rintro θ' ⟨U', g1, g2, g3, g4, g5⟩
  exact ⟨U', g1, g2, g3, h E l a ι w₀ v' U U' g4, g5⟩
end CongUW2
end GlobalTheory.CongL
