-- Prove2me | solution 1 for GlobalTheory.HeckeConj.angle_idF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:20:52.799823+00:00
-- url     : https://prove2.me/submissions/7c006c1d-28af-428b-8d56-3ac0dd389d0f

import Mathlib
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmType
import Definitions.hex_98.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChart
import Definitions.hex_79.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryCharPiComplexUnitsEqProdZpowStatement
import Definitions.hex_6d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsContinuousCircleCharExtensionStatement
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnitsStatement
import Definitions.hex_a7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFinitePartsStatement
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Theorems.hex_67.hex_3d.Thm_GlobalTheory_HeckeConj_angle_coe
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeConj
namespace GlobalTheory.HeckeConj
theorem _root_.solution (D : D7) {θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ}
    (h : ∀ z, θ (sigR (Ainf D.host.F) D.sp.cm.sig z) = starRingEnd ℂ (θ z)) (a : (AF D.host.F)ˣ) :
    angle D θ (idF D a) = 1 := by
  refine Circle.ext ?_
  have h0 : θ (infPart D (idF D a : AE D)) ≠ 0 := (Units.map (θ.comp (infPart D)).toMonoidHom (idF D a)).ne_zero
  have h1 : sigR (Ainf D.host.F) D.sp.cm.sig (infPart D (idF D a : AE D)) = infPart D (idF D a : AE D) := by
    show fstA D.host.F (a : AF D.host.F) ⊗ₜ[D.host.F] D.sp.cm.sig 1 = fstA D.host.F (a : AF D.host.F) ⊗ₜ[D.host.F] 1
    rw [map_one]
  rw [angle_coe, ← h, h1, div_self h0, Circle.coe_one]
end GlobalTheory.HeckeConj
