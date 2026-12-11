-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DnAdel.actSameOff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T04:58:49.278842+00:00
-- url     : https://prove2.me/submissions/4853f736-cc83-464a-b573-5f35f4a437b9

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_87.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfDecoratedLatticeSplicedAtPlaceStatement
import Definitions.hex_02.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MoveDownPointPreservesIndexFramesStatement
import Definitions.hex_59.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetCongrIndexFramesLocalLatticesStatement
import Definitions.hex_99.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesRationalActionEqStatement
import Definitions.hex_37.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimesNotSelfConjugateDisjointTypeTwistStatement
import Definitions.hex_43.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMulStatement
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MoveDownLevelPrimeAdelicFactorisation
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DnAdel
namespace GlobalTheory.Mem.Col2.DnAdel
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
    {ST SG : Finset (HeightOneSpectrum (𝓞 E))} (v : HeightOneSpectrum (𝓞 F)) {d d' : Deco E n ST SG}
    (h : Deco.SameOff ST SG v d d') (ga : Sp E n ≃ₗ[E] Sp E n) (hh : GLG E n SG) :
    Deco.SameOff ST SG v (d.act ga hh) (d'.act ga hh) where
  N Q hQ := by
    ext x
    show x ∈ localization₂ Q.asIdeal (gmap ga d.N) ↔ x ∈ localization₂ Q.asIdeal (gmap ga d'.N)
    rw [mem_localization_gmap, mem_localization_gmap, h.N Q hQ]
  f Q hQ := by
    funext x
    show d.f Q (ga.symm x) = d'.f Q (ga.symm x)
    rw [h.f Q hQ]
  be w hw := by
    funext x
    show (hh w).1.mulVec (d.be w (ga.symm x)) = (hh w).1.mulVec (d'.be w (ga.symm x))
    rw [h.be w hw]
end GlobalTheory.Mem.Col2.DnAdel
