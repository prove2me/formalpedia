-- Prove2me | solution 1 for GlobalTheory.EigLatSpan.lieComb_of_combAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:58:07.682244+00:00
-- url     : https://prove2.me/submissions/c859bc27-b2c5-4518-8c95-13fffac27bc9

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLetterIntegralInIntegralEigenbasis
import Definitions.hex_40.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedEigenLatticeLeSpanIntegralFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_e8.hex_b3.Thm_GlobalTheory_IntLie_epsMul_alg
import Theorems.hex_a6.hex_da.Thm_GlobalTheory_IntLie_prod_push
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_5f.hex_32.Thm_P2M_GlobalTheory_IntLie_spMap_comp__98c392ea25fd
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.Frames
open Limits MonObj
noncomputable section
open GlobalTheory GlobalTheory.EigLatSpan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
namespace GlobalTheory.EigLatSpan
theorem _root_.solution {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {S : Type} [CommRing S]
    {x : Sp S ⟶ Xo.X} {t : SAB H (Sp S)} (m : SABMap t Xo.univ.t x) {k : ℕ} (q : Fin k → (epsR S ⟶ t.G))
    (a : Fin k → S) (z : epsR S ⟶ t.G) (h : IsCombAt x (fun j => (q j).left ≫ m.φ) a (z.left ≫ m.φ)) :
    IsLieComb a q z := by
  obtain ⟨U, hU, hprod⟩ := h
  let Q : Fin k → (epsR S ⟶ t.G) := fun j => Over.homMk (spMap (epsMul (a j)) ≫ (q j).left) (by
    show (spMap (epsMul (a j)) ≫ (q j).left) ≫ t.G.hom = spMap (algebraMap S (DualNumber S))
    rw [Category.assoc, Over.w (q j)]
    exact (GlobalTheory.IntLie.spMap_comp₂ _ _).trans (congrArg spMap (GlobalTheory.IntLie.epsMul_alg (a j))))
  refine ⟨Q, fun j => rfl, ?_⟩
  have hP := GlobalTheory.IntLie.prod_push m.cart (epsR S) (tEps x) (𝟙 _) (Category.id_comp _) Q U (fun j => by
    rw [Category.id_comp, hU j]; exact Category.assoc _ _ _)
  apply Over.OverMorphism.ext
  apply m.cart.1.hom_ext
  · rw [hP, Category.id_comp, hprod]
  · rw [Over.w z, Over.w ((List.ofFn Q).prod)]
end GlobalTheory.EigLatSpan
