-- Prove2me | solution 1 for P2M_GlobalTheory_Vert_Model_FlagPair_exists_chain_pull_comp__ff4909251e66
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:56:48.993713+00:00
-- url     : https://prove2.me/submissions/5a7109b3-7ba6-4f79-be73-13fba83b599b

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_e7.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullbackComposition
import Definitions.hex_06.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairCompositionExists
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_98.hex_7c.Thm_GlobalTheory_ArcTransport_transport
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_29.hex_05.Thm_GlobalTheory_OneBasis_ShortSum_transport
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_SecMove_transport
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_65.hex_2c.Thm_GlobalTheory_Weight_StrictPos_ofIso
import Theorems.hex_f2.hex_c5.Thm_P2M_GlobalTheory_Vert_Model_GenIso_pull_pull_hom__14164ad9c827
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.FlagPair
namespace GlobalTheory.Vert.Model.FlagPair
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Z Z₁ Z₂ : Model O} {f : Z₁.X ⟶ Z.X} {g : Z₂.X ⟶ Z₁.X}
    (hf : f ≫ Z.str = Z₁.str) (hg : g ≫ Z₁.str = Z₂.str) (hfg : (g ≫ f) ≫ Z.str = Z₂.str)
    {E E' E'' : Z.X.Modules} (φ : Z.GenIso E E') (φ' : Z.GenIso E' E'') (N : ℕ)
    (P : FlagPair ((φ.pull hf).pull hg) N) (Q : FlagPair ((φ'.pull hf).pull hg) N)
    (hQ : Q.fl = P.fl') :
    ∃ (P₁ : FlagPair (φ.pull hfg) N) (Q₁ : FlagPair (φ'.pull hfg) N), Q₁.fl = P₁.fl' :=
  ⟨P.transport ((Scheme.Modules.pullbackComp g f).app E) ((Scheme.Modules.pullbackComp g f).app E')
      (GenIso.pull_pull_hom' hf hg hfg φ),
    Q.transport ((Scheme.Modules.pullbackComp g f).app E') ((Scheme.Modules.pullbackComp g f).app E'')
      (GenIso.pull_pull_hom' hf hg hfg φ'),
    congrArg (fun fl => GlobalTheory.Vert.Flag.ofIso fl ((Scheme.Modules.pullbackComp g f).app E')) hQ⟩
end GlobalTheory.Vert.Model.FlagPair
