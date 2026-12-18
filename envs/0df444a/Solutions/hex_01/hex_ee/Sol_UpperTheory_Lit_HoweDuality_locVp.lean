-- Prove2me | solution 1 for UpperTheory.Lit.HoweDuality.locVp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:31:29.919654+00:00
-- url     : https://prove2.me/submissions/80a2b6ef-21a7-4f05-90b1-b0d33afc1f83

import Mathlib
import Definitions.hex_6c.hex_f7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_Imports
import Definitions.hex_c2.hex_4c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RelStable
import Definitions.hex_e6.hex_57.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadSph
import Definitions.hex_13.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_RadIrr
import Definitions.hex_9e.hex_6a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_KerV
import Definitions.hex_3e.hex_14.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_KerVp
import Definitions.hex_25.hex_ca.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFixedSum
import Definitions.hex_3e.hex_24.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDuality
import Definitions.hex_1f.hex_e5.Def_Development_WeilBound_ThetaLifts_SphericalSplitting_SphSplitGeo
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsIntertwining
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianKernel
import Definitions.hex_2e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleGeometryUnitaryStatement
import Definitions.hex_87.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsRealFiniteStatement
import Definitions.hex_ac.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_HoweDuality_HoweDualityUnramifiedAllPlaces
import Theorems.hex_6a.hex_84.Thm_UpperTheory_Lit_HoweDuality_sphTri
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple
import Theorems.hex_95.hex_74.Thm_PositivityTheory_Sph_locRep_tri
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_18.hex_c9.Thm_UpperTheory_Lit_HoweDuality_kerVp
import Theorems.hex_f2.hex_04.Thm_UpperTheory_Lit_HoweDuality_radIrr
import Theorems.hex_78.hex_12.Thm_UpperTheory_Lit_HoweDuality_radSph
import Theorems.hex_18.hex_81.Thm_UpperTheory_Lit_HoweDuality_relStable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open scoped Matrix
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.HoweDuality
open GlobalTheory.HoweGlobalPair
namespace UpperTheory.Lit.HoweDuality
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {Bs : Base F E} {a a' : ℕ}
    {G : Geo σ a a'} {Xc : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {R : RealMaps F a a'} {Rf : FinMaps F a a'}
    (hM : IsMatched Bs G Xc om om' R Rf) (v : Pl F) :
    Stable (opFin om' v) (relFin om' v) ∧
      Rad (opFin om' v) (relFin om' v) (LinearMap.ker (Rf.p' v ∘ₗ (SB (Fin a' × Fin (a + a') → Fv F v)).subtype)) := by
  obtain ⟨ω, ρ, L⟩ := (PositivityTheory.Sph.locRep_tri hM.triple v).2
  have hk := kerVp hM v
  refine ⟨relStable L, ?_⟩
  rcases (sphTri F E σ Bs a a' G Xc om om' hM.triple v).2 with h | h
  · exact radSph L h _ hk.1 hk.2.1 hk.2.2.1
  · exact radIrr L h _ hk.1 hk.2.1 hk.2.2.1
end UpperTheory.Lit.HoweDuality
