-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_abelian__LevelModel_finVol_of_levelLaws_274277e2c2c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:36:51.298363+00:00
-- url     : https://prove2.me/submissions/50d808fe-781d-4a52-9a6e-2d13c9929a23

import Mathlib
import Definitions.hex_98.hex_f4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AbsAZero
import Definitions.hex_3d.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_ExistsCtxOkOfPins
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_3c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMemberDictionaryContextGoodEmbedding
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NonemptyFrPtComplex
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_a1.hex_cf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NormEmbeddingHostFormConstantEq
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_FinalJoin2_volPairEx_and_finVol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.abelian₂ GlobalTheory.CompanionTheory.Ar.abelian₂.LevelModel
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.Member Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.abelian₂.LevelModel
theorem _root_.solution {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r} {V : HSp D}
    {dict : ∀ σ : c.F →+* ℂ, GA D V → Σ k, Frame ((U σ).X k).Ψ D.R.r} (h : LevelLaws U V dict) : FinVol V :=
  (GlobalTheory.FinalJoin2.volPairEx_and_finVol D V h.sig).2
end GlobalTheory.CompanionTheory.Ar.abelian₂.LevelModel
