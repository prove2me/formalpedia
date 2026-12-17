-- Prove2me | solution 1 for GlobalTheory.T.short_exact_pair_chern_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:17.420581+00:00
-- url     : https://prove2.me/submissions/14e17501-1d06-4de3-9f2b-75d8fe069ffc

import Mathlib
import Definitions.hex_07.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactPairChernRelation
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_8d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactPairChernRelationStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_Vert_Model_exists_genIso_ker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (Z : GlobalTheory.Vert.Model O) (A B C A' B' C' : Z.X.Modules) (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (f' : A' ⟶ B') (g' : B' ⟶ C') (hfg' : f' ≫ g' = 0),
    (ShortComplex.mk f g hfg).ShortExact → (ShortComplex.mk f' g' hfg').ShortExact →
    ∀ (s s' : ℕ), GlobalTheory.VB.IsVB C s → GlobalTheory.VB.IsVB C' s' →
    ∀ [A.IsQuasicoherent] [B.IsQuasicoherent] [A'.IsQuasicoherent] [B'.IsQuasicoherent]
    (φB : Z.GenIso B B') (φC : Z.GenIso C C'),
    Z.genRes.map g ≫ φC.hom = φB.hom ≫ Z.genRes.map g' →
    ∃ γ : Z.GenIso A A', γ.hom ≫ Z.genRes.map f' = Z.genRes.map f ≫ φB.hom := by
  first | exact @GlobalTheory.Vert.Model.exists_genIso_ker | exact GlobalTheory.Vert.Model.exists_genIso_ker | (intros; apply GlobalTheory.Vert.Model.exists_genIso_ker <;> assumption)
end _root_.GlobalTheory.T
