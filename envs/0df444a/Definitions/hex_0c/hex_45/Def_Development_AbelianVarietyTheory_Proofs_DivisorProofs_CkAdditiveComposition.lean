-- Prove2me | Definitions.hex_0c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveComposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveComposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:45:53.27428+00:00
-- url     : https://prove2.me/theorems/0c452c30-922b-5212-b283-82430aceb79a
-- title:
--   Ck Additive Composition
-- statement:
--   Definitions and structural lemmas for Ck Additive Composition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkAdditiveComposition.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_41.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedDifference
import Definitions.hex_80.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterizationStatement
import Definitions.hex_be.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeSymmetricStatement
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
import Definitions.hex_94.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoNormalModelStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CkChain
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open GlobalTheory.Vert.Model
section Chain
variable {Z : Model O} {E E' E'' : Z.X.Modules} {N : ℕ} {φ : Z.GenIso E E'} {φ' : Z.GenIso E' E''}
  (P : FlagPair φ N) (fl'' : Flag E'' N) (gen₂ : ∀ i, Z.GenIso (P.fl'.F i) (fl''.F i))
  (h₂ : ∀ i, (gen₂ i).hom ≫ Z.genRes.map (fl''.ι i) = Z.genRes.map (P.fl'.ι i) ≫ φ'.hom)
def second : FlagPair φ' N := ⟨P.fl', fl'', gen₂, h₂⟩
def third (φ'' : Z.GenIso E E'') (h : φ''.hom = φ.hom ≫ φ'.hom) : FlagPair φ'' N :=
  ⟨P.fl, fl'', fun i => P.gen i ≪≫ gen₂ i, fun i => by
    rw [Iso.trans_hom, Category.assoc, h₂, ← Category.assoc, P.gen_ι, Category.assoc, h]⟩
variable (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p]
end Chain
end GlobalTheory.CkChain


