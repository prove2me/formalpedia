-- Prove2me | Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T19:17:31.993716+00:00
-- url     : https://prove2.me/theorems/c3b33a07-ac14-5741-be11-57d8f1c3d18a
-- title:
--   Is Zero Pres Zero Mod
-- statement:
--   Definitions and structural lemmas for Is Zero Pres Zero Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroPresZeroMod.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_25.hex_0a.Thm_GlobalTheory_MixedLocalChains_FrobQuot_natCast_eq_zero_fibI
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains
namespace GlobalTheory.FrobFilt
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
  (B : GlobalTheory.Vert.Model O)
def frob : B.X.Modules ⥤ B.X.Modules :=
  Scheme.Modules.pullback (GlobalTheory.SS.FrobField.absFrob _ p 1 Fact.out
      (FrobQuot.natCast_eq_zero_fibI p B) ≫ (fibI p B).subschemeι) ⋙
    Scheme.Modules.pushforward (fibI p B).subschemeι
def IsGenSpecial (x : B.X) : Prop := x ∉ B.gen ∧ ∀ y : B.X, y ∉ B.gen → y ⤳ x → y = x
def NoEmb (F : B.X.Modules) : Prop :=
  ∀ (U V : B.X.Opens) (h : V ≤ U), (∀ x ∈ U, IsGenSpecial B x → x ∈ V) →
    Function.Injective ((Scheme.Modules.presheaf F).map (homOfLE h).op)
instance : (frob p B).Additive := inferInstanceAs ((_ ⋙ _).Additive)
variable {B}
variable (B) in

def presZero : Pres B where
  r := 1
  E := QCoh.structureModule B.X
  E' := QCoh.structureModule B.X
  vb := VB.isVB_structureModule _
  vb' := VB.isVB_structureModule _
  ψ := 𝟙 _
  iso := by rw [CategoryTheory.Functor.map_id]; infer_instance
end GlobalTheory.FrobFilt


