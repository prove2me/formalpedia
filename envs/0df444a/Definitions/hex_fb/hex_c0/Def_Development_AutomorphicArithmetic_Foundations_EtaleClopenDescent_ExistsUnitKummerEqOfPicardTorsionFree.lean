-- Prove2me | Definitions.hex_fb.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsUnitKummerEqOfPicardTorsionFree
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsUnitKummerEqOfPicardTorsionFree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T00:13:19.07503+00:00
-- url     : https://prove2.me/theorems/fbc0e550-0580-54d2-8020-ed59fca44b3c
-- title:
--   Exists Unit Kummer Eq Of Picard Torsion Free
-- statement:
--   Definitions and structural lemmas for Exists Unit Kummer Eq Of Picard Torsion Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsUnitKummerEqOfPicardTorsionFree.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_21.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLiftStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSecStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwistStatement
import Definitions.hex_db.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsResolutionMapAugmentationSpecStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_78.hex_ce.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUnitEqMultiplicativeGroupSection
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_KummerMapAddOfUnitSecAdd
import Definitions.hex_60.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsInjectiveH1GmToPic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace UpperTheory.Kum1
abbrev RT (q : ℕ) [NeZero q] : Shv ℤ := (restr (Int.castRingHom (ZMod q))).obj (tw q 1)
abbrev II (q : ℕ) [NeZero q] : Cx (ZMod q) := res _ (tw q 1)
abbrev JJ : Cx ℤ := res ℤ Gm
def Good (q : ℕ) [NeZero q] {X : Scheme.{0}}
    (ρ : ∀ (U : Scheme.{0}) (s : ℤ), Sec ((II q).X s) U →+ Sec (JJ.X s) U)
    (z : Sec ((II q).X 1) X) (w : Sec (JJ.X 0) X) (V : Scheme.{0}) (g : V ⟶ X)
    (Y : Sec ((II q).X 0) V) : Prop :=
  ∃ (y : Sec ((II q).X 0) V) (v : (Γ(V, ⊤))ˣ), Sec.map ((II q).d 0 1) y = Sec.res g z ∧
    ρ V 0 y + Sec.map (resι ℤ Gm) (unitSec v) = Sec.res g w ∧ Y = y + kumT q V v
section
variable {q : ℕ} [NeZero q] {X : Scheme.{0}}
  {ρ : ∀ (U : Scheme.{0}) (s : ℤ), Sec ((II q).X s) U →+ Sec (JJ.X s) U}
  (ρnat : ∀ {V U : Scheme.{0}} (g : V ⟶ U) (s : ℤ) (a : Sec ((II q).X s) U),
    Sec.res g (ρ U s a) = ρ V s (Sec.res g a))
  (ρd : ∀ (U : Scheme.{0}) (s t : ℤ) (a : Sec ((II q).X s) U),
    Sec.map (JJ.d s t) (ρ U s a) = ρ U t (Sec.map ((II q).d s t) a))
  {z : Sec ((II q).X 1) X} {w : Sec (JJ.X 0) X}
end
section
variable {q : ℕ} [NeZero q] {X : Scheme.{0}}
  {ρ : ∀ (U : Scheme.{0}) (s : ℤ), Sec ((II q).X s) U →+ Sec (JJ.X s) U}
  {z : Sec ((II q).X 1) X} {w : Sec (JJ.X 0) X}
end
end UpperTheory.Kum1


