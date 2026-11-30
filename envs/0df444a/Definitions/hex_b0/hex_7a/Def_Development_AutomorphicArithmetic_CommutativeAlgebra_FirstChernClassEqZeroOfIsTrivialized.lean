-- Prove2me | Definitions.hex_b0.hex_7a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_FirstChernClassEqZeroOfIsTrivialized
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_FirstChernClassEqZeroOfIsTrivialized
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:37:50.446914+00:00
-- url     : https://prove2.me/theorems/b07a23bc-7557-5f52-b96f-348efee2529e
-- title:
--   First Chern Class Eq Zero Of Is Trivialized
-- statement:
--   Definitions and structural lemmas for First Chern Class Eq Zero Of Is Trivialized, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/FirstChernClassEqZeroOfIsTrivialized.lean

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
namespace UpperTheory.ChernClassOfTrivializedBundle
section Res
variable {R : Type} [CommRing R] {F G : Shv R}
end Res
abbrev II (q : ℕ) : Cx (ZMod q) := res (ZMod q) (tw q 1)
abbrev dd (q : ℕ) {U : Scheme.{0}} (a : Sec ((II q).X 0) U) : Sec ((II q).X 1) U := Sec.map ((II q).d 0 1) a
abbrev ur {V U : Scheme.{0}} (g : V ⟶ U) : (Γ(U, ⊤))ˣ →* (Γ(V, ⊤))ˣ := Units.map g.appTop.hom.toMonoidHom
variable {q : ℕ} [NeZero q]
abbrev ff (q : ℕ) {U : Scheme.{0}} (a b : (Γ(U, ⊤))ˣ) : Sec ((II q).X 0) U :=
  kumT q U a + kumT q U b - kumT q U (a * b)
def Dd (q : ℕ) [NeZero q] {U : Scheme.{0}} (s : (Γ(U, ⊤))ˣ) : Sec ((II q).X 1) U :=
  pick fun D => ∀ (V : Scheme.{0}) (g : V ⟶ U) (v : (Γ(V, ⊤))ˣ), v ^ q = ur g s → Sec.res g D = dd q (kumT q V v)
def Ph (q : ℕ) [NeZero q] {U : Scheme.{0}} (s t : (Γ(U, ⊤))ˣ) : Sec ((II q).X 0) U :=
  pick fun D => ∀ (V : Scheme.{0}) (g : V ⟶ U) (a b : (Γ(V, ⊤))ˣ), a ^ q = ur g s → b ^ q = ur g t →
    Sec.res g D = ff q a b
section Line
variable {X : Spc} (L : X ⟶ ofCat (glCat 1))
end Line
section Main
variable {X : Spc}
def fam (A0 : ∀ U : Scheme.{0}, Sx X 0 U → Sec ((II q).X 1) U) (A1 : ∀ U : Scheme.{0}, Sx X 1 U → Sec ((II q).X 0) U) :
    ∀ (p : ℕ) (s : ℤ), -(p : ℤ) + 1 = s → ∀ U : Scheme.{0}, Sx X p U → Sec ((II q).X s) U
  | 0, s, h, U, x => Eq.rec (motive := fun s _ => Sec ((II q).X s) U) (A0 U x) (show (1 : ℤ) = s by simpa using h)
  | 1, s, h, U, x => Eq.rec (motive := fun s _ => Sec ((II q).X s) U) (A1 U x) (show (0 : ℤ) = s by simpa using h)
  | _ + 2, _, _, _, _ => 0
end Main
end UpperTheory.ChernClassOfTrivializedBundle
end


