-- Prove2me | solution 3 for UpperTheory.Gal.Gen.mem_fixedBy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:04:04.228487+00:00
-- url     : https://prove2.me/submissions/6ee2a789-6d00-47de-9f51-238188ea953d

import Mathlib
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_ec.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GenDataEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
theorem solution {W : Wt E a} {C : Subgroup (UA E a)} {f : algForms W} :
    f ∈ fixedBy W C ↔ ∀ k ∈ C, ∀ v g, f.1 v (g * k) = f.1 v g := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold fixedBy; first | tauto | simp_all | grind | aesop)
