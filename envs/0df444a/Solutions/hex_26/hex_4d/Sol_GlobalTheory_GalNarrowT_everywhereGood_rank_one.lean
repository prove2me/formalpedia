-- Prove2me | solution 1 for GlobalTheory.GalNarrowT.everywhereGood_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:03:26.705316+00:00
-- url     : https://prove2.me/submissions/7a1afb0e-08e6-4d51-80c9-d11a3668f2dc

import Mathlib
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedGaloisRepNarrow7
import Definitions.hex_04.hex_33.Def_CompanionTheory_EightfoldTheory_ZeroLevelTheory_LocalLanglands_Imports
import Definitions.hex_cd.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedGaloisRepNarrowT
import Theorems.hex_fc.hex_d4.Thm_GlobalTheory_GalNarrowT_everywhereGood_of_toral
import Theorems.hex_31.hex_50.Thm_GlobalTheory_LocGL_IrrGL_isCusp_of
import Theorems.hex_81.hex_49.Thm_GlobalTheory_LocGL_hasSupport_self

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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GalNarrowT
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]
theorem solution (π : CuspSub E 1) : EverywhereGood π := by
  refine everywhereGood_of_toral fun w σ _ => ?_
  have hx : (IrrGL.of σ.ρ σ.smooth σ.irred).IsCusp := IrrGL.isCusp_of.2 ⟨one_pos, σ.smooth, fun s d e he =>
    absurd ((Subgroup.eq_bot_iff_forall _).2 fun u hu => by
      refine Units.ext (Matrix.ext fun i j => ?_)
      obtain rfl : i = j := Subsingleton.elim _ _
      obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
      simpa using (SmGL.mem_unipRad.1 hu).2 a i i) he⟩
  refine ⟨_, hasSupport_self hx, fun y hy => ?_⟩
  rw [Multiset.mem_singleton.1 hy]
  rfl
