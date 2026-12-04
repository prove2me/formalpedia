-- Prove2me | solution 1 for GlobalTheory.CBGal.Model.not_slightlyReg_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:32.153232+00:00
-- url     : https://prove2.me/submissions/b2239974-86b9-4c68-ab8e-2df6fcec17ef

import Mathlib
import Definitions.hex_eb.hex_18.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OddOrSlightlyRegIffOfEven
import Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotSlightlyRegRankOne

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
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.TheRec
open GlobalTheory.CBGal
open GlobalTheory GlobalTheory.CBGal GlobalTheory.CBGal.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CBGal.Model
theorem _root_.solution (π : CuspSub E 1) : ¬ SlightlyReg π := by
  rintro ⟨τ, z, -, -, i, j, -, hj, -⟩
  have := j.2; omega
end GlobalTheory.CBGal.Model
