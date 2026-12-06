-- Prove2me | solution 1 for GlobalTheory.CongL.apartAll_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:47:31.825367+00:00
-- url     : https://prove2.me/submissions/795b6b5b-85c7-4e26-824f-01961efbfd59

import Mathlib
import Definitions.hex_77.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatchOfMatchOffTEmpty
import Definitions.hex_33.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ApartAllEmpty
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong
open GlobalTheory GlobalTheory.CongL
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}
namespace GlobalTheory.CongL
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) : ApartAll (∅ : Finset (HeightOneSpectrum (𝓞 E))) w :=
  fun _ h => absurd h (Finset.notMem_empty _)
end GlobalTheory.CongL
