-- Prove2me | solution 2 for PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.actsAs_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:09.304484+00:00
-- url     : https://prove2.me/submissions/2c79451d-e3e8-4269-9352-fe8e59b270b5

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_69.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SplitPlaceExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] {A : ValuationSubring Ω}
namespace PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
theorem _root_.solution {q a b : ℕ} {σ : G K Ω} (hσ : ActsAs A q σ a b) (n : ℕ) : ActsAs A q σ (a + n) (b + n) := by
  refine ⟨hσ.1, fun x hx => ?_⟩
  have h1 := cong_pow (val_pow_le_one (val_apply_le_one hσ.1 hx) _) (val_pow_le_one hx _) (hσ.2 x hx) (q ^ n)
  rwa [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h1
end PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
