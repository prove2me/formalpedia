-- Prove2me | solution 1 for GlobalTheory.VWeil.IrrW.mono0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:43:13.314528+00:00
-- url     : https://prove2.me/submissions/5989ad8f-98a9-4734-9d4a-719664038778

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_ee.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonodromyFreeSumIrreducibles
import Definitions.hex_8d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilGroupIsSemisimpleOfSemisimpleFrob
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
import Definitions.hex_b8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneSemisimple
import Definitions.hex_a0.hex_83.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SumTrWEqZeroOfFrobCoset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.VWeil
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
namespace GlobalTheory.VWeil
namespace IrrW
theorem _root_.solution (z : IrrW h) : z.1.mono0 := by
  obtain ⟨_, n, a, rfl, ha⟩ := z
  exact (WD.monodromyZero_ofWeilDeligneRepClass_iff a).2 (N_eq_zero_of_irr a ha)
end IrrW
end GlobalTheory.VWeil
