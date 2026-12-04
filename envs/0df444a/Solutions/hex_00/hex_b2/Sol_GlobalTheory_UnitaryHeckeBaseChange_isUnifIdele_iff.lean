-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.isUnifIdele_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:07:38.148473+00:00
-- url     : https://prove2.me/submissions/a8b3f019-75ff-4ca6-9ca2-972c9a092a2b

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_7c.hex_af.Thm_GlobalTheory_UnitaryHeckeBaseChange_of_isPrimeIdem
import Theorems.hex_ec.hex_5c.Thm_GlobalTheory_UnitaryHeckeBaseChange_exists_isPrimeIdem
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnitaryHeckeBaseChange_coe_toIdele
import Theorems.hex_8d.hex_d9.Thm_GlobalTheory_UnitaryHeckeBaseChange_mix_eq_localIdele
import Theorems.hex_a1.hex_e7.Thm_GlobalTheory_UnitaryHeckeBaseChange_toAdele_mix
import Theorems.hex_ee.hex_1a.Thm_GlobalTheory_UnitaryHeckeBaseChange_valued_eq_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (h : IsCMExt F E σ)
include h
namespace GlobalTheory.UnitaryHeckeBaseChange
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (x : (AE F E)ˣ) : IsUnifIdele σ P x ↔
    ∃ ϖ : (P.adicCompletion E)ˣ, IsUniformiser P ϖ ∧
      (∃ r : 𝓞 E, algebraMap E (P.adicCompletion E) r = ϖ) ∧ toIdele F E x = localIdele P ϖ := by
  constructor
  · rintro ⟨e, f, r, hp, h1, h2, hx⟩
    have hv := (valued_eq_iff P r).2 ⟨h1, h2⟩
    have h0 : algebraMap E (P.adicCompletion E) r ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hv
      exact WithZero.exp_ne_zero hv.symm
    refine ⟨Units.mk0 _ h0, hv, ⟨r, rfl⟩, Units.ext ?_⟩
    rw [coe_toIdele, hx, toAdele_mix, toAdele_incA]
    exact mix_eq_localIdele (of_isPrimeIdem h hp).1 _ _ rfl
  · rintro ⟨ϖ, hϖ, ⟨r, hr⟩, hx⟩
    obtain ⟨e, f, hp⟩ := exists_isPrimeIdem h P
    have hv := (valued_eq_iff P r).1 (hr ▸ hϖ)
    refine ⟨e, f, r, hp, hv.1, hv.2, (bijective_toAdele h).1 ?_⟩
    rw [← coe_toIdele, hx, toAdele_mix, toAdele_incA]
    exact (mix_eq_localIdele (of_isPrimeIdem h hp).1 _ _ hr).symm
end GlobalTheory.UnitaryHeckeBaseChange
