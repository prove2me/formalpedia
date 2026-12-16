-- Prove2me | solution 1 for GlobalTheory.RealMult.eq_zero_of_forall_away
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:20:20.560589+00:00
-- url     : https://prove2.me/submissions/508c5de3-db20-4fe3-b434-225c069ba994

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_c5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreeOn
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularRuleExtOfLevelTwelveStatement
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAffineDeterminantGeneratorStatement
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenLocalFactorizationStatement
import Definitions.hex_5c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorRuleBaseChangeStatement
import Definitions.hex_38.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatNormalFibersOpenExtensionStatement
import Definitions.hex_d3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfEqOnRapoportUnitSix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMult
theorem _root_.solution {R : Type} [CommRing R] (d : R)
    (h : ∀ p : PrimeSpectrum R, ∃ f : R, f ∉ p.asIdeal ∧ algebraMap R (Localization.Away f) d = 0) : d = 0 := by
  by_contra hd
  have hann : Submodule.annihilator (R ∙ d) ≠ ⊤ := by
    intro htop
    apply hd
    have : (1 : R) ∈ Submodule.annihilator (R ∙ d) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_annihilator_span_singleton, one_smul] at this
    exact this
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hann
  obtain ⟨f, hf, hfd⟩ := h ⟨M, hM.isPrime⟩
  rw [← map_zero (algebraMap R (Localization.Away f)), IsLocalization.eq_iff_exists (Submonoid.powers f)] at hfd
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hfd
  simp only [mul_zero] at hn
  apply hf
  apply (hM.isPrime).mem_of_pow_mem n
  apply hle
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
  exact hn
