-- Prove2me | Definitions.hex_d3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneRelUnique
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneRelUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:00:33.566416+00:00
-- url     : https://prove2.me/theorems/d3f478c0-3d3d-5d11-ae9f-4c81ad9d39d8
-- title:
--   Weil Deligne Rel Unique
-- statement:
--   Definitions and structural lemmas for Weil Deligne Rel Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneRelUnique.lean

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_89.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAevalEqSmulOnEigenspace
import Definitions.hex_16.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionElementFrobeniusPowerStatement
import Definitions.hex_c4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaLiftOfResidualTrivialStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.ConjWD
section
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
theorem actsAs_conj {A : ValuationSubring Ω} {q : ℕ} {g σ : G E Ω} (hg : g ∈ Dec (F := E) A)
    {a b : ℕ} (hσ : ActsAs A q σ a b) : ActsAs A q (g * σ * g⁻¹) a b := by
  refine ⟨(Dec (F := E) A).mul_mem ((Dec (F := E) A).mul_mem hg hσ.1) ((Dec (F := E) A).inv_mem hg),
    fun x hx => ?_⟩
  have hy : A.valuation ((g⁻¹ : G E Ω) x) ≤ 1 := val_apply_le_one ((Dec (F := E) A).inv_mem hg) hx
  have h1 := hσ.2 _ hy
  rw [← valuation_apply_lt_one_iff hg, map_sub, map_pow, map_pow, mul_inv_apply] at h1
  exact h1
end
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
def conjW (g : G E Ω) (hg : g ∈ Dec (F := E) A) (σ : Weil h) : Weil h :=
  ⟨g * σ * g⁻¹, by obtain ⟨a, b, hab⟩ := σ.2; exact ⟨a, b, actsAs_conj hg hab⟩⟩
end GlobalTheory.ConjWD
namespace GlobalTheory.ConjWD
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end GlobalTheory.ConjWD


