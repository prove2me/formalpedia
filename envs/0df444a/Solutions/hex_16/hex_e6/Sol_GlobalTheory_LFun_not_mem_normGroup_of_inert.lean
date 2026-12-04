-- Prove2me | solution 1 for GlobalTheory.LFun.not_mem_normGroup_of_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:36:04.287508+00:00
-- url     : https://prove2.me/submissions/2a6b5a83-1ba8-4675-b2a6-cea1ba032190

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Theorems.hex_a9.hex_e0.Thm_GlobalTheory_LFun_valued_alg
import Theorems.hex_a5.hex_02.Thm_GlobalTheory_LFun_isUnram_iff
import Theorems.hex_be.hex_3b.Thm_GlobalTheory_LFun_exists_conj_basis
import Theorems.hex_30.hex_d7.Thm_GlobalTheory_LFun_valuation_form
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_51.hex_b9.Thm_GlobalTheory_QNorm_places_over
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_93.hex_35.Thm_GlobalTheory_QuadSymbol_mem_normGroup_iff_form
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif unif_spec aboveF upF)
open Neutral.B1 (finiteSingle localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.QuadSymbol (normGroup mem_normGroup_iff_form)
variable {v : HeightOneSpectrum (𝓞 F)} {w w' : HeightOneSpectrum (𝓞 E)}
open scoped WithZeroTopology
namespace GlobalTheory.LFun
theorem _root_.solution (h2 : Module.finrank F E = 2) (hv : ¬ IsSplit (E := E) v)
    (hu : IsUnram (E := E) v) {x : (Fv F v)ˣ} (hx : IsUnifAt v x) : x ∉ normGroup F E (Fv F v) := by
  obtain ⟨σ, δ, b, hσ, -, h0, hb, h1⟩ := exists_conj_basis h2
  obtain ⟨w, h⟩ := (GlobalTheory.QNorm.places_over F E).2.1 v
  rw [mem_normGroup_iff_form b h0 h1]
  rintro ⟨p, q, e⟩
  have hd := HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 F) (K := F) v
  have ho : IsOpen ({WithZero.exp (-1 : ℤ)} : Set (WithZero (Multiplicative ℤ))) :=
    WithZeroTopology.isOpen_iff.2 (Or.inl WithZero.exp_ne_zero.symm)
  have hc : Continuous fun z : Fv F v × Fv F v => Valued.v (z.1 ^ 2 - algebraMap F (Fv F v) δ * z.2 ^ 2) :=
    (Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective F)).comp (by fun_prop)
  obtain ⟨⟨p', q'⟩, hz⟩ := (hd.prodMap hd).exists_mem_open (ho.preimage hc) ⟨(p, q), by
    change Valued.v (p ^ 2 - algebraMap F (Fv F v) δ * q ^ 2) = _
    rw [← e]
    exact hx⟩
  replace hz : Valued.v (algebraMap F (Fv F v) p' ^ 2 - algebraMap F (Fv F v) δ * algebraMap F (Fv F v) q' ^ 2) =
    WithZero.exp (-1 : ℤ) := hz
  rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, valued_alg] at hz
  have h3 := congrArg WithZero.log (valuation_form h2 hσ hb h1 hv h p' q')
  rw [isUnram_iff.1 hu w h, pow_one, hz, WithZero.log_exp, WithZero.log_pow, nsmul_eq_mul] at h3
  omega
end GlobalTheory.LFun
