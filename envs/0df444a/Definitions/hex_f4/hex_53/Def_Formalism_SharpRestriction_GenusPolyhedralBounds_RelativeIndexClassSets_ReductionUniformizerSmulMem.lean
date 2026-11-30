-- Prove2me | Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:15:27.305369+00:00
-- url     : https://prove2.me/theorems/f453ec18-8634-53d8-9549-50f583d0a7dd
-- title:
--   Reduction Uniformizer Smul Mem
-- statement:
--   Definitions and structural lemmas for Reduction Uniformizer Smul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ReductionUniformizerSmulMem.lean

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1e.hex_d1.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_val_le_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
section Val
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {ι : Type*} (y : ι → X.Pt la)
def Dp (u : WeightFamilies.Wt D j) (t : ι → ℝ) : Submodule (𝓞 B.KO) (B.Cusp j u) where
  carrier := {F | ∀ ζ, ((t ζ : ℝ) : EReal) ≤ X.vAt la (y ζ) (X.inc u F)}
  zero_mem' := fun ζ => by rw [map_zero, X.vAt_zero]; exact le_top
  add_mem' := fun {a b} ha hb ζ => by
    rw [map_add]
    exact le_trans (le_min (ha ζ) (hb ζ)) (X.vAt_add la (y ζ) _ _)
  smul_mem' := fun a F hF ζ => by
    by_cases ha : a = 0
    · rw [ha, zero_smul, map_zero, X.vAt_zero]; exact le_top
    · have ha' : algebraMap (𝓞 B.KO) B.KO a ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 B.KO) B.KO)).2 ha
      rw [← algebraMap_smul B.KO a F, map_smul, X.vAt_smul la (y ζ) _ _ ha']
      have h0 : (0 : ℤ) ≤ vAdd la (algebraMap (𝓞 B.KO) B.KO a) :=
        (Formalism.MainNotions.Gaps.SizeBoundsAlt.val_le_one_iff la ha').1 (la.valuation_le_one a)
      have h1 : (0 : EReal) ≤ (((vAdd la (algebraMap (𝓞 B.KO) B.KO a) : ℤ) : ℝ) : EReal) := by exact_mod_cast h0
      calc ((t ζ : ℝ) : EReal) = 0 + (t ζ : ℝ) := (zero_add _).symm
        _ ≤ _ := add_le_add h1 (hF ζ)
end Val
section AA
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)
end AA
end Formalism.MainNotions.Gaps.EtaleWeightGaps


