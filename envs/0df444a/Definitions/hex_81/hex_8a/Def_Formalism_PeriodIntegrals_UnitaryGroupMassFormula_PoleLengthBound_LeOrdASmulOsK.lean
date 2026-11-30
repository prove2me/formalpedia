-- Prove2me | Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:38:08.220265+00:00
-- url     : https://prove2.me/theorems/818a422a-4ad8-5b05-bbc9-62a23c7327fd
-- title:
--   Le Ord ASmul Os K
-- statement:
--   Definitions and structural lemmas for Le Ord ASmul Os K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PoleLengthBound/LeOrdASmulOsK.lean

import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Theorems.hex_82.hex_01.Thm_PI_PoleLengthCount_hasse_preserves_kernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
namespace PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
section
variable (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO))
theorem rD_eq (β : Idx D j G.N →₀ ℕ) (x : ↥(HK X la G.w wF))
    (h : hasse X la G.w β (x : Lw X la G.w) ∈ HK X la G.w wF) :
    rD G la β x = toA0K X la G.w wF ⟨_, h⟩ := by
  unfold rD
  rw [dif_pos h]
theorem rD_add (β : Idx D j G.N →₀ ℕ) (x y : ↥(HK X la G.w wF)) :
    rD G la β (x + y) = rD G la β x + rD G la β y := by
  have hP := hasse_preserves_kernel G la
  rw [rD_eq G la β _ (hP β _ (x + y).2), rD_eq G la β _ (hP β _ x.2), rD_eq G la β _ (hP β _ y.2), ← map_add]
  congr 1
  apply Subtype.ext
  exact (hasse X la G.w β).map_add _ _
def rDh (β : Idx D j G.N →₀ ℕ) : ↥(HK X la G.w wF) →+ SectionSheafQuotient X la G.w wF :=
  AddMonoidHom.mk' (rD G la β) (rD_add G la β)
end
section
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
def GoodP (T : ℕ) (m : PtsG G la → ℕ) (x : ↥(HK X la G.w wF)) : Prop :=
  ∀ β : Idx D j G.N →₀ ℕ, (β.sum fun _ n => n) ≤ a0 D j T - 1 →
    ∀ ζ, ((-(m ζ : ℤ) : ℤ) : WithTop ℤ) ≤ Q.ordA ζ (rD G la β x)
variable {Q}
end
end PI.PoleLengthCount


