-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_86804c3abece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:00:33.887722+00:00
-- url     : https://prove2.me/submissions/7c93b081-59ba-447d-9638-bf2c9decb161

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_8a.hex_4d.Thm_Formalism_MainNotions_LiftingTheory_hstr_p_mem
import Theorems.hex_7a.hex_98.Thm_P2M_Formalism_MainNotions_LiftingTheory_hstr___mem_f06a77abc5c9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) : ∀ a ∈ hstrI O n PD.p, W.φA a ∈ hstrI O n PD.p := by
  have h : hstrI O n PD.p ≤ (hstrI O n PD.p).comap (W.φA : LetA O n →+* LetA O n) := by
    conv_lhs => rw [hstrI, hstrI₀, Ideal.map_span]
    rw [Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | hx
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      have h : (W.φA : LetA O n →+* LetA O n) (hstrConst O n (PowerSeries.C ((PD.p : ℕ) : O))) =
          ((PD.p : ℕ) : LetA O n) := by
        rw [map_natCast, map_natCast, map_natCast]
      rw [h]
      exact hstr_p_mem
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [SetLike.mem_coe, Ideal.mem_comap]
      have h : (W.φA : LetA O n →+* LetA O n) (hstrConst O n PowerSeries.X) = letπ * W.q := W.φA_π
      rw [h]
      exact Ideal.mul_mem_right _ _ hstr_π_mem
  exact fun a ha => h ha
end Formalism.MainNotions.LiftingTheory
