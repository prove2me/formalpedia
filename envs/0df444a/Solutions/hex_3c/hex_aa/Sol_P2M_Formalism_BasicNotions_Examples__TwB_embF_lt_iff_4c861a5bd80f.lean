-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__TwB_embF_lt_iff_4c861a5bd80f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:59:18.317406+00:00
-- url     : https://prove2.me/submissions/2f7cfb17-7ca3-413c-915e-4d7f4f4dafb5

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
import Theorems.hex_88.hex_31.Thm_P2M_Formalism_BasicNotions_Examples__TwB_phiL_coe_9032425860c5
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e3.hex_c6.Thm_P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
open Formalism.BasicNotions.Examples₂.TwB
variable {l : ℕ} [hl : Fact l.Prime] {F : Type} [Field F] (LL : FinExt l) (φ : F →+* PadicAlgCl l)
  (hφ : ∀ x, φ x ∈ LL.1)
namespace Formalism.BasicNotions.Examples₂.TwB
theorem _root_.solution (x : F) : ‖φ x‖ < 1 ↔ ∃ y ∈ maximalIdeal ↥(OL LL),
    algebraMap ↥(OL LL) (FractionRing ↥(OL LL)) y = embF LL φ hφ x := by
  have key : ∀ y : ↥(OL LL), algebraMap ↥(OL LL) (FractionRing ↥(OL LL)) y = embF LL φ hφ x ↔
      (y : ↥LL.1) = phiL LL φ hφ x := by
    intro y
    show algebraMap ↥(OL LL) (FractionRing ↥(OL LL)) y =
        (FractionRing.algEquiv ↥(OL LL) ↥LL.1).symm (phiL LL φ hφ x) ↔ _
    rw [AlgEquiv.eq_symm_apply, AlgEquiv.commutes]
    rfl
  constructor
  · intro h
    have hmem : phiL LL φ hφ x ∈ OL LL := by
      rw [mem_OL, phiL_coe]
      exact h.le
    refine ⟨⟨phiL LL φ hφ x, hmem⟩, ?_, (key _).mpr rfl⟩
    rw [mem_max]
    show ‖((phiL LL φ hφ x : ↥LL.1) : PadicAlgCl l)‖ < 1
    rw [phiL_coe]
    exact h
  · rintro ⟨y, hy, hyx⟩
    rw [mem_max] at hy
    have := (key y).mp hyx
    rw [← phiL_coe LL φ hφ, ← this]
    exact hy
end Formalism.BasicNotions.Examples₂.TwB
