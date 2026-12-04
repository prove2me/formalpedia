-- Prove2me | Definitions.hex_b8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducibleComp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducibleComp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:55:00.434074+00:00
-- url     : https://prove2.me/theorems/b88c093e-98b3-5b52-a5d5-8ad9699dd88a
-- title:
--   Is Irreducible Comp
-- statement:
--   Definitions and structural lemmas for Is Irreducible Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrreducibleComp.lean

import Mathlib
import Definitions.hex_45.hex_c7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsDataDualGL_f447bb131475bfa6
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_ee.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlace
import Definitions.hex_85.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCosocleComp
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalInvTransposeStatement
import Definitions.hex_93.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistInvTransposeDetCharStatement
import Definitions.hex_0f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContragredientEqInvTransposeClassStatement
import Theorems.hex_2f.hex_66.Thm_GlobalTheory_CosocleComp_isIrreducible_comp
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_GelfandKazhdan_continuous_invTranspose
import Theorems.hex_4b.hex_8c.Thm_GlobalTheory_GelfandKazhdan_invTranspose_invTranspose
import Theorems.hex_f4.hex_d9.Thm_GlobalTheory_GelfandKazhdan_isIrreducible_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_1a.hex_a7.Thm_GlobalTheory_TypeTame_continuous_invTranspose
import Theorems.hex_3e.hex_6d.Thm_GlobalTheory_TypeTame_invTranspose_invTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult
noncomputable section
namespace GlobalTheory.DualityMap
open GlobalTheory.TypeTame
section Comp
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def compEquiv {π : Representation ℂ G V} {σ : Representation ℂ G W} (φ : π.Equiv σ) (s : H →* G) :
    Representation.Equiv (π.comp s : Representation ℂ H V) (σ.comp s : Representation ℂ H W) :=
  Representation.Equiv.mk φ.toLinearEquiv fun g => φ.toIntertwiningMap.isIntertwining' (s g)
end Comp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in

theorem isSmooth_comp {n : ℕ} {π : Representation ℂ (GL (Fin n) k) V} (h : IsSmooth π) :
    IsSmooth (π.comp (invTranspose n) : Representation ℂ (GL (Fin n) k) V) :=
  fun v => (h v).preimage (continuous_invTranspose n)
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in

theorem isIrreducible_comp {n : ℕ} {π : Representation ℂ (GL (Fin n) k) V} (h : π.IsIrreducible) :
    Representation.IsIrreducible (π.comp (invTranspose n) : Representation ℂ (GL (Fin n) k) V) :=
  GlobalTheory.CosocleComp.isIrreducible_comp (fun g => ⟨_, invTranspose_invTranspose n g⟩) h
def dual (x : IrrGL k) : IrrGL k :=
  IrrGL.of (x.rep.comp (invTranspose x.1)) (isSmooth_comp x.2.rep.smooth) (isIrreducible_comp x.2.rep.irr)
end GlobalTheory.DualityMap


