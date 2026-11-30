-- Prove2me | Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T19:38:38.436136+00:00
-- url     : https://prove2.me/theorems/a84547e6-19dc-5bab-a887-fd6be79dc6e9
-- title:
--   HSum Right
-- statement:
--   Definitions and structural lemmas for HSum Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/HSumRight.lean

import Definitions.hex_9c.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ThetaC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_86.hex_be.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_gramC_eq
import Theorems.hex_b2.hex_85.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_unit_gramC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
section General
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end General
section Term
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
def GoodL {r : ℕ} (t : Term V M r) : Prop :=
  M.split = none ∧ Formalism.MainNotions.ThinScalesBound.FrameK H t.f t.T ∧ Formalism.MainNotions.ThinScalesBound.FrameK H t.f' t.T' ∧
    IsUnit (H.Dl t.f t.f' (r + 1)) ∧ H.Dl t.f t.f' r = 0
theorem mmfam_none (hs : M.split = none) {r : ℕ} (t : Term V M r) :
    H.MMfam t = Sum.elim t.f t.f' := by
  unfold HermSp.MMfam; rw [hs]
theorem gramH_eq {r : ℕ} {t : Term V M r} (hg : GoodL H t) :
    gramH H (H.MMfam t) = gramC (M.L.cj : E →+* E) (H.Zhat t.f t.f') (algebraMap F E t.T)
      (algebraMap F E t.T') := by
  rw [gramC_eq H _ _ _ _ hg.2.1 hg.2.2.1, mmfam_none H hg.1]
  ext i j
  rfl
theorem unit_gramH {r : ℕ} {t : Term V M r} (hg : GoodL H t) :
    IsUnit (gramH H (H.MMfam t)).det := by
  rw [gramH_eq H hg]
  exact unit_gramC H _ _ _ _ hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
theorem relSub_eq {r : ℕ} {t : Term V M r} (hg : GoodL H t) :
    relSub H t = relC M.L.O (M.L.cj : E →+* E) (H.Zhat t.f t.f') (algebraMap F E t.T)
      (algebraMap F E t.T') := by
  ext y
  show (∃ c : Ix r → M.L.O, ∀ j, (y j : E) = ∑ i, (c i : E) * gramH H (H.MMfam t) i j) ↔ _
  rw [gramH_eq H hg]
  rfl
def Psi {r : ℕ} {t : Term V M r} (hg : GoodL H t) :
    DDt H t ≃ₗ[M.L.O] DDc M.L.O (M.L.cj : E →+* E) (H.Zhat t.f t.f') (algebraMap F E t.T)
      (algebraMap F E t.T') :=
  (ddEquiv H t (unit_gramH H hg)).trans (Submodule.quotEquivOfEq _ _ (relSub_eq H hg))
end Term
end Formalism.L2.SG.LocalCountModules.LocCntCommon


