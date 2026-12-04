-- Prove2me | Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:59:16.267925+00:00
-- url     : https://prove2.me/theorems/1298691e-dcf8-5f03-ac91-bfd1b528c3c6
-- title:
--   Zl Tower Gen
-- statement:
--   Definitions and structural lemmas for Zl Tower Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZlTowerGen.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e3.hex_18.Thm_GlobalTheory_TiltAlgClosed_isAlgClosed_tilt_and_valuationRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.WeakClosed
set_option synthInstance.maxHeartbeats 400000
instance vrOCb (l : ℕ) [Fact l.Prime] : ValuationRing (OCb l) :=
  (GlobalTheory.TiltAlgClosed.isAlgClosed_tilt_and_valuationRing l).2
@[reducible] def cbValued (l : ℕ) [Fact l.Prime] :
    Valued (Cb l) (ValuationRing.ValueGroup (OCb l) (Cb l)) :=
  Valued.mk' (ValuationRing.valuation (OCb l) (Cb l))
@[reducible] def cbTop (l : ℕ) [Fact l.Prime] : TopologicalSpace (Cb l) :=
  (cbValued l).toUniformSpace.toTopologicalSpace
@[reducible] def wTop (l : ℕ) [Fact l.Prime] : TopologicalSpace (WCb l) :=
  @GlobalTheory.WeakTop.wittTop l (Cb l) (cbTop l)
variable {l : ℕ} [Fact l.Prime]
@[reducible] def zlMod {K LL : FinExt l} (T : Lt K LL) : Module ℤ_[l] ↥T.L.T :=
  Module.compHom ↥T.L.T (algebraMap ℤ_[l] ↥(OL LL))
theorem zlTower_gen {O M : Type} [CommRing O] [Algebra ℤ_[l] O] [AddCommGroup M] [Module O M] :
    letI := Module.compHom M (algebraMap ℤ_[l] O)
    IsScalarTower ℤ_[l] O M :=
  letI := Module.compHom M (algebraMap ℤ_[l] O)
  ⟨fun c a x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
theorem zlTower {K LL : FinExt l} (T : Lt K LL) :
    @IsScalarTower ℤ_[l] ↥(OL LL) ↥T.L.T _ _ (zlMod T).toSMul :=
  zlTower_gen
abbrev LatB {K LL : FinExt l} (T : Lt K LL) (d : ℕ) : Type :=
  @Module.Basis (Fin d) ℤ_[l] ↥T.L.T _ _ (zlMod T)
@[reducible] def twTop {K LL : FinExt l} (T : Lt K LL) {d : ℕ} (b : LatB T d) :
    TopologicalSpace (TW (RW LL) T) :=
  letI := zlMod T
  haveI := zlTower T
  TopologicalSpace.induced (GlobalTheory.WeakTop.coords (WCb l) ↥(OL LL) b)
    (@Pi.topologicalSpace (Fin d) (fun _ => WCb l) (fun _ => wTop l))
@[reducible] def oTop {LL : FinExt l} {e : ℕ} (bO : Module.Basis (Fin e) ℤ_[l] ↥(OL LL)) :
    TopologicalSpace ↥(OL LL) :=
  TopologicalSpace.induced bO.equivFun inferInstance
@[reducible] def aTop {K LL : FinExt l} {e : ℕ} (bO : Module.Basis (Fin e) ℤ_[l] ↥(OL LL)) :
    TopologicalSpace (AA K LL) :=
  letI := oTop bO
  @Pi.topologicalSpace _ _ fun _ => PowerSeries.WithPiTopology.instTopologicalSpace ↥(OL LL)
end GlobalTheory.WeakClosed


