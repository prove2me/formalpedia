-- Prove2me | Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:39:42.219961+00:00
-- url     : https://prove2.me/theorems/510a3f14-6d74-401c-adf8-bd6b1c362fd9
-- title:
--   Meas Inf Xfer Of
-- statement:
--   Definitions and structural lemmas for Meas Inf Xfer Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/MeasInfXferOf.lean

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.Pf.MeasInfW
abbrev HI (I : AutInst) : Type := Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.HA (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) I.cm.sig I.J
def IsoStep : Prop :=
  ∀ (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I),
    ∃ E : I.Ginf ≃ₜ* HI I, ∀ s, E s = Formalism.L2.SG.Pf.MeasInf.toInfL I hb s
def NStep : Prop :=
  ∀ (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I) (r : ℕ) (e f : Fin r → Fin I.n → I.E)
    (z : Fin I.n → I.E) (T : I.F), (⟨e, f, z⟩ : Formalism.L2.SG.Sub.Frame I.E I.n r).IsStd I.cm.sig I.J T →
    ∀ s : I.Ginf, Formalism.L2.SG.Pf.MeasInf.toInfL I hb s ∈ Formalism.L2.SG.Sub.Nsub (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F)
      I.cm.sig I.J (⟨e, f, z⟩ : Formalism.L2.SG.Sub.Frame I.E I.n r) ↔ s ∈ Ninf I e z
def HStep : Prop :=
  ∀ (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I) (r : ℕ) (e f : Fin r → Fin I.n → I.E)
    (z : Fin I.n → I.E),
    ∀ s : I.Ginf, Formalism.L2.SG.Pf.MeasInf.toInfL I hb s ∈ Formalism.L2.SG.Sub.Hsub (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F)
      I.cm.sig I.J (⟨e, f, z⟩ : Formalism.L2.SG.Sub.Frame I.E I.n r) ↔
      s ∈ Hset I (Set.range e ∪ Set.range f ∪ {z})
def NClosed : Prop :=
  ∀ (I : AutInst) (r : ℕ) (e : Fin r → Fin I.n → I.E) (z : Fin I.n → I.E), IsClosed (Ninf I e z)
def HClosed : Prop := ∀ (I : AutInst) (S : Set (Fin I.n → I.E)), IsClosed (Hset I S)
section Transport
variable (I : AutInst) {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
theorem symm_mem (E : I.Ginf ≃ₜ* H) (K : Subgroup H) (y : K) :
    E.symm y ∈ K.comap E.toMulEquiv.toMonoidHom := by
  rw [Subgroup.mem_comap]; show E (E.symm y) ∈ K; rw [ContinuousMulEquiv.apply_symm_apply]; exact y.2
def resEquiv (E : I.Ginf ≃ₜ* H) (K : Subgroup H) :
    (K.comap E.toMulEquiv.toMonoidHom) ≃ₜ K where
  toFun x := ⟨E x, x.2⟩
  invFun y := ⟨E.symm y, symm_mem I E K y⟩
  left_inv x := Subtype.ext (E.symm_apply_apply x)
  right_inv y := Subtype.ext (E.apply_symm_apply y)
  continuous_toFun := (E.continuous.comp continuous_subtype_val).subtype_mk (fun x => x.2)
  continuous_invFun := (E.symm.continuous.comp continuous_subtype_val).subtype_mk (fun y => symm_mem I E K y)
end Transport
instance borelHI (I : AutInst) : BorelSpace (HI I) := ⟨rfl⟩
end Formalism.L2.SG.Pf.MeasInfW


