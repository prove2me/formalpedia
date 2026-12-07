-- Prove2me | Definitions.hex_1c.hex_e0.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinDataOf
-- name    : Development_WeilBound_ThetaLifts_SmallCones_KFinDataOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:11.942603+00:00
-- url     : https://prove2.me/theorems/1ce0c15f-7f89-56b3-9f9c-95d823078166
-- title:
--   KFin Data Of
-- statement:
--   Definitions and structural lemmas for KFin Data Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/KFinDataOf.lean

import Definitions.hex_5b.hex_30.Def_Development_WeilBound_ThetaLifts_SmallCones_KFinArch
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKCT.So
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKOwn.KPol
open scoped TensorProduct Classical Matrix
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def Lev (C U : Set (κ → Af F)) (Ψ : (κ → AF F) → ℂ) : Prop :=
  (∀ x, ∀ y ∉ C, Ψ (pt x y) = 0) ∧ ∀ x y, ∀ u ∈ U, Ψ (pt x (y + u)) = Ψ (pt x y)
def slc (P : Submodule ℂ (SInf F κ)) : Submodule ℂ ((κ → AF F) → ℂ) where
  carrier := {Ψ | ∀ y, ∃ f ∈ P, ∀ x, Ψ (pt x y) = f x}
  zero_mem' := fun _ => ⟨0, zero_mem _, fun _ => rfl⟩
  add_mem' := fun ha hb y => by
    obtain ⟨f, hf, e⟩ := ha y
    obtain ⟨f', hf', e'⟩ := hb y
    exact ⟨f + f', add_mem hf hf', fun x => by rw [Pi.add_apply, e, e', SchwartzMap.add_apply]⟩
  smul_mem' := fun c _ ha y => by
    obtain ⟨f, hf, e⟩ := ha y
    exact ⟨c • f, Submodule.smul_mem _ c hf, fun x => by rw [Pi.smul_apply, e, SchwartzMap.smul_apply]⟩
def levS (C U : Set (κ → Af F)) : Submodule ℂ ((κ → AF F) → ℂ) where
  carrier := {Ψ | Lev C U Ψ}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' := fun ha hb => ⟨fun x y hy => by rw [Pi.add_apply, ha.1 x y hy, hb.1 x y hy, add_zero],
    fun x y u hu => by rw [Pi.add_apply, Pi.add_apply, ha.2 x y u hu, hb.2 x y u hu]⟩
  smul_mem' := fun c _ ha => ⟨fun x y hy => by rw [Pi.smul_apply, ha.1 x y hy, smul_zero],
    fun x y u hu => by rw [Pi.smul_apply, Pi.smul_apply, ha.2 x y u hu]⟩
end PositivityTheory.ThKCT.So
namespace PositivityTheory.ThKCT
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKOwn.KPol So
open scoped TensorProduct Classical Matrix
end PositivityTheory.ThKCT
end


