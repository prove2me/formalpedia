-- Prove2me | Definitions.hex_be.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSSModRepLatRepIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:48:22.359487+00:00
-- url     : https://prove2.me/theorems/be704dcb-3cee-501e-956f-7fc183117b5a
-- title:
--   Same SSMod Rep Lat Rep Iff
-- statement:
--   Definitions and structural lemmas for Same SSMod Rep Lat Rep Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameSSModRepLatRepIff.lean

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
import Definitions.hex_80.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentationsStatement
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
noncomputable section
namespace GlobalTheory.RedCharpoly
section Transfer
variable {A B M M₁ : Type} [Ring A] [Ring B] [AddCommGroup M] [Module A M] [AddCommGroup M₁] [Module B M₁]
def subIso (e : M ≃+ M₁) (h1 : ∀ a : A, ∃ b : B, ∀ x, e (a • x) = b • e x)
    (h2 : ∀ b : B, ∃ a : A, ∀ x, e (a • x) = b • e x) : Submodule A M ≃o Submodule B M₁ where
  toFun p :=
    { carrier := {y | e.symm y ∈ p}
      add_mem' := fun {x y} hx hy => by
        change e.symm (x + y) ∈ p
        rw [map_add]; exact p.add_mem hx hy
      zero_mem' := by
        change e.symm 0 ∈ p
        rw [map_zero]; exact p.zero_mem
      smul_mem' := fun b y hy => by
        obtain ⟨a, ha⟩ := h2 b
        change e.symm (b • y) ∈ p
        have : e.symm (b • y) = a • e.symm y := by
          rw [AddEquiv.symm_apply_eq, ha, AddEquiv.apply_symm_apply]
        rw [this]; exact p.smul_mem a hy }
  invFun q :=
    { carrier := {x | e x ∈ q}
      add_mem' := fun {x y} hx hy => by
        change e (x + y) ∈ q
        rw [map_add]; exact q.add_mem hx hy
      zero_mem' := by
        change e 0 ∈ q
        rw [map_zero]; exact q.zero_mem
      smul_mem' := fun a x hx => by
        obtain ⟨b, hb⟩ := h1 a
        change e (a • x) ∈ q
        rw [hb]; exact q.smul_mem b hx }
  left_inv p := by
    ext x
    change e.symm (e x) ∈ p ↔ _
    rw [AddEquiv.symm_apply_apply]
  right_inv q := by
    ext y
    change e (e.symm y) ∈ q ↔ _
    rw [AddEquiv.apply_symm_apply]
  map_rel_iff' {p p'} := by
    constructor
    · intro h x hx
      have : e.symm (e x) ∈ p' := h (show e.symm (e x) ∈ p by rwa [AddEquiv.symm_apply_apply])
      rwa [AddEquiv.symm_apply_apply] at this
    · intro h y hy
      exact h hy
variable {N N₁ : Type} [AddCommGroup N] [Module A N] [AddCommGroup N₁] [Module B N₁]
end Transfer
section Reps
variable {O k G : Type} [CommRing O] [CommRing k] [Algebra O k] [Group G]
end Reps
section Field
variable {k G : Type} [Field k] [Group G]
end Field
section Lat
variable {G LL O V : Type} [Group G] [Field LL] [CommRing O] [IsDomain O] [Algebra O LL] [IsFractionRing O LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [FiniteDimensional LL V]
  {ρ : Representation LL G V}
end Lat
def bcRep {O G M : Type} (k : Type) [CommRing O] [CommRing k] [Algebra O k] [Group G] [AddCommGroup M] [Module O M]
    (π : Representation O G M) : Representation k G (k ⊗[O] M) :=
  (Module.End.baseChangeHom O k M).toMonoidHom.comp π
end GlobalTheory.RedCharpoly
end


