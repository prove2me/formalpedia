-- Prove2me | Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:49:16.329472+00:00
-- url     : https://prove2.me/theorems/6ba19cf8-6379-5c2b-85a5-984577927082
-- title:
--   FStar Loc In A
-- statement:
--   Definitions and structural lemmas for FStar Loc In A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLocInA.lean

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.MainNotions.S Formalism.L2.SG.Pf.ScalarFramePf
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
section Map
variable (e : V ≃ₗ[E] V) (hiso : ∀ v w, H.h (e v) (e w) = H.h v w)
theorem locInA_osmul (o : M.L.O) (x : V) : e (o • x) = o • e x := by
  first
    | exact map_smul_of_tower e o x
    | exact e.map_smul (o : E) x
def eO : V →ₗ[M.L.O] V where
  toFun := e
  map_add' := e.map_add
  map_smul' o x := locInA_osmul e o x
theorem locInA_span_mem {ι : Type} (v w : ι → V) (h : ∀ i, e (v i) = w i) {x : V}
    (hx : x ∈ Submodule.span E (Set.range v)) : e x ∈ Submodule.span E (Set.range w) := by
  have key : Submodule.span E (Set.range v) ≤
      (Submodule.span E (Set.range w)).comap (e : V →ₗ[E] V) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show e (v i) ∈ Submodule.span E (Set.range w)
    rw [h i]
    exact Submodule.subset_span ⟨i, rfl⟩
  exact key hx
variable {abelian₂ Lam' : Submodule M.L.O V} (hL : ∀ x, x ∈ Lam' ↔ e.symm x ∈ abelian₂)
include hL
include hiso
end Map
section Move
variable (e : V ≃ₗ[E] V) (hiso : ∀ v w, H.h (e v) (e w) = H.h v w)
variable {r : ℕ} (t₁ : Loc.Term V M r) {f₂' f₃' : Fin (r + 1) → V} (hf : ∀ a, e (t₁.f a) = t₁.f a)
  (hf' : ∀ b, e (f₂' b) = f₃' b) (hX : ∀ v ∈ H.perp (H.X t₁.f), e v - v ∈ H.X t₁.f)
include hiso
include hf' in
theorem locInA_fs' (b : Fin (r + 1)) : e.symm (f₃' b) = f₂' b := by
  rw [← hf' b]
  exact e.symm_apply_apply _
include hf' in
theorem locInA_X' (x : V) (hx : x ∈ H.X f₂') : e x ∈ H.X f₃' := by
  exact locInA_span_mem e (fun a : Fin r => f₂' a.castSucc) (fun a : Fin r => f₃' a.castSucc)
    (fun a => hf' _) hx
include hf' in
theorem locInA_Xs' (x : V) (hx : x ∈ H.X f₃') : e.symm x ∈ H.X f₂' := by
  exact locInA_span_mem e.symm (fun a : Fin r => f₃' a.castSucc) (fun a : Fin r => f₂' a.castSucc)
    (fun a => locInA_fs' H e hiso hf' _) hx
abbrev qE : H.Wb f₂' ≃ₗ[E] H.Wb f₃' :=
  qEquiv H e hiso (H.X f₂') (H.X f₃') (locInA_X' H e hiso hf') (locInA_Xs' H e hiso hf')
end Move
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA


