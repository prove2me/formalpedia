-- Prove2me | Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:30.956565+00:00
-- url     : https://prove2.me/theorems/dc76c820-b781-4e0d-9f5a-fe4fe2c7b15d
-- title:
--   Act Eq Zero Of QK
-- statement:
--   Definitions and structural lemmas for Act Eq Zero Of QK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
def resA (O : Type) [CommRing O] {X : Type} (S : Set X) : (X → O) →ₐ[O] (S → O) :=
  Pi.algHom O (fun _ : S => O) fun y => Pi.evalAlgHom O (fun _ : X => O) y.1
def cutT : Subalgebra O (S → O) := T.map (resA O S)
def resT : T →ₐ[O] cutT T S := ((resA O S).comp T.val).codRestrict (cutT T S) fun f => ⟨f.1, f.2, rfl⟩
omit [IsDomain O] in
theorem resT_apply (f : T) (y : S) : ((resT T S f : cutT T S) : S → O) y = (f : X → O) y.1 := rfl
omit [IsDomain O] in
theorem resT_surj : Function.Surjective (resT T S) := by
  rintro ⟨_, f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩
def outM : Submodule O M := ⨅ f : {f : T // ∀ y, y ∉ S → (f : X → O) y = 0}, LinearMap.ker (act f.1)
omit [IsDomain O] in
theorem mem_outM {m : M} : m ∈ outM T act S ↔ ∀ f : T, (∀ y, y ∉ S → (f : X → O) y = 0) → act f m = 0 := by
  simp [outM, Submodule.mem_iInf]
abbrev cutM : Type := M ⧸ outM T act S
omit [IsDomain O] in
theorem comm_stable (β : Module.End O M) (h : ∀ f : T, β * act f = act f * β) : outM T act S ≤ (outM T act S).comap β := by
  intro m hm
  rw [Submodule.mem_comap, mem_outM]
  intro f hf
  have := congrArg (fun e : Module.End O M => e m) (h f)
  simp only [Module.End.mul_apply] at this
  rw [← this, (mem_outM T act S).1 hm f hf, map_zero]
def desc (β : Module.End O M) (h : ∀ f : T, β * act f = act f * β) : Module.End O (cutM T act S) :=
  (outM T act S).mapQ (outM T act S) β (comm_stable T act S β h)
omit [IsDomain O] in
theorem desc_mk (β : Module.End O M) (h : ∀ f : T, β * act f = act f * β) (m : M) :
    desc T act S β h ((outM T act S).mkQ m) = (outM T act S).mkQ (β m) := rfl
omit [IsDomain O] in
theorem act_comm (g f : T) : act g * act f = act f * act g := by rw [← map_mul, mul_comm, map_mul]
omit [IsDomain O] in
theorem desc_congr {f g : T} (e : resT T S f = resT T S g) :
    desc T act S (act f) (act_comm T act f) = desc T act S (act g) (act_comm T act g) := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨m, rfl⟩ := (outM T act S).mkQ_surjective u
  rw [desc_mk, desc_mk, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_outM]
  intro k hk
  have z : k * (f - g) = 0 := by
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ S
    · have := congrArg (fun t : cutT T S => (t : S → O) ⟨y, hy⟩) e
      simp only [resT_apply] at this
      simp [this]
    · simp [hk y hy]
  rw [← LinearMap.sub_apply, ← map_sub, ← Module.End.mul_apply, ← map_mul, z, map_zero, LinearMap.zero_apply]
def cutAct : cutT T S →ₐ[O] Module.End O (cutM T act S) :=
  have key : ∀ (b : cutT T S) (f : T), resT T S f = b → ∀ m,
      desc T act S (act (Function.surjInv (resT_surj T S) b)) (act_comm T act _) ((outM T act S).mkQ m) =
        (outM T act S).mkQ (act f m) := fun b f e m => by
    rw [desc_congr T act S ((Function.surjInv_eq (resT_surj T S) b).trans e.symm), desc_mk]
  { toFun := fun b => desc T act S (act (Function.surjInv (resT_surj T S) b)) (act_comm T act _)
    map_one' := LinearMap.ext fun u => by
      obtain ⟨m, rfl⟩ := (outM T act S).mkQ_surjective u
      rw [key 1 1 (map_one _), map_one]; rfl
    map_mul' := fun a b => LinearMap.ext fun u => by
      obtain ⟨m, rfl⟩ := (outM T act S).mkQ_surjective u
      obtain ⟨f, rfl⟩ := resT_surj T S a
      obtain ⟨g, rfl⟩ := resT_surj T S b
      rw [key _ (f * g) (map_mul _ _ _), Module.End.mul_apply, key _ g rfl, key _ f rfl, map_mul]; rfl
    map_zero' := LinearMap.ext fun u => by
      obtain ⟨m, rfl⟩ := (outM T act S).mkQ_surjective u
      rw [key 0 0 (map_zero _), map_zero]; rfl
    map_add' := fun a b => LinearMap.ext fun u => by
      obtain ⟨m, rfl⟩ := (outM T act S).mkQ_surjective u
      obtain ⟨f, rfl⟩ := resT_surj T S a
      obtain ⟨g, rfl⟩ := resT_surj T S b
      rw [key _ (f + g) (map_add _ _ _), LinearMap.add_apply, key _ g rfl, key _ f rfl, map_add, LinearMap.add_apply, map_add]
    commutes' := fun c => LinearMap.ext fun u => by
      obtain ⟨m, rfl⟩ := (outM T act S).mkQ_surjective u
      rw [key _ (algebraMap O T c) (AlgHom.commutes _ _), AlgHom.commutes, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, map_smul] }
def qK : FractionRing O ⊗[O] M →ₗ[FractionRing O] FractionRing O ⊗[O] cutM T act S :=
  (outM T act S).mkQ.baseChange (FractionRing O)
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
end UpperTheory.GalC.Alg


