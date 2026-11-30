-- Prove2me | Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:09:28.295081+00:00
-- url     : https://prove2.me/theorems/0acc3eda-8cfc-517b-a342-80e4471aae8c
-- title:
--   Twpdiv Hopf
-- statement:
--   Definitions and structural lemmas for Twpdiv Hopf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpdivHopf.lean

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT


set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.PDiv Coalgebra Bialgebra WithConv
section Sep
variable {R : Type} [CommRing R] {M N P M' N' : Type} [CommRing M] [Algebra R M] [CommRing N] [Algebra R N]
  [CommRing P] [Algebra R P] [CommRing M'] [Algebra R M'] [CommRing N'] [Algebra R N']
def pair (x : M →ₐ[R] R) (y : N →ₐ[R] R) : M ⊗[R] N →ₐ[R] R :=
  Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)
@[simp] theorem pair_tmul (x : M →ₐ[R] R) (y : N →ₐ[R] R) (a : M) (b : N) : pair x y (a ⊗ₜ b) = x a * y b := rfl
theorem pair_map (x : M →ₐ[R] R) (y : N →ₐ[R] R) (f : M' →ₐ[R] M) (g : N' →ₐ[R] N) (z : M' ⊗[R] N') :
    pair x y (Algebra.TensorProduct.map f g z) = pair (x.comp f) (y.comp g) z := by
  induction z <;> simp_all
theorem pair_assoc (x : M →ₐ[R] R) (y : N →ₐ[R] R) (w : P →ₐ[R] R) (z : (M ⊗[R] N) ⊗[R] P) :
    pair x (pair y w) (Algebra.TensorProduct.assoc R R R M N P z) = pair (pair x y) w z := by
  have : (pair x (pair y w)).comp (Algebra.TensorProduct.assoc R R R M N P).toAlgHom = pair (pair x y) w := by
    ext <;> simp [Algebra.TensorProduct.one_def]
  exact DFunLike.congr_fun this z
theorem pair_comm (x : M →ₐ[R] R) (y : N →ₐ[R] R) (z : N ⊗[R] M) :
    pair x y (TensorProduct.comm R N M z) = pair y x z := by
  induction z <;> simp_all [mul_comm]
theorem comp_lift (x : M →ₐ[R] R) (f : N →ₐ[R] M) (g : P →ₐ[R] M) (h) (z : N ⊗[R] P) :
    x (Algebra.TensorProduct.lift f g h z) = pair (x.comp f) (x.comp g) z := by
  induction z <;> simp_all
def Sep {S : Type} (ev : S → (M →ₐ[R] R)) : Prop := ∀ a b : M, (∀ s, ev s a = ev s b) → a = b
theorem Sep.pair {S S' : Type} [Finite S'] [Module.Flat R M] {ev : S → (M →ₐ[R] R)} {ev' : S' → (N →ₐ[R] R)}
    (h : Sep ev) (h' : Sep ev') : Sep (fun z : S × S' => pair (ev z.1) (ev' z.2)) := by
  classical
  have := Fintype.ofFinite S'
  intro a b hab
  let i : N →ₗ[R] (S' → R) := LinearMap.pi fun t => (ev' t).toLinearMap
  have hi : Function.Injective i := fun u v huv => h' u v fun t => congrFun huv t
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := M) i hi
  apply (TensorProduct.piScalarRight R R M S').injective
  funext t
  refine h _ _ fun s => ?_
  have key : ∀ z : M ⊗[R] N, ev s (TensorProduct.piScalarRight R R M S' (i.lTensor M z) t) =
      Twpdiv.pair (ev s) (ev' t) z := by
    intro z
    induction z with
    | zero => simp
    | tmul u v => simp [i, mul_comm]
    | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]
  rw [key, key]
  exact hab (s, t)
end Sep
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] {A : Subalgebra R (T → R)}
def Ord (_ : IsHopfOrder A) : Type := A
namespace Ord
variable (h : IsHopfOrder A)
instance : CommRing (Ord h) := inferInstanceAs (CommRing A)
instance : Algebra R (Ord h) := inferInstanceAs (Algebra R A)
instance : Module.Finite R (Ord h) := h.finite
instance : Module.Projective R (Ord h) := h.projective
def equiv : Ord h ≃ₐ[R] A := AlgEquiv.refl
def ev (t : T) : Ord h →ₐ[R] R := (evalAt A t).comp (equiv h).toAlgHom
theorem sep : Sep (ev h) := fun _ _ hab => (equiv h).injective (Subtype.ext (funext hab))
def liftTo {B : Type} [CommRing B] [Algebra R B] {S : Type} (e : S → (B →ₐ[R] R)) (he : Sep e)
    {B' : Type} [CommRing B'] [Algebra R B'] (e' : S → (B' →ₐ[R] R)) (H : ∀ f, ∃ g, ∀ s, e s g = e' s f) :
    B' →ₐ[R] B where
  toFun f := (H f).choose
  map_one' := he _ _ fun s => by rw [(H _).choose_spec, map_one, map_one]
  map_mul' a b := he _ _ fun s => by
    rw [map_mul, (H a).choose_spec, (H b).choose_spec, (H _).choose_spec, map_mul]
  map_zero' := he _ _ fun s => by rw [(H _).choose_spec, map_zero, map_zero]
  map_add' a b := he _ _ fun s => by
    rw [map_add, (H a).choose_spec, (H b).choose_spec, (H _).choose_spec, map_add]
  commutes' _ := he _ _ fun s => by rw [(H _).choose_spec, AlgHom.commutes, AlgHom.commutes]
theorem ev_liftTo {B : Type} [CommRing B] [Algebra R B] {S : Type} (e : S → (B →ₐ[R] R)) (he : Sep e)
    {B' : Type} [CommRing B'] [Algebra R B'] (e' : S → (B' →ₐ[R] R)) (H : ∀ f, ∃ g, ∀ s, e s g = e' s f)
    (s : S) : (e s).comp (liftTo e he e' H) = e' s := AlgHom.ext fun f => (H f).choose_spec s
theorem exists_of_mem_prodSpan {g : T × T → R} (hg : g ∈ prodSpan A) :
    ∃ z : Ord h ⊗[R] Ord h, ∀ s : T × T, pair (ev h s.1) (ev h s.2) z = g s := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    exact ⟨(equiv h).symm ⟨a, ha⟩ ⊗ₜ (equiv h).symm ⟨b, hb⟩, fun s => rfl⟩
  | zero => exact ⟨0, fun s => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨a + b, fun s => by simp [ha, hb]⟩
  | smul c u _ hu =>
    obtain ⟨a, ha⟩ := hu
    exact ⟨c • a, fun s => by simp [ha]⟩
def anti : Ord h →ₐ[R] Ord h :=
  liftTo (ev h) (sep h) (fun t => ev h t⁻¹) fun f => ⟨(equiv h).symm ⟨_, h.inv _ (equiv h f).2⟩, fun _ => rfl⟩
theorem ev_anti (t : T) : (ev h t).comp (anti h) = ev h t⁻¹ := ev_liftTo _ _ _ _ t
variable [Finite T]
theorem sep₂ : Sep (fun z : T × T => pair (ev h z.1) (ev h z.2)) := (sep h).pair (sep h)
def delta : Ord h →ₐ[R] Ord h ⊗[R] Ord h :=
  liftTo _ (sep₂ h) (fun z => ev h (z.1 * z.2)) fun f => exists_of_mem_prodSpan h (h.comul _ (equiv h f).2)
theorem pair_comp_delta (s t : T) : (pair (ev h s) (ev h t)).comp (delta h) = ev h (s * t) :=
  ev_liftTo _ (sep₂ h) _ _ (s, t)
theorem pair_delta (s t : T) (f : Ord h) : pair (ev h s) (ev h t) (delta h f) = ev h (s * t) f :=
  DFunLike.congr_fun (pair_comp_delta h s t) f
theorem sep_id : Sep (fun _ : Unit => AlgHom.id R R) := fun _ _ h => h ()
instance : Bialgebra R (Ord h) :=
  Bialgebra.ofAlgHom (delta h) (ev h 1)
    (AlgHom.ext fun f => (sep h).pair (sep₂ h) _ _ fun z => by
      refine (pair_assoc _ _ _ (Algebra.TensorProduct.map (delta h) (AlgHom.id R _) (delta h f))).trans ?_
      simp only [AlgHom.comp_apply, pair_map, pair_comp_delta, AlgHom.comp_id, pair_delta, mul_assoc])
    (AlgHom.ext fun f => sep_id.pair (sep h) _ _ fun z => by
      simp [pair_map, pair_delta])
    (AlgHom.ext fun f => (sep h).pair sep_id _ _ fun z => by
      simp [pair_map, pair_delta])
theorem comul_eq (f : Ord h) : comul (R := R) f = delta h f := rfl
theorem counit_eq (f : Ord h) : counit (R := R) f = ev h 1 f := rfl
instance : HopfAlgebra R (Ord h) :=
  HopfAlgebra.ofAlgHom (anti h)
    (AlgHom.ext fun f => sep h _ _ fun t => by
      refine (comp_lift (ev h t) (anti h) (AlgHom.id R _) (fun _ _ => Commute.all _ _) (delta h f)).trans ?_
      simp [ev_anti, comul_eq, counit_eq, pair_delta, Algebra.ofId_apply])
    (AlgHom.ext fun f => sep h _ _ fun t => by
      refine (comp_lift (ev h t) (AlgHom.id R _) (anti h) (fun _ _ => Commute.all _ _) (delta h f)).trans ?_
      simp [ev_anti, comul_eq, counit_eq, pair_delta, Algebra.ofId_apply])
instance : IsCocomm R (Ord h) :=
  ⟨LinearMap.ext fun f => sep₂ h _ _ fun z => by
    simp [pair_comm, comul_eq, pair_delta, mul_comm]⟩
def evHom : T →* WithConv (Ord h →ₐ[R] R) where
  toFun t := toConv (ev h t)
  map_one' := by ext f; simp [counit_eq]
  map_mul' s t := by
    ext f
    rw [AlgHom.convMul_apply]
    exact (pair_delta h s t f).symm
def comap {T' : Type} [CommGroup T'] [Finite T'] {A' : Subalgebra R (T' → R)} (h' : IsHopfOrder A') (ι : T →* T')
    (H : ∀ f ∈ A', (fun t => f (ι t)) ∈ A) : Ord h' →ₐc[R] Ord h :=
  let φ : Ord h' →ₐ[R] Ord h := liftTo (ev h) (sep h) (fun t => ev h' (ι t)) fun f =>
    ⟨(equiv h).symm ⟨_, H _ (equiv h' f).2⟩, fun _ => rfl⟩
  have hφ : ∀ t, (ev h t).comp φ = ev h' (ι t) := ev_liftTo _ _ _ _
  have hφ' : ∀ t f, ev h t (φ f) = ev h' (ι t) f := fun t f => DFunLike.congr_fun (hφ t) f
  BialgHom.ofAlgHom φ (AlgHom.ext fun f => by simp [counit_eq, hφ'])
    (AlgHom.ext fun f => sep₂ h _ _ fun z => by simp [pair_map, comul_eq, hφ, hφ', pair_delta])
end Ord
end PositivityTheory.HtPt.Twpdiv


