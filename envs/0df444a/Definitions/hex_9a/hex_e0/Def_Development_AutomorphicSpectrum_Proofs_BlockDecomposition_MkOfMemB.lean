-- Prove2me | Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:02.305919+00:00
-- url     : https://prove2.me/theorems/9ae042e2-e097-4216-bf58-6956368c7121
-- title:
--   Mk Of Mem B
-- statement:
--   Definitions and structural lemmas for Mk Of Mem B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MkOfMemB.lean

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
namespace GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
theorem mem_B_of_mk {L : Cx.{1} W} {n : ℕ} (z : L.Z n) (hz : (Submodule.Quotient.mk z : L.H n) = 0) :
    z.1 ∈ L.B n :=
  (Submodule.Quotient.mk_eq_zero ((L.B n).submoduleOf (L.Z n))).1 hz
theorem mk_of_mem_B {L : Cx.{1} W} {n : ℕ} (z : L.Z n) (h : z.1 ∈ L.B n) :
    (Submodule.Quotient.mk z : L.H n) = 0 :=
  (Submodule.Quotient.mk_eq_zero ((L.B n).submoduleOf (L.Z n))).2 h
theorem d_of_B {L : Cx.{1} W} {n : ℕ} {x : L.X n} (h : x ∈ L.B n) : L.d n x = 0 := by
  cases n with
  | zero =>
    have e : x = 0 := h
    rw [e, map_zero]
  | succ n =>
    obtain ⟨y, rfl⟩ := h
    exact L.dd n y
def Ses {A B C : Cx.{1} W} (f : Cx.Hom A B (RingHom.id W)) (g : Cx.Hom B C (RingHom.id W)) : Prop :=
  (∀ i, Function.Injective (f.f i)) ∧ (∀ i, Function.Surjective (g.f i)) ∧
    ∀ i x, g.f i x = 0 ↔ ∃ y, f.f i y = x
section Conn
variable {A B C : Cx.{1} W} {f : Cx.Hom A B (RingHom.id W)} {g : Cx.Hom B C (RingHom.id W)}
theorem lift_B (hS : Ses f g) {n : ℕ} {z : C.X n} (h : z ∈ C.B n) : ∃ b ∈ B.B n, g.f n b = z := by
  cases n with
  | zero =>
    have e : z = 0 := h
    exact ⟨0, Submodule.zero_mem _, by rw [e, map_zero]⟩
  | succ n =>
    obtain ⟨c, rfl⟩ := h
    obtain ⟨b, rfl⟩ := hS.2.1 n c
    exact ⟨B.d n b, ⟨b, rfl⟩, (g.comm n b).symm⟩
def Rel (f : Cx.Hom A B (RingHom.id W)) (g : Cx.Hom B C (RingHom.id W)) (j : ℕ) (x : C.H j) (v : A.H (j + 1)) : Prop :=
  ∃ (z : C.Z j) (β : B.X j) (w : A.Z (j + 1)), Submodule.Quotient.mk z = x ∧ Submodule.Quotient.mk w = v ∧
    g.f j β = z.1 ∧ f.f (j + 1) w.1 = B.d j β
theorem rel_total (hS : Ses f g) (j : ℕ) (x : C.H j) : ∃ v, Rel f g j x v := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨β, hβ⟩ := hS.2.1 j z.1
  have h0 : g.f (j + 1) (B.d j β) = 0 := by
    rw [← g.comm, hβ]
    exact z.2
  obtain ⟨w, hw⟩ := (hS.2.2 (j + 1) _).1 h0
  have hd : A.d (j + 1) w = 0 := by
    apply hS.1 (j + 2)
    rw [← f.comm, hw, B.dd, map_zero]
  exact ⟨_, z, β, ⟨w, hd⟩, rfl, rfl, hβ, hw⟩
theorem rel_add {j : ℕ} {x x' : C.H j} {v v' : A.H (j + 1)} (h : Rel f g j x v) (h' : Rel f g j x' v') :
    Rel f g j (x + x') (v + v') := by
  obtain ⟨z, β, w, rfl, rfl, h1, h2⟩ := h
  obtain ⟨z', β', w', rfl, rfl, h1', h2'⟩ := h'
  refine ⟨z + z', β + β', w + w', rfl, rfl, ?_, ?_⟩
  · rw [map_add, h1, h1']; rfl
  · change f.f (j + 1) (w.1 + w'.1) = _
    rw [map_add, map_add, h2, h2']
theorem rel_smul {j : ℕ} (s : W) {x : C.H j} {v : A.H (j + 1)} (h : Rel f g j x v) :
    Rel f g j (s • x) (s • v) := by
  obtain ⟨z, β, w, rfl, rfl, h1, h2⟩ := h
  refine ⟨s • z, s • β, s • w, rfl, rfl, ?_, ?_⟩
  · rw [map_smul, h1]; rfl
  · change f.f (j + 1) (s • w.1) = _
    simp only [map_smul, h2, RingHom.id_apply]
theorem rel_zero (hS : Ses f g) {j : ℕ} {v : A.H (j + 1)} (h : Rel f g j 0 v) : v = 0 := by
  obtain ⟨z, β, w, hz, rfl, h1, h2⟩ := h
  obtain ⟨b, hbB, hb⟩ := lift_B hS (mem_B_of_mk z hz)
  have h0 : g.f j (β - b) = 0 := by rw [map_sub, h1, hb, sub_self]
  obtain ⟨a, ha⟩ := (hS.2.2 j _).1 h0
  have e : w.1 = A.d j a := by
    apply hS.1 (j + 1)
    rw [h2, ← f.comm, ha, map_sub, d_of_B hbB, sub_zero]
  exact mk_of_mem_B w ⟨a, e.symm⟩
theorem rel_unique (hS : Ses f g) {j : ℕ} {x : C.H j} {v v' : A.H (j + 1)} (h : Rel f g j x v)
    (h' : Rel f g j x v') : v = v' := by
  have h2 := rel_add h (rel_smul (-1) h')
  rw [neg_one_smul, neg_one_smul, add_neg_cancel] at h2
  exact add_neg_eq_zero.1 (rel_zero hS h2)
def cn (hS : Ses f g) (j : ℕ) : C.H j →ₗ[W] A.H (j + 1) where
  toFun x := Classical.choose (rel_total hS j x)
  map_add' x y := rel_unique hS (Classical.choose_spec (rel_total hS j (x + y)))
    (rel_add (Classical.choose_spec (rel_total hS j x)) (Classical.choose_spec (rel_total hS j y)))
  map_smul' s x := rel_unique hS (Classical.choose_spec (rel_total hS j (s • x)))
    (rel_smul s (Classical.choose_spec (rel_total hS j x)))
end Conn
def mulc (l : ℕ) (K : Cx.{1} W) {a c : ℕ} (h : a ≤ c) (hk : ∀ i (x : K.X i), ((l : W) ^ c) • x = 0) :
    Cx.Hom (quo l K a) K (RingHom.id W) where
  f i := Submodule.liftQ _ (((l : W) ^ (c - a)) • LinearMap.id) (by
    rintro _ ⟨y, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_add,
      Nat.sub_add_cancel h, hk])
  comm i x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (K.d i).map_smul _ x
end GlobalTheory.CompanionTheory.TowFlat
end


