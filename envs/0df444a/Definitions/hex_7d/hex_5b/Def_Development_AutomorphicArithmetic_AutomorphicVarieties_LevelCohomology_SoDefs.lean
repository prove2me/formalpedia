-- Prove2me | Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:40:56.203856+00:00
-- url     : https://prove2.me/theorems/7d5bfc20-8363-52e6-975a-8c688f049453
-- title:
--   So Defs
-- statement:
--   Definitions and structural lemmas for So Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoDefs.lean

import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_be.hex_86.Thm_GlobalTheory_Published_PoitouTateDuality_odd
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.Base
namespace UpperTheory.V.X
section Dat
variable {k Ω : Type} [Field k] [NumberField k] [Field Ω] [Algebra k Ω] (l : ℕ) [Fact l.Prime]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O]
structure SoDat (S : Finset (HeightOneSpectrum (𝓞 k))) (e : ℕ) (ψ : G k Ω →* Oˣ)
    (Θ : GS Ω (S : Set (HeightOneSpectrum (𝓞 k))) →* Oˣ) : Prop where
  odd : l ≠ 2 ∨ IsTotallyComplex k
  above : ContainsAbove S l
  e_pos : 1 ≤ e
  opn : IsOpen (ψ.ker : Set (G k Ω))
  lift : Θ.comp (toGS Ω _) = Chr.Psi l (e + 1) ψ
def locSum (e : ℕ) (ψ : G k Ω →* Oˣ) (S : Finset (HeightOneSpectrum (𝓞 k))) (A : S → ValuationSubring Ω) : ℕ∞ :=
  ∑ v : S, Chr.h0 l e ψ (Dec (F := k) (A v))
end Dat
section Lev
variable {O : Type} [CommRing O]
def Lev (a : O) : Type := O ⧸ Ideal.span {a}
instance (a : O) : AddCommGroup (Lev a) := inferInstanceAs (AddCommGroup (O ⧸ Ideal.span {a}))
instance (a : O) : Module O (Lev a) := inferInstanceAs (Module O (O ⧸ Ideal.span {a}))
instance (a : O) : TopologicalSpace (Lev a) := ⊥
instance (a : O) : DiscreteTopology (Lev a) := ⟨rfl⟩
def Lev.mk (a : O) : O →ₗ[O] Lev a := (Ideal.span {a} : Submodule O O).mkQ
variable {Γ M : Type} [Group Γ] [AddCommGroup M] [Module O M]
structure IsLev (a : O) (θ : Γ →* Oˣ) (ρ : Representation O Γ M) : Prop where
  ne : a ≠ 0
  cyc : Nonempty (M ≃ₗ[O] (O ⧸ Ideal.span {a}))
  act : ∀ g m, ρ g m = (θ g : O) • m
theorem IsLev.comp {a : O} {θ : Γ →* Oˣ} {ρ : Representation O Γ M} (h : IsLev a θ ρ) {D : Type} [Group D] (φ : D →* Γ) :
    IsLev a (θ.comp φ) (ρ.comp φ : Representation O D M) := ⟨h.ne, h.cyc, fun g m => h.act (φ g) m⟩
def Coc (θ : Γ →* Oˣ) (z : Γ → O) : Prop := ∀ g h, z (g * h) = z g + (θ g : O) * z h
def CobOn (θ : Γ →* Oˣ) (z : Γ → O) (D : Subgroup Γ) : Prop :=
  ∃ a : O, a ≠ 0 ∧ ∃ m : O, ∀ g ∈ D, a * z g = (θ g : O) * m - m
end Lev
section Add
variable {R R' Γ N W : Type} [CommRing R] [CommRing R'] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [AddCommGroup W] [Module R' W] [TopologicalSpace W] [DiscreteTopology W]
  (τ : Representation R Γ N) (σ : Representation R' Γ W) (ι : N →+ W) (h : ∀ g n, ι (τ g n) = σ g (ι n))
def cocycleMapOfEquivariant : Z1 τ →+ Z1 σ where
  toFun z := ⟨fun g => ι (z.1 g), continuous_of_discreteTopology.comp z.2.1, fun g g' => by
    simp only [z.2.2 g g', map_add, h]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero ι)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add ι _ _)
def h1MapOfAdditive : H1 τ →+ H1 σ :=
  QuotientAddGroup.map ((B1 τ).comap (Z1 τ).subtype).toAddSubgroup ((B1 σ).comap (Z1 σ).subtype).toAddSubgroup
    (cocycleMapOfEquivariant τ σ ι h) fun z hz => by
      obtain ⟨m, hm⟩ := (mem_coboundaries1 τ _).1 hz
      exact (mem_coboundaries1 σ _).2 ⟨ι m, fun g => (congrArg ι (hm g)).trans (by rw [map_sub, h])⟩
end Add
end UpperTheory.V.X
end


