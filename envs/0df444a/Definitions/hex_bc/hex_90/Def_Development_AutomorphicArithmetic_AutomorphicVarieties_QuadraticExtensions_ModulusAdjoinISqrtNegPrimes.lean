-- Prove2me | Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:15:31.305137+00:00
-- url     : https://prove2.me/theorems/bc90dc37-e860-514e-9753-9680709764cc
-- title:
--   Modulus Adjoin ISqrt Neg Primes
-- statement:
--   Definitions and structural lemmas for Modulus Adjoin ISqrt Neg Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/ModulusAdjoinISqrtNegPrimes.lean

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_14.hex_a3.Thm_UpperTheory_V_IsConjOm_cyc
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


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open scoped Pointwise
namespace UpperTheory.V
namespace AbF
instance (A : AbF) : NeZero A.m := ⟨A.pos.ne'⟩
def sup (A B : AbF) : AbF :=
  ⟨A.m * B.m, Nat.mul_pos A.pos B.pos,
    A.H.comap (ZMod.unitsMap (dvd_mul_right _ _)) ⊓ B.H.comap (ZMod.unitsMap (dvd_mul_left _ _))⟩
def quad (p : ℕ) : AbF := ⟨max p 1, by omega, (powMonoidHom 2 : (ZMod (max p 1))ˣ →* _).range⟩
end AbF
namespace Two
def withI (M : AbF) : AbF := M.sup (AbF.cyc 4)
def base2 (M : AbF) (q d : ℕ) : AbF := ((withI M).sup (AbF.quad q)).sup (AbF.quad d)
def CardLe (P : Type) (n : ℕ) : Prop := Finite P ∧ Nat.card P ≤ n
def CharOff {Γ : Type} [Group Γ] [TopologicalSpace Γ] (U : Subgroup Γ) (S : Set Γ) (l : ℕ) :
    Submodule (ZMod l) (U → ZMod l) where
  carrier := {φ | IsLocallyConstant φ ∧ (∀ a b, φ (a * b) = φ a + φ b) ∧ ∀ u : U, u.1 ∈ S → φ u = 0}
  zero_mem' := ⟨IsLocallyConstant.const _, by simp, by simp⟩
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, fun x y => by simp only [Pi.add_apply, ha.2.1, hb.2.1]; abel,
    fun u h => by simp [ha.2.2 u h, hb.2.2 u h]⟩
  smul_mem' c a ha := ⟨ha.1.comp (c • ·), fun x y => by simp [ha.2.1, mul_add], fun u h => by simp [ha.2.2 u h]⟩
section
variable (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
def ineOff (N : ℕ) : Set (G F Ω) := {g | ∃ A : ValuationSubring Ω, ¬ A.valuation (N : Ω) < 1 ∧ g ∈ Ine (F := F) A}
variable {F Ω}
def XRk (l N : ℕ) (U : Subgroup (G F Ω)) (r : ℕ) : Prop := CardLe (XDual N U (ZMod l) (ZMod l)) (l ^ r)
def OrbLe (V : Subgroup (G F Ω)) (p n : ℕ) : Prop :=
  ∃ T : Finset (ValuationSubring Ω), T.card ≤ n ∧ (∀ B ∈ T, B.valuation (p : Ω) < 1) ∧
    ∀ A : ValuationSubring Ω, A.valuation (p : Ω) < 1 → ∃ B ∈ T, ∃ v ∈ V, v • B = A
end
section
variable (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
theorem card_roots (m : ℕ) [NeZero m] : Nat.card (rootsOfUnity m Ω) = m := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap ℚ Ω).injective).mp inferInstance
  haveI : NeZero (m : Ω) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  exact hζ.card_rootsOfUnity
def galChar (m : ℕ) [NeZero m] : G ℚ Ω →* (ZMod m)ˣ where
  toFun g := modularCyclotomicCharacter Ω (card_roots Ω m) g.toRingEquiv
  map_one' := map_one (modularCyclotomicCharacter Ω (card_roots Ω m))
  map_mul' g h := map_mul (modularCyclotomicCharacter Ω (card_roots Ω m)) g.toRingEquiv h.toRingEquiv
def abU (A : AbF) : Subgroup (G ℚ Ω) := A.H.comap (galChar Ω A.m)
instance (A : AbF) : (abU Ω A).Normal := by unfold abU; infer_instance
end
end Two
end UpperTheory.V
end


