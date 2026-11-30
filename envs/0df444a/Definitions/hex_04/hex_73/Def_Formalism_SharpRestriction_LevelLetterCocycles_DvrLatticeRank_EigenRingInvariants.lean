-- Prove2me | Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:06:05.565049+00:00
-- url     : https://prove2.me/theorems/04734c08-15fd-455d-8d08-bdbce2152bfd
-- title:
--   Eigen Ring Invariants
-- statement:
--   Definitions and structural lemmas for Eigen Ring Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_d9.hex_85.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_comp
import Theorems.hex_a3.hex_3d.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_const
import Theorems.hex_96.hex_52.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace DualFramesAlt.eigenRingInvariants
open PowerSeries
noncomputable abbrev Ia {O : Type*} [CommRing O] (a : O) : Ideal (PowerSeries O) := Ideal.span {X - C a}
section Ev
variable {O : Type*} [CommRing O] [IsLocalRing O]
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
end Ev
section Dvd
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsDomain O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
end Dvd
section Order
variable {O : Type*} [CommRing O] [IsLocalRing O]
end Order
end DualFramesAlt.eigenRingInvariants
namespace DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums
variable {l : ℕ} [hl : Fact l.Prime]
section O
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O] {a ζ : O}
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
end O
end DualFramesAlt.eigenRingInvariants
namespace DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
noncomputable instance instFintypeRoots (s : ℕ) [NeZero s] : Fintype (rootsOfUnity s ℤ_[l]) := Fintype.ofFinite _
section Act
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
theorem toO_const_zero {a : PowerSeries ℤ_[l]} (ha : constantCoeff a = 0) : constantCoeff (toO a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ha, map_zero]
theorem toO_brk_const (a : ℤ_[l]) : constantCoeff (toO (brk l a)) = 0 :=
  toO_const_zero (by rw [(Classical.choose_spec (ConcreteDictionaryLemmas.brk_factor a)).1, map_mul, constantCoeff_X, zero_mul])
theorem hasSubst_brk (a : ℤ_[l]) : HasSubst (toO (brk l a)) :=
  HasSubst.of_constantCoeff_zero (toO_brk_const a)
theorem toO_subst {a : PowerSeries ℤ_[l]} (ha : constantCoeff a = 0) (f : PowerSeries ℤ_[l]) :
    toO (subst a f) = subst (toO a) (toO f) :=
  map_subst (HasSubst.of_constantCoeff_zero' ha) f
theorem subst_brk_brk (a b : ℤ_[l]) (f : PowerSeries O) :
    subst (toO (brk l b)) (subst (toO (brk l a)) f) = subst (toO (brk l (a * b))) f := by
  rw [subst_comp_subst_apply (hasSubst_brk a) (hasSubst_brk b),
    ← toO_subst (ConcreteDictionaryLemmas.brk_const b), ConcreteDictionaryLemmas.brk_comp]
theorem brk_one : brk l (1 : ℤ_[l]) = X := by
  unfold brk
  rw [← Nat.cast_one, PowerSeries.binomialSeries_nat, pow_one, add_sub_cancel_left]
theorem subst_brk_one (f : PowerSeries O) : subst (toO (brk l 1)) f = f := by
  rw [brk_one, map_X, X_subst]
noncomputable def rhoE (δ : ℤ_[l]ˣ) : PowerSeries O ≃ₐ[O] PowerSeries O :=
  AlgEquiv.ofAlgHom (substAlgHom (hasSubst_brk (O := O) (δ : ℤ_[l])))
    (substAlgHom (hasSubst_brk (O := O) ((δ⁻¹ : ℤ_[l]ˣ) : ℤ_[l])))
    (AlgHom.ext fun f => by
      simp only [AlgHom.comp_apply, coe_substAlgHom, AlgHom.id_apply]
      rw [subst_brk_brk, ← Units.val_mul, inv_mul_cancel, Units.val_one, subst_brk_one])
    (AlgHom.ext fun f => by
      simp only [AlgHom.comp_apply, coe_substAlgHom, AlgHom.id_apply]
      rw [subst_brk_brk, ← Units.val_mul, mul_inv_cancel, Units.val_one, subst_brk_one])
theorem rhoE_apply (δ : ℤ_[l]ˣ) (f : PowerSeries O) : rhoE δ f = subst (toO (brk l δ)) f := by
  exact congrFun (coe_substAlgHom (hasSubst_brk (O := O) (δ : ℤ_[l]))) f
noncomputable def rhoHom (s : ℕ) : rootsOfUnity s ℤ_[l] →* (PowerSeries O ≃ₐ[O] PowerSeries O) where
  toFun δ := rhoE (δ : ℤ_[l]ˣ)
  map_one' := AlgEquiv.ext fun f => by
    rw [rhoE_apply]; simp only [OneMemClass.coe_one, Units.val_one, subst_brk_one, AlgEquiv.one_apply]
  map_mul' δ ε := AlgEquiv.ext fun f => by
    simp only [AlgEquiv.mul_apply, rhoE_apply, subst_brk_brk]
    congr 3
    simp only [MulMemClass.coe_mul, Units.val_mul]
    ring
theorem rhoHom_apply (s : ℕ) (δ : rootsOfUnity s ℤ_[l]) (f : PowerSeries O) :
    rhoHom s δ f = subst (toO (brk l ((δ : ℤ_[l]ˣ) : ℤ_[l]))) f :=
  rhoE_apply _ f
noncomputable def vS (a : ℤ_[l]) : PowerSeries ℤ_[l] := Classical.choose (ConcreteDictionaryLemmas.brk_factor a)
theorem brk_eq_X_mul (a : ℤ_[l]) : brk l a = X * vS a :=
  (Classical.choose_spec (ConcreteDictionaryLemmas.brk_factor a)).1
theorem vS_const (a : ℤ_[l]) : constantCoeff (vS a) = a :=
  (Classical.choose_spec (ConcreteDictionaryLemmas.brk_factor a)).2
variable [IsDomain O]
noncomputable def dataS (s : ℕ) [NeZero s] (hinj : Function.Injective (algebraMap ℤ_[l] O)) :
    EigenUniformiser.Data O (rootsOfUnity s ℤ_[l]) where
  ρ := rhoHom s
  ω := (Units.map (algebraMap ℤ_[l] O).toMonoidHom).comp (rootsOfUnity s ℤ_[l]).subtype
  hω := by
    intro δ ε h
    apply Subtype.ext; apply Units.ext
    have h2 := congrArg Units.val h
    exact hinj h2
  v δ := toO (vS ((δ : ℤ_[l]ˣ) : ℤ_[l]))
  hv δ := by
    show rhoHom s δ X = _
    rw [rhoHom_apply, subst_X (hasSubst_brk _), brk_eq_X_mul, map_mul, map_X]
  hv0 δ := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, vS_const]
    rfl
end Act
end DualFramesAlt.eigenRingInvariants
namespace DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
section Fiber
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
noncomputable def vp (l s : ℕ) [Fact l.Prime] (ζ : O) : O :=
  ∏ ω ∈ Polynomial.nthRootsFinset s (1 : ℤ_[l]), (ζ ^ (PadicInt.toZMod ω).val - 1)
noncomputable def PRt (l : ℕ) (O : Type*) [CommRing O] [IsDomain O] : Finset O :=
  (Polynomial.nthRoots l (1 : O)).toFinset.filter fun z => IsPrimitiveRoot z l
noncomputable def Tp (l s : ℕ) [Fact l.Prime] (ζ : O) : Finset O :=
  (Polynomial.nthRootsFinset s (1 : ℤ_[l])).image fun δ => ζ ^ (PadicInt.toZMod δ).val - 1
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
end Fiber
end DualFramesAlt.eigenRingInvariants


