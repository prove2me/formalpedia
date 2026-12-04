-- Prove2me | Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
-- name    : GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:53:17.263835+00:00
-- url     : https://prove2.me/theorems/5d1bfac0-d342-5ab3-ab1d-07cb74e79834
-- title:
--   Finite Places
-- statement:
--   Definitions and structural lemmas for Finite Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/FinitePlaces.lean

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Theorems.hex_b2.hex_39.Thm_GroundTheory_Global_Cyclotomic_continuous_degree
import Theorems.hex_a7.hex_20.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_continuous_proj
import Theorems.hex_40.hex_02.Thm_P2M_GroundTheory_Variant__N1_le_powerSubgroup__e59580feb9f3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
def degreeLevel (m : ℕ+) : Subgroup Gal(ℚ̄/ℚ) :=
  ((AddMonoidHom.toMultiplicative ((proj m : ℤ̂ →+* ZMod m) : ℤ̂ →+ ZMod m)).comp degree).ker
theorem mem_degreeLevel {m : ℕ+} {τ : Gal(ℚ̄/ℚ)} :
    τ ∈ degreeLevel m ↔ proj m (Multiplicative.toAdd (degree τ)) = 0 :=
  Iff.rfl
instance (m : ℕ+) : (degreeLevel m).Normal := MonoidHom.normal_ker _
theorem isOpen_degreeLevel (m : ℕ+) : IsOpen (degreeLevel m : Set Gal(ℚ̄/ℚ)) := by
  have h : (degreeLevel m : Set Gal(ℚ̄/ℚ)) =
      (fun τ ↦ proj m (Multiplicative.toAdd (degree τ))) ⁻¹' {0} := by
    ext τ
    exact mem_degreeLevel
  rw [h]
  exact (isOpen_discrete _).preimage
    ((continuous_proj m).comp (continuous_toAdd.comp continuous_degree))
def layerGroup (L : FiniteSubfield) (m : ℕ+) : OpenSubgroup Gal(ℚ̄/ℚ) :=
  ⟨L.1.fixingSubgroup ⊓ degreeLevel m, L.1.fixingSubgroup_isOpen.inter (isOpen_degreeLevel m)⟩
def layerField (L : FiniteSubfield) (m : ℕ+) : FiniteSubfield :=
  ofOpenSubgroup (layerGroup L m)
theorem zpow_conj_mem_layerGroup {K L : FiniteSubfield} (hKL : K ≤ L)
    [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] (m : ℕ+) {s : Gal(ℚ̄/ℚ)}
    (hs : s ∈ K.1.fixingSubgroup) (k : ℤ) {x : Gal(ℚ̄/ℚ)}
    (hx : x ∈ (layerGroup L m : Subgroup Gal(ℚ̄/ℚ))) :
    s ^ k * x * (s ^ k)⁻¹ ∈ (layerGroup L m : Subgroup Gal(ℚ̄/ℚ)) := by
  refine ⟨?_, (inferInstance : (degreeLevel m).Normal).conj_mem x hx.2 (s ^ k)⟩
  have h1 := hN.conj_mem ⟨x, IntermediateField.fixingSubgroup_le (show K.1 ≤ L.1 from hKL) hx.1⟩
    (Subgroup.mem_subgroupOf.2 hx.1) ⟨s ^ k, zpow_mem hs k⟩
  exact Subgroup.mem_subgroupOf.1 h1
def powerSubgroup (U : Subgroup Gal(ℚ̄/ℚ)) (s : Gal(ℚ̄/ℚ))
    (hU : ∀ (k : ℤ), ∀ x ∈ U, s ^ k * x * (s ^ k)⁻¹ ∈ U) : Subgroup Gal(ℚ̄/ℚ) := by
  first
  | exact @GroundTheory.Variant₂.N1.mulZPowers U s hU
  | exact GroundTheory.Variant₂.N1.mulZPowers ..
  | (intros; apply GroundTheory.Variant₂.N1.mulZPowers <;> assumption)
theorem le_powerSubgroup (U : Subgroup Gal(ℚ̄/ℚ)) (s : Gal(ℚ̄/ℚ))
    (hU : ∀ (k : ℤ), ∀ x ∈ U, s ^ k * x * (s ^ k)⁻¹ ∈ U) : U ≤ powerSubgroup U s hU := by
  first
  | exact @GroundTheory.Variant₂.N1.le_powerSubgroup₂ U s hU
  | exact GroundTheory.Variant₂.N1.le_powerSubgroup₂ ..
  | (intros; apply GroundTheory.Variant₂.N1.le_powerSubgroup₂ <;> assumption)
section Fields
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] (m : ℕ+) (s : Gal(ℚ̄/ℚ))
  (hs : s ∈ K.1.fixingSubgroup)
def powerGroup : OpenSubgroup Gal(ℚ̄/ℚ) :=
  ⟨powerSubgroup (layerGroup L m) s fun k _ hx ↦ zpow_conj_mem_layerGroup hKL.out m hs k hx,
    Subgroup.isOpen_mono (le_powerSubgroup _ _ _) (layerGroup L m).isOpen⟩
def powerField : FiniteSubfield :=
  ofOpenSubgroup (powerGroup K L m s hs)
end Fields
section Main
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
  [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
end Main
end IdeleClassLimit
end
end GroundTheory.Global


